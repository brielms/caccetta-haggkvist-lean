/-
  Digraph Arithmetic Tensor Geometry (DATG) — Batch 8, Module 17
  `LeanCH/DATG/TwoCapGirthAndRegularity.lean`

  Standalone Lean 4.35 formalization of the headline universal Track C
  theorems from `research/dag_ch/dag_turn46_uhp_datg.md` (T46) and
  `research/dag_ch/dag_turn48_uhp_datg.md` (T48):

  1. Finite Outregular & Inregular Branch 1 Exclusion at `q = 4` (T46 §1.4, `(46.11)`):
     - `erasure_average_excess_formula`: exact `E_q(a)` and vertex erasure formula.
     - `branch1_outreg_q4_forces_balanced`: forces `n = 4 * d` and `∀ i, |I_i| = d`.
     - `branch1_outreg_q4_d_ge_5`: forces `d ≥ 5`.
     - `branch1_outreg_q4_gram_lower_bound`: `2 * n * d^4 / (n - 1) ≤ ‖A^2‖_F^2 ≤ ‖Aᵀ A‖_F^2`.
     - `branch1_outreg_q4_excluded` & `branch1_inreg_q4_excluded`: full finite exclusion.
  2. Signed Projection Erasure Inequality `(48.8)` (T48 §1.5):
     - `signed_projection_erasure_ineq`.
  3. Two-Cap `Φ_1 ≥ 0` on Marked-Arc & Triangle-Free Graphs at `q = 3` (T46 Thm 2A, `(C2)`):
     - `marked_arc_dual_identity`: `3(L - 1) = 2(‖a‖² - ‖p‖²) - ‖p - a‖² - 3 V`.
     - `marked_arc_excludes_strict_C2`: finite Farkas/Hahn–Banach dual contradiction.
     - `two_cap_phi1_nonneg_marked_arcs` & `two_cap_phi1_nonneg_triangle_free_q3`.
  4. All-`q` Two-Cap `Φ_1 ≥ 0` at Undirected Girth `> q` (T48 Thm 2A, `(P2)–(P3)`):
     - `two_cap_P2_excludes_onset`
     - `chordless_cycle_P3_gives_P2`
     - `two_cap_phi1_nonneg_undirected_girth_gt_q`
     - `two_cap_phi1_nonneg_wheel_free_q3`
  5. Complementary Two-Branch Two-Cap Certification `(P6)–(P8)` & Extension by Zero (T48 Thm 2B):
     - `complementary_P7_excludes_onset`
     - `two_cap_complementary_branches_suffice`
     - `P7_extension_by_zero`
  6. Outregular Two-Cap Window `(C3)–(C4)` (T46 §2.2):
     - `outregular_two_cap_window`
  7. Two-Generation Selector Relay Repayment at `54/59` & Expanded Packing `(R26)` (T48 Thm 3A, §3.3):
     - `expanded_packing_R26`
     - `relay_repayment_two_gen_54_59`

  Self-contained (`import Mathlib`), 0 `sorry`, 0 `native_decide`, 0 `admit`,
  0 warnings, strict axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

namespace DATG.Batch8.TrackC

open scoped BigOperators
open Finset

/-! ### Core Definitions: Oriented Digraphs, Operators, `Φ_c`, `V_A`, and Girth -/

/-- A finite loopless oriented digraph represented by a boolean adjacency function
`adj u v = true` meaning arc `u → v`. -/
structure OrientedDigraph (V : Type*) where
  adj : V → V → Bool
  loopless : ∀ u, adj u u = false
  oriented : ∀ u v, adj u v = true → adj v u = false

namespace OrientedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reverse orientation `Dᵀ`. -/
def rev (D : OrientedDigraph V) : OrientedDigraph V where
  adj u v := D.adj v u
  loopless u := D.loopless u
  oriented u v h := D.oriented v u h

/-- Real adjacency entry `A_{uv} ∈ {0, 1}` (rows are tails). -/
def A (D : OrientedDigraph V) (u v : V) : ℝ :=
  if D.adj u v = true then 1 else 0

/-- Real non-edge indicator `F_{uv} ∈ {0, 1}` (`u ≠ v` and no arc in either direction). -/
def F (D : OrientedDigraph V) (u v : V) : ℝ :=
  if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0

/-- Out-neighborhood `O_i`. -/
def outN (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.adj i j = true

/-- In-neighborhood `I_i`. -/
def inN (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.adj j i = true

/-- Non-neighbor (gap) set `F_i`. -/
def gapN (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false

/-- Mass of a set `S` under weight function `p`. -/
def mass (p : V → ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, p i

/-- Quadratic gap form `F[v] = ∑_{i, j} F_{ij} v_i v_j`. -/
def Fquad (D : OrientedDigraph V) (v : V → ℝ) : ℝ :=
  ∑ i, ∑ j, D.F i j * v i * v j

/-- Action of `B = I + q A`. -/
def Bmul (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + q * ∑ j, D.A i j * x j

/-- Action of `Bᵀ = I + q Aᵀ`. -/
def BTmul (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + q * ∑ j, D.A j i * x j

/-- Directed triangle-free (`q = 3` legal). -/
def TriangleFree (D : OrientedDigraph V) : Prop :=
  ∀ a b c, D.adj a b = true → D.adj b c = true → D.adj c a = false

/-- Underlying undirected triangle-free (no three mutually adjacent vertices). -/
def UndirTriangleFree (D : OrientedDigraph V) : Prop :=
  ∀ a b c, ¬((D.adj a b = true ∨ D.adj b a = true) ∧
             (D.adj b c = true ∨ D.adj c b = true) ∧
             (D.adj a c = true ∨ D.adj c a = true))

/-- There is a directed walk of exact length `k` from `u` to `v`. -/
def DirWalk (D : OrientedDigraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, D.adj u w = true ∧ D.DirWalk k w v

/-- There is an undirected walk of length `k` avoiding immediate backtracking. -/
def UndirCycleOf (D : OrientedDigraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧
    ∀ i : Fin k,
      let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by have := i.isLt; omega)⟩
      D.adj (f i) (f j) = true ∨ D.adj (f j) (f i) = true

/-- Directed girth strictly greater than `q`: no directed closed walk of length `1 ≤ k ≤ q`. -/
def NoShortCycle (D : OrientedDigraph V) (q : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ u : V, ¬ D.DirWalk k u u

/-- Undirected girth strictly greater than `q`: no simple undirected cycle of length `3 ≤ k ≤ q`. -/
def UndirGirthGt (D : OrientedDigraph V) (q : ℕ) : Prop :=
  ∀ k, 3 ≤ k → k ≤ q → ¬ D.UndirCycleOf k

/-- Vertex `j` is a sink inside `S`. -/
def IsSinkIn (D : OrientedDigraph V) (S : Finset V) (j : V) : Prop :=
  j ∈ S ∧ ∀ k ∈ S, D.adj j k = false

/-- Induced subdigraph on `S`. -/
def restrict (D : OrientedDigraph V) (S : Finset V) : OrientedDigraph S where
  adj u v := D.adj u.val v.val
  loopless u := D.loopless u.val
  oriented u v h := D.oriented u.val v.val h

/-- Strong connectivity: every vertex reaches every vertex via a directed walk. -/
def IsStrong (D : OrientedDigraph V) : Prop :=
  ∀ u v : V, ∃ k, D.DirWalk k u v

/-- A vertex `j` is a source inside `S`. -/
def IsSourceIn (D : OrientedDigraph V) (S : Finset V) (j : V) : Prop :=
  j ∈ S ∧ ∀ k ∈ S, D.adj k j = false

/-- Partition of `V` relative to `i`: `{i} ∪ O_i ∪ I_i ∪ F_i = V`. -/
lemma partition_sum (D : OrientedDigraph V) (p : V → ℝ) (i : V) :
    ∑ j, p j = p i + mass p (D.outN i) + mass p (D.inN i) + mass p (D.gapN i) := by
  have h1 : ∀ j : V, p j =
      (if j = i then p j else 0) +
      (if D.adj i j = true then p j else 0) +
      (if D.adj j i = true then p j else 0) +
      (if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then p j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [D.loopless]
    · by_cases ha1 : D.adj i j = true
      · have ha2 : D.adj j i = false := D.oriented i j ha1
        simp [hji, ha1, ha2]
      · simp only [Bool.not_eq_true] at ha1
        by_cases ha2 : D.adj j i = true
        · simp [hji, ha1, ha2]
        · simp only [Bool.not_eq_true] at ha2
          have hij : i ≠ j := Ne.symm hji
          simp [hji, hij, ha1, ha2]
  have hsum : ∑ j, p j =
      ∑ j, ((if j = i then p j else 0) +
            (if D.adj i j = true then p j else 0) +
            (if D.adj j i = true then p j else 0) +
            (if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then p j else 0)) :=
    Finset.sum_congr rfl fun j _ => h1 j
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    outN, inN, gapN, mass, Finset.sum_filter]

omit [DecidableEq V] in
lemma sum_A_mul (D : OrientedDigraph V) (p : V → ℝ) (i : V) :
    ∑ j, D.A i j * p j = mass p (D.outN i) := by
  simp [A, outN, mass, Finset.sum_filter]

omit [DecidableEq V] in
lemma sum_AT_mul (D : OrientedDigraph V) (p : V → ℝ) (i : V) :
    ∑ j, D.A j i * p j = mass p (D.inN i) := by
  simp [A, inN, mass, Finset.sum_filter]

lemma sum_F_mul (D : OrientedDigraph V) (p : V → ℝ) (i : V) :
    ∑ j, D.F i j * p j = mass p (D.gapN i) := by
  simp [F, gapN, mass, Finset.sum_filter]

omit [Fintype V] in
lemma F_symm (D : OrientedDigraph V) (i j : V) : D.F i j = D.F j i := by
  simp only [F]
  have hiff : (i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false) ↔
      (j ≠ i ∧ D.adj j i = false ∧ D.adj i j = false) := by tauto
  rw [if_congr hiff rfl rfl]

omit [Fintype V] in
lemma F_self (D : OrientedDigraph V) (i : V) : D.F i i = 0 := by simp [F]

omit [Fintype V] in
lemma F_nonneg (D : OrientedDigraph V) (i j : V) : 0 ≤ D.F i j := by
  simp only [F]; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma A_nonneg (D : OrientedDigraph V) (i j : V) : 0 ≤ D.A i j := by
  simp only [A]; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma A_le_one (D : OrientedDigraph V) (i j : V) : D.A i j ≤ 1 := by
  simp only [A]; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma A_sq_eq (D : OrientedDigraph V) (i j : V) : D.A i j ^ 2 = D.A i j := by
  simp only [A]; split_ifs <;> norm_num

omit [Fintype V] in
lemma F_eq_sub (D : OrientedDigraph V) (i j : V) :
    D.F i j = 1 - (if i = j then 1 else 0) - D.A i j - D.A j i := by
  simp only [F, A]
  by_cases hij : i = j
  · subst hij; simp [D.loopless]
  · by_cases ha1 : D.adj i j = true
    · simp [hij, ha1, D.oriented i j ha1]
    · simp only [Bool.not_eq_true] at ha1
      by_cases ha2 : D.adj j i = true
      · simp [hij, ha1, ha2]
      · simp only [Bool.not_eq_true] at ha2
        simp [hij, ha1, ha2]

omit [DecidableEq V] in
lemma mem_outN_iff (D : OrientedDigraph V) {i j : V} :
    j ∈ D.outN i ↔ D.adj i j = true := by simp [outN]

omit [DecidableEq V] in
lemma mem_inN_iff (D : OrientedDigraph V) {i j : V} :
    j ∈ D.inN i ↔ D.adj j i = true := by simp [inN]

lemma mem_gapN_iff (D : OrientedDigraph V) {i j : V} :
    j ∈ D.gapN i ↔ i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false := by simp [gapN]

omit [DecidableEq V] in
lemma outN_disjoint_inN (D : OrientedDigraph V) (i : V) :
    Disjoint (D.outN i) (D.inN i) := by
  rw [Finset.disjoint_left]; intro j h1 h2
  rw [mem_outN_iff] at h1; rw [mem_inN_iff] at h2
  rw [D.oriented i j h1] at h2; cases h2

lemma outN_disjoint_gapN (D : OrientedDigraph V) (i : V) :
    Disjoint (D.outN i) (D.gapN i) := by
  rw [Finset.disjoint_left]; intro j h1 h2
  rw [mem_outN_iff] at h1; rw [mem_gapN_iff] at h2
  rw [h2.2.1] at h1; cases h1

lemma inN_disjoint_gapN (D : OrientedDigraph V) (i : V) :
    Disjoint (D.inN i) (D.gapN i) := by
  rw [Finset.disjoint_left]; intro j h1 h2
  rw [mem_inN_iff] at h1; rw [mem_gapN_iff] at h2
  rw [h2.2.2] at h1; cases h1

lemma Fquad_eq (D : OrientedDigraph V) (v : V → ℝ) :
    D.Fquad v = (∑ i, v i) ^ 2 - (∑ i, (v i) ^ 2) - 2 * ∑ i, ∑ j, D.A i j * v i * v j := by
  have h1 : ∀ i j, D.F i j * v i * v j =
      v i * v j - (if i = j then (v i) ^ 2 else 0) -
      D.A i j * v i * v j - D.A j i * v i * v j := by
    intro i j; rw [D.F_eq_sub i j]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring
  unfold Fquad
  simp_rw [h1, Finset.sum_sub_distrib]
  have hJ : ∑ i, ∑ j, v i * v j = (∑ i, v i) ^ 2 := by
    rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  have hI : ∑ i, ∑ j, (if i = j then (v i) ^ 2 else 0) = ∑ i, (v i) ^ 2 := by simp
  have hAT : ∑ i, ∑ j, D.A j i * v i * v j = ∑ i, ∑ j, D.A i j * v i * v j := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hJ, hI, hAT]; ring

lemma Fquad_nonneg (D : OrientedDigraph V) {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ D.Fquad v :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (D.F_nonneg i j) (hv i)) (hv j)

lemma Fquad_rev (D : OrientedDigraph V) (v : V → ℝ) :
    D.rev.Fquad v = D.Fquad v := by
  unfold Fquad
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  have h : D.rev.F i j = D.F i j := by
    simp only [F, rev]
    by_cases ha : i = j <;> by_cases h1 : D.adj i j = false <;> by_cases h2 : D.adj j i = false <;>
      simp [ha, h1, h2]
  rw [h]

lemma card_out_in_gap (D : OrientedDigraph V) (i : V) :
    (D.outN i).card + (D.inN i).card + (D.gapN i).card + 1 = Fintype.card V := by
  have hp := D.partition_sum (fun _ => (1 : ℝ)) i
  simp only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hp
  have hnat : ((D.outN i).card + (D.inN i).card + (D.gapN i).card + 1 : ℝ) =
      (Fintype.card V : ℝ) := by linarith only [hp]
  exact_mod_cast hnat

end OrientedDigraph

/-- Positive part `t_+ = max(0, t)`. -/
def posPart (t : ℝ) : ℝ := max 0 t

/-- Threshold excess functional `V_A(x; b) = ∑ (b - q (A x)_i)_+^2 + (q / (q - 2)) F[x] - b^2`. -/
noncomputable def VA {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i, (posPart (b - q * ∑ j, D.A i j * x j)) ^ 2) +
    (q / (q - 2)) * D.Fquad x - b ^ 2

/-- Two-cap functional `Φ_c(w; b)` (T46 §0, T48 §0). -/
noncomputable def phiC {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q c : ℝ) (w : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i, ((posPart (b - ∑ j, D.A i j * w j)) ^ 2 -
         (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2)) +
    (D.Fquad w + (1 - c) * ∑ i, (w i) ^ 2) / (q * (q - 2)) - c * b ^ 2

/-- Ordinary (unclipped) excess functional `‖b 1 - q A x‖^2 + (q / (q - 2)) F[x] - b^2`. -/
noncomputable def ordExcess {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i, (b - q * ∑ j, D.A i j * x j) ^ 2) + (q / (q - 2)) * D.Fquad x - b ^ 2

/-- Two-cap onset data `(P1)`/`(C1)` on a legal oriented digraph `D` at parameter `0 < c < 1`. -/
structure TwoCapOnset {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q c : ℝ) where
  hq : 3 ≤ q
  hc0 : 0 < c
  hc1 : c < 1
  w : V → ℝ
  l : V → ℝ
  d : V → ℝ
  s : V → ℝ
  t : V → ℝ
  b : ℝ
  hw_pos : ∀ i, 0 < w i
  hl_nn : ∀ i, 0 ≤ l i
  hd_nn : ∀ i, 0 ≤ d i
  hs_nn : ∀ i, 0 ≤ s i
  ht_nn : ∀ i, 0 ≤ t i
  hld : ∀ i, l i + d i = w i
  hls : ∀ i, l i * s i = 0
  hdt : ∀ i, d i * t i = 0
  hst : ∀ i, s i * t i = 0
  hl_sum : ∑ i, l i = b
  hrow : ∀ i, b - ∑ j, D.A i j * w j = c * l i - s i + t i
  hstat : ∀ i, (∑ j, D.F i j * w j) + (1 - c) * w i =
    q * (q - 2) * c * ((∑ j, D.A j i * l j) - t i)

namespace TwoCapOnset

variable {V : Type*} [Fintype V] [DecidableEq V] {D : OrientedDigraph V} {q c : ℝ}

/-- Derived equation `D z = M (A d - s)` with `M = q(q-2)c`, `γ = 1 + M`, `z = γ l + d`. -/
lemma D_z_eq (O : TwoCapOnset D q c) (i : V) :
    let m := q * (q - 2)
    let M := m * c
    let γ := 1 + M
    let z := fun j => γ * O.l j + O.d j
    (∑ j, D.F i j * z j) + (1 - c) * z i = M * ((∑ j, D.A i j * O.d j) - O.s i) := by
  intro m M γ z
  have h1 := O.hrow i
  have h2 := O.hstat i
  have hF_split : ∑ j, D.F i j * z j = M * ∑ j, D.F i j * O.l j + ∑ j, D.F i j * O.w j := by
    dsimp only [z, γ]
    have ht : ∀ j, D.F i j * ((1 + M) * O.l j + O.d j) =
        M * (D.F i j * O.l j) + D.F i j * O.w j := fun j => by rw [← O.hld j]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hF_mat : ∀ v : V → ℝ, ∑ j, D.F i j * v j =
      (∑ j, v j) - v i - (∑ j, D.A i j * v j) - (∑ j, D.A j i * v j) := fun v => by
    have hp := D.partition_sum v i
    rw [← D.sum_A_mul, ← D.sum_AT_mul, ← D.sum_F_mul] at hp; linarith only [hp]
  have hAd : ∑ j, D.A i j * O.d j = (∑ j, D.A i j * O.w j) - ∑ j, D.A i j * O.l j := by
    have ht : ∀ j, D.A i j * O.d j = D.A i j * O.w j - D.A i j * O.l j :=
      fun j => by rw [← O.hld j]; ring
    simp_rw [ht, Finset.sum_sub_distrib]
  have hFl := hF_mat O.l
  rw [O.hl_sum] at hFl
  rw [hF_split, hFl, hAd]
  have hzi : z i = M * O.l i + O.w i := by dsimp only [z, γ]; rw [← O.hld i]; ring
  rw [hzi]
  have h2' : (∑ j, D.F i j * O.w j) + (1 - c) * O.w i = M * ((∑ j, D.A j i * O.l j) - O.t i) := h2
  linear_combination h2' + M * h1

/-- From `w > 0` and `0 < c < 1`: `m * (Aᵀ l)_i > (F w)_i` in every row. -/
lemma m_ATl_gt_Fw (O : TwoCapOnset D q c) (i : V) :
    ∑ j, D.F i j * O.w j < q * (q - 2) * ∑ j, D.A j i * O.l j := by
  have h := O.hstat i
  have hδw : 0 < (1 - c) * O.w i := mul_pos (by linarith [O.hc1]) (O.hw_pos i)
  have hM : 0 < q * (q - 2) * c := by
    have hq0 : 0 < q := by linarith [O.hq]
    have hh0 : 0 < q - 2 := by linarith [O.hq]
    exact mul_pos (mul_pos hq0 hh0) O.hc0
  have hAt_le : q * (q - 2) * c * ((∑ j, D.A j i * O.l j) - O.t i) ≤
      q * (q - 2) * c * (∑ j, D.A j i * O.l j) :=
    mul_le_mul_of_nonneg_left (by linarith [O.ht_nn i]) hM.le
  have hlt : ∑ j, D.F i j * O.w j < q * (q - 2) * c * ∑ j, D.A j i * O.l j := by linarith
  have hAL_nn : 0 ≤ ∑ j, D.A j i * O.l j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (D.A_nonneg j i) (O.hl_nn j)
  have hscale : q * (q - 2) * c * ∑ j, D.A j i * O.l j ≤
      q * (q - 2) * ∑ j, D.A j i * O.l j := by
    have hm_nn : 0 ≤ q * (q - 2) := mul_nonneg (by linarith [O.hq]) (by linarith [O.hq])
    exact mul_le_mul_of_nonneg_right (by nlinarith only [O.hc1, hm_nn]) hAL_nn
  linarith

/-- From `D z = M (A d - s)` and `w > 0`: `m * (A d)_i > (F (k^2 l + d))_i` in every row. -/
lemma m_Ad_gt_F_k2l_d (O : TwoCapOnset D q c) (i : V) :
    ∑ j, D.F i j * ((q - 1) ^ 2 * O.l j + O.d j) < q * (q - 2) * ∑ j, D.A i j * O.d j := by
  set m := q * (q - 2)
  set M := m * c
  set γ := 1 + M
  have hq0 : 0 < q := by linarith [O.hq]
  have hh0 : 0 < q - 2 := by linarith [O.hq]
  have hm_pos : 0 < m := mul_pos hq0 hh0
  have hM_pos : 0 < M := mul_pos hm_pos O.hc0
  have hγ_pos : 0 < γ := by linarith
  have hDz := O.D_z_eq i
  dsimp only at hDz
  have hz_pos : 0 < γ * O.l i + O.d i := by
    have h1 : O.w i ≤ γ * O.l i + O.d i := by
      rw [← O.hld i]; nlinarith [O.hl_nn i, hM_pos]
    linarith [O.hw_pos i]
  have hδz : 0 < (1 - c) * (γ * O.l i + O.d i) := mul_pos (by linarith [O.hc1]) hz_pos
  have hlt1 : ∑ j, D.F i j * (γ * O.l j + O.d j) < M * ∑ j, D.A i j * O.d j := by
    have hle : M * ((∑ j, D.A i j * O.d j) - O.s i) ≤ M * ∑ j, D.A i j * O.d j :=
      mul_le_mul_of_nonneg_left (by linarith [O.hs_nn i]) hM_pos.le
    linarith
  have hdiv : (∑ j, D.F i j * (γ * O.l j + O.d j)) / M < ∑ j, D.A i j * O.d j := by
    rw [div_lt_iff₀ hM_pos]; linarith
  have hcoeff_l : (q - 1) ^ 2 / m ≤ γ / M := by
    have hk2 : (q - 1) ^ 2 = 1 + m := by dsimp only [m]; ring
    rw [hk2]
    have h1 : (1 + m) / m = 1 + 1 / m := by field_simp [hm_pos.ne']; ring
    have h2 : γ / M = 1 + 1 / M := by dsimp only [γ]; field_simp [hM_pos.ne']; ring
    rw [h1, h2]
    have hM_le_m : M ≤ m := by dsimp only [M]; nlinarith [O.hc1, hm_pos]
    linarith [one_div_le_one_div_of_le hM_pos hM_le_m]
  have hcoeff_d : 1 / m ≤ 1 / M := by
    have hM_le_m : M ≤ m := by dsimp only [M]; nlinarith [O.hc1, hm_pos]
    exact one_div_le_one_div_of_le hM_pos hM_le_m
  have hF_cmp : (∑ j, D.F i j * ((q - 1) ^ 2 * O.l j + O.d j)) / m ≤
      (∑ j, D.F i j * (γ * O.l j + O.d j)) / M := by
    rw [Finset.sum_div, Finset.sum_div]
    apply Finset.sum_le_sum; intro j _
    have hFj := D.F_nonneg i j
    have hl := O.hl_nn j; have hd := O.hd_nn j
    have hl_eq : D.F i j * ((q - 1) ^ 2 * O.l j + O.d j) / m =
        D.F i j * O.l j * ((q - 1) ^ 2 / m) + D.F i j * O.d j * (1 / m) := by ring
    have hr_eq : D.F i j * (γ * O.l j + O.d j) / M =
        D.F i j * O.l j * (γ / M) + D.F i j * O.d j * (1 / M) := by ring
    rw [hl_eq, hr_eq]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hcoeff_l (mul_nonneg hFj hl))
      (mul_le_mul_of_nonneg_left hcoeff_d (mul_nonneg hFj hd))
  have hfinal : (∑ j, D.F i j * ((q - 1) ^ 2 * O.l j + O.d j)) / m < ∑ j, D.A i j * O.d j :=
    lt_of_le_of_lt hF_cmp hdiv
  rw [div_lt_iff₀ hm_pos] at hfinal; linarith

end TwoCapOnset

/-! ### Helper: Finite Simplex Separation (Farkas / Hahn–Banach) -/

/-- Exact finite Hahn–Banach separation on the cone: if no `f ≥ 0` on `ι` satisfies
`∑_i f_i * M_{i,j} ≤ c_j` for all `j : κ` with `∑_i f_i = 1`, then there exists `x ≥ 0`
on `κ` with `∑_j M_{i,j} * x_j > ∑_j c_j * x_j` for all `i : ι`. -/
private lemma exists_strict_of_infeasible_dual {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    (M : ι → κ → ℝ) (c : κ → ℝ)
    (hinf : ¬ ∃ f : ι → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i = 1) ∧
      ∀ j, ∑ i, f i * M i j ≤ c j) :
    ∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, c j * x j < ∑ j, M i j * x j := by
  let S : Set (κ → ℝ) :=
    {v | ∃ f : ι → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i = 1) ∧
      ∀ j, v j = ∑ i, f i * M i j}
  let C : Set (κ → ℝ) := {v | ∀ j, v j ≤ c j}
  have hS_conv : Convex ℝ S := by
    rintro v1 ⟨f1, hf1, hs1, hv1⟩ v2 ⟨f2, hf2, hs2, hv2⟩ a b ha hb hab
    refine ⟨fun i => a * f1 i + b * f2 i, fun i => add_nonneg (mul_nonneg ha (hf1 i)) (mul_nonneg hb (hf2 i)), ?_, fun j => ?_⟩
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2]; linarith
    · change a * v1 j + b * v2 j = ∑ i, (a * f1 i + b * f2 i) * M i j
      rw [hv1 j, hv2 j]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hS_comp : IsCompact S := by
    let Δ : Set (ι → ℝ) := {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}
    have hΔ_cl : IsClosed Δ := by
      have h1 : IsClosed {f : ι → ℝ | ∀ i, 0 ≤ f i} := by
        rw [show {f : ι → ℝ | ∀ i, 0 ≤ f i} = ⋂ i, {f | 0 ≤ f i} by ext; simp]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {f : ι → ℝ | ∑ i, f i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    have hΔ_bdd : Bornology.IsBounded Δ := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun f hf => ?_⟩
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.1 i)]
      exact (Finset.single_le_sum (fun k _ => hf.1 k) (Finset.mem_univ i)).trans_eq hf.2
    have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_cl hΔ_bdd
    let φ : (ι → ℝ) → (κ → ℝ) := fun f j => ∑ i, f i * M i j
    have hφ_cont : Continuous φ :=
      continuous_pi fun j => continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul continuous_const
    have hS_eq : S = φ '' Δ := by
      ext v; constructor
      · rintro ⟨f, hf, hs, hv⟩; exact ⟨f, ⟨hf, hs⟩, funext fun j => (hv j).symm⟩
      · rintro ⟨f, ⟨hf, hs⟩, rfl⟩; exact ⟨f, hf, hs, fun _ => rfl⟩
    rw [hS_eq]; exact hΔ_comp.image hφ_cont
  have hC_conv : Convex ℝ C := fun v1 hv1 v2 hv2 a b ha hb hab j => by
    change a * v1 j + b * v2 j ≤ c j
    calc a * v1 j + b * v2 j ≤ a * c j + b * c j :=
          add_le_add (mul_le_mul_of_nonneg_left (hv1 j) ha) (mul_le_mul_of_nonneg_left (hv2 j) hb)
      _ = c j := by linear_combination c j * hab
  have hC_cl : IsClosed C := by
    rw [show C = ⋂ j, {v : κ → ℝ | v j ≤ c j} by ext; simp [C]]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const
  have hdisj : Disjoint S C := by
    rw [Set.disjoint_left]; rintro v ⟨f, hf, hs, hv⟩ hvc
    exact hinf ⟨f, hf, hs, fun j => by rw [← hv j]; exact hvc j⟩
  obtain ⟨L, u, v, hLu, huv, hvL⟩ :=
    geometric_hahn_banach_compact_closed hS_conv hS_comp hC_conv hC_cl hdisj
  let x : κ → ℝ := fun j => -L (Pi.single j 1)
  have hL_eq : ∀ z : κ → ℝ, L z = -∑ j, z j * x j := fun z => by
    have hz : z = ∑ j : κ, z j • Pi.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]; simp only [map_smul, smul_eq_mul, x]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hx_nn : ∀ j, 0 ≤ x j := fun j => by
    by_contra hlt; push Not at hlt
    let t0 : ℝ := max 1 ((L c - v + 1) / (-x j))
    have ht0_pos : 0 < t0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let w : κ → ℝ := fun k => c k - t0 * (if k = j then 1 else 0)
    have hw_mem : w ∈ C := fun k => by
      dsimp only [w]; by_cases hkj : k = j <;> simp [hkj, ht0_pos.le]
    have hgt : v < L w := hvL w hw_mem
    have hLw : L w = L c + t0 * x j := by
      rw [hL_eq, hL_eq]
      have : ∀ k : κ, w k * x k = c k * x k - (if k = j then t0 * x j else 0) := by
        intro k; dsimp only [w]; by_cases hkj : k = j
        · subst hkj; simp; ring
        · simp [hkj]
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hbd : L c - v + 1 ≤ t0 * (-x j) := by
      have h1 : (L c - v + 1) / (-x j) ≤ t0 := le_max_right _ _
      rwa [div_le_iff₀ (by linarith only [hlt])] at h1
    rw [show t0 * (-x j) = -(t0 * x j) by ring] at hbd
    linarith only [hgt, hLw, hbd]
  have hvc_gt : v < L c := hvL c (fun _ => le_rfl)
  refine ⟨x, hx_nn, fun i => ?_⟩
  let ei : ι → ℝ := fun i' => if i' = i then 1 else 0
  have hmi_mem : (fun j => M i j) ∈ S :=
    ⟨ei, fun i' => by dsimp only [ei]; split_ifs <;> norm_num,
     by simp [ei], fun j => by simp [ei]⟩
  have hlt : L (fun j => M i j) < u := hLu _ hmi_mem
  rw [hL_eq] at hlt hvc_gt
  linarith only [hlt, huv, hvc_gt]

/-! ### Section 1: Finite Outregular & Inregular Branch 1 Exclusion at `q = 4` (T46 §1.4, `(46.11)`) -/

/-- Exact average erasure excess `E_q(a)` from T46 `(46.11)`. -/
noncomputable def erasureAvgExcess (q n a : ℝ) : ℝ :=
  ((n + a) / q) * (posPart (q - a)) ^ 2 +
    (q / (q - 2)) * (n - 2) * (n - 1 - 2 * (n + a) / q) - n ^ 2

/-- **T46 §1.4 `(46.11)` Exact Erasure Excess Formula**:
For a `d`-outregular oriented digraph on `n` vertices with `a = q d - n`, erasing vertex `i`
and setting all survivor weights to `1` at threshold `b = n` gives exact clipped excess
`E_q(a) + ((q - a)_+^2 + 2 q / (q - 2)) * (|I_i| - d)`, whose average over `i ∈ V` is `E_q(a)`. -/
theorem erasure_average_excess_formula {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℝ) (hq : 3 ≤ q) (d : ℕ)
    (hreg : ∀ i, (D.outN i).card = d)
    (ha_nn : (Fintype.card V : ℝ) ≤ q * (d : ℝ)) :
    let n : ℝ := (Fintype.card V : ℝ)
    let a : ℝ := q * (d : ℝ) - n
    let x_del : V → V → ℝ := fun i j => if j = i then 0 else 1
    (∀ i : V,
      (∑ j ∈ Finset.univ.erase i,
        (posPart (n - q * ∑ l, D.A j l * x_del i l)) ^ 2) +
        (q / (q - 2)) * D.Fquad (x_del i) - n ^ 2 =
      erasureAvgExcess q n a + ((posPart (q - a)) ^ 2 + 2 * q / (q - 2)) *
        (((D.inN i).card : ℝ) - (d : ℝ))) ∧
    ((∑ i : V,
      ((∑ j ∈ Finset.univ.erase i,
          (posPart (n - q * ∑ l, D.A j l * x_del i l)) ^ 2) +
        (q / (q - 2)) * D.Fquad (x_del i) - n ^ 2)) = n * erasureAvgExcess q n a) := by
  intro n a x_del
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < q - 2 := by linarith
  have hsum_in : ∑ i : V, ((D.inN i).card : ℝ) = n * (d : ℝ) := by
    have h1 : ∑ i : V, ((D.inN i).card : ℝ) = ∑ i : V, ∑ j : V, D.A j i := by
      apply Finset.sum_congr rfl; intro i _
      have := D.sum_AT_mul (fun _ => (1 : ℝ)) i
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul] at this
      exact this.symm
    rw [h1, Finset.sum_comm]
    have h2 : ∑ j : V, ∑ i : V, D.A j i = ∑ _j : V, (d : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      have := D.sum_A_mul (fun _ => (1 : ℝ)) j
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
      exact this
    rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_F_all : ∑ j : V, ∑ l : V, D.F j l = n * (n - 1 - 2 * (d : ℝ)) := by
    have hrowF : ∀ j : V, ∑ l : V, D.F j l = n - 1 - (d : ℝ) - ((D.inN j).card : ℝ) := by
      intro j
      have hp := D.partition_sum (fun _ => (1 : ℝ)) j
      rw [← D.sum_F_mul] at hp
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hreg j] at hp
      linarith only [hp]
    rw [Finset.sum_congr rfl fun j _ => hrowF j]
    simp_rw [Finset.sum_sub_distrib, hsum_in, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp only [n]; ring
  have hind : ∀ i : V,
      (∑ j ∈ Finset.univ.erase i,
        (posPart (n - q * ∑ l, D.A j l * x_del i l)) ^ 2) +
        (q / (q - 2)) * D.Fquad (x_del i) - n ^ 2 =
      erasureAvgExcess q n a + ((posPart (q - a)) ^ 2 + 2 * q / (q - 2)) *
        (((D.inN i).card : ℝ) - (d : ℝ)) := by
    intro i
    have hrow : ∀ j ∈ Finset.univ.erase i,
        posPart (n - q * ∑ l, D.A j l * x_del i l) ^ 2 =
        if D.adj j i = true then (posPart (q - a)) ^ 2 else 0 := by
      intro j _
      have hAx : ∑ l, D.A j l * x_del i l = (d : ℝ) - D.A j i := by
        have ht : ∀ l, D.A j l * x_del i l = D.A j l - (if l = i then D.A j i else 0) := by
          intro l; dsimp only [x_del]; by_cases hli : l = i <;> simp [hli]
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hsum_A : ∑ l, D.A j l = (d : ℝ) := by
          have := D.sum_A_mul (fun _ => (1 : ℝ)) j
          simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
          exact this
        rw [hsum_A]
      rw [hAx]; dsimp only [a, OrientedDigraph.A]
      by_cases ha : D.adj j i = true
      · simp only [ha, ite_true]; congr 2; ring
      · simp only [ha, posPart]
        rw [show (if false = true then (1 : ℝ) else 0) = 0 by norm_num, sub_zero]
        rw [max_eq_left (by dsimp only [n] at ha_nn ⊢; linarith only [ha_nn])]
        norm_num
    have hclip_sum : ∑ j ∈ Finset.univ.erase i,
        (posPart (n - q * ∑ l, D.A j l * x_del i l)) ^ 2 =
        ((D.inN i).card : ℝ) * (posPart (q - a)) ^ 2 := by
      rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter]
      have hset : (Finset.univ.erase i).filter (fun j => D.adj j i = true) = D.inN i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          OrientedDigraph.inN, true_and]
        exact ⟨fun h => h.2, fun h => ⟨(fun hji => by rw [hji, D.loopless] at h; cases h), h⟩⟩
      rw [hset, Finset.sum_const, nsmul_eq_mul]
    have hFdel : D.Fquad (x_del i) =
        (n - 2) * (n - 1 - 2 * (d : ℝ)) + 2 * (((D.inN i).card : ℝ) - (d : ℝ)) := by
      have hF_i : ∑ l, D.F i l = n - 1 - (d : ℝ) - ((D.inN i).card : ℝ) := by
        have hp := D.partition_sum (fun _ => (1 : ℝ)) i
        rw [← D.sum_F_mul] at hp
        simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hreg i] at hp
        linarith only [hp]
      have hexp : D.Fquad (x_del i) = (∑ j, ∑ l, D.F j l) - 2 * ∑ l, D.F i l := by
        unfold OrientedDigraph.Fquad
        have ht : ∀ j l, D.F j l * x_del i j * x_del i l =
            D.F j l - (if j = i then D.F i l else 0) - (if l = i then D.F j i else 0) := by
          intro j l; dsimp only [x_del]
          by_cases hji : j = i
          · subst hji; by_cases hli : l = j <;> simp [hli, D.F_self]
          · by_cases hli : l = i <;> simp [hji, hli]
        simp_rw [ht, Finset.sum_sub_distrib]
        have h1 : ∑ j : V, ∑ l : V, (if j = i then D.F i l else 0) = ∑ l, D.F i l := by
          have : ∀ j : V, ∑ l : V, (if j = i then D.F i l else 0) =
              if j = i then ∑ l, D.F i l else 0 := fun j => by by_cases hj : j = i <;> simp [hj]
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have h2 : ∑ j : V, ∑ l : V, (if l = i then D.F j i else 0) = ∑ l, D.F i l := by
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun j _ => D.F_symm j i
        rw [h1, h2]; ring
      rw [hexp, hsum_F_all, hF_i]; ring
    rw [hclip_sum, hFdel]; unfold erasureAvgExcess
    have hd_eq : (n + a) / q = (d : ℝ) := by dsimp only [a]; field_simp [hq0.ne']; ring
    have hd_eq2 : 2 * (n + a) / q = 2 * (d : ℝ) := by rw [mul_div_assoc, hd_eq]
    rw [hd_eq2, hd_eq]; ring
  refine ⟨hind, ?_⟩
  rw [Finset.sum_congr rfl fun i _ => hind i, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, hsum_in]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [n]; ring

/-- Helper: `E_q(a)` is strictly decreasing for `a ≥ 0` when `n ≥ q + 1`. -/
private lemma erasureAvgExcess_mono_anti_q4 (n a : ℝ) (hn : 5 ≤ n) (ha : 1 ≤ a) :
    erasureAvgExcess 4 n a ≤ erasureAvgExcess 4 n 1 := by
  unfold erasureAvgExcess
  have h1 : (posPart (4 - 1)) ^ 2 = 9 := by unfold posPart; norm_num
  rw [h1]
  by_cases h4 : a ≤ 4
  · have h2 : (posPart (4 - a)) ^ 2 = (4 - a) ^ 2 := by
      unfold posPart; rw [max_eq_right (by linarith)]
    rw [h2]
    have hdiff : ((n + 1) / 4 * 9 + 4 / (4 - 2) * (n - 2) * (n - 1 - 2 * (n + 1) / 4) - n ^ 2) -
        ((n + a) / 4 * (4 - a) ^ 2 + 4 / (4 - 2) * (n - 2) * (n - 1 - 2 * (n + a) / 4) - n ^ 2) =
        (a - 1) * (n * (11 - a) + (-a ^ 2 + 7 * a - 17)) / 4 := by ring
    have hpos : 0 ≤ (a - 1) * (n * (11 - a) + (-a ^ 2 + 7 * a - 17)) / 4 := by
      apply div_nonneg _ (by norm_num)
      apply mul_nonneg (by linarith)
      nlinarith [hn, h4, ha]
    linarith only [hdiff, hpos]
  · push Not at h4
    have h2 : (posPart (4 - a)) ^ 2 = 0 := by
      unfold posPart; rw [max_eq_left (by linarith)]; ring
    rw [h2, mul_zero, zero_add]
    have hdiff : ((n + 1) / 4 * 9 + 4 / (4 - 2) * (n - 2) * (n - 1 - 2 * (n + 1) / 4) - n ^ 2) -
        (4 / (4 - 2) * (n - 2) * (n - 1 - 2 * (n + a) / 4) - n ^ 2) =
        (9 * (n + 1) + 4 * (n - 2) * (a - 1)) / 4 := by ring
    have hpos : 0 ≤ (9 * (n + 1) + 4 * (n - 2) * (a - 1)) / 4 := by
      apply div_nonneg _ (by norm_num); nlinarith [hn, h4]
    linarith only [hdiff, hpos]

/-- **T46 §1.4**: In Branch 1 at `q = 4`, `d`-outregularity on `n ≥ 5` vertices forces
`n = 4 * d` AND `∀ i, |I_i| = d` (complete in/out regularity). -/
theorem branch1_outreg_q4_forces_balanced {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (d : ℕ)
    (hn : 5 ≤ Fintype.card V)
    (hreg : ∀ i, (D.outN i).card = d)
    (ha_nn : Fintype.card V ≤ 4 * d)
    (hdel : ∀ (i : V) (x : V → ℝ) (b : ℝ), (∀ j, 0 ≤ x j) → x i = 0 → 0 ≤ b →
      b ^ 2 ≤ (∑ j ∈ Finset.univ.erase i, (posPart (b - 4 * ∑ l, D.A j l * x l)) ^ 2) +
        (4 / (4 - 2)) * D.Fquad x) :
    Fintype.card V = 4 * d ∧ ∀ i : V, (D.inN i).card = d := by
  have ha_nnR : (Fintype.card V : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast ha_nn
  have hform := erasure_average_excess_formula D 4 (by norm_num) d hreg ha_nnR
  dsimp only at hform
  let n : ℝ := (Fintype.card V : ℝ)
  let a : ℝ := 4 * (d : ℝ) - n
  have hdel_i : ∀ i : V, 0 ≤ erasureAvgExcess 4 n a +
      ((posPart (4 - a)) ^ 2 + 2 * 4 / (4 - 2)) * (((D.inN i).card : ℝ) - (d : ℝ)) := by
    intro i
    have h := hdel i (fun j => if j = i then 0 else 1) n
      (fun j => by by_cases hj : j = i <;> simp [hj]) (by simp) (by dsimp only [n]; positivity)
    linarith only [h, hform.1 i]
  have havg_nn : 0 ≤ erasureAvgExcess 4 n a := by
    have hsum : 0 ≤ ∑ i : V, ((∑ j ∈ Finset.univ.erase i,
        (posPart (n - 4 * ∑ l, D.A j l * (if l = i then 0 else 1))) ^ 2) +
        (4 / (4 - 2)) * D.Fquad (fun l => if l = i then 0 else 1) - n ^ 2) :=
      Finset.sum_nonneg fun i _ => by linarith only [hdel_i i, hform.1 i]
    rw [hform.2] at hsum
    have hn_pos : 0 < n := by dsimp only [n]; positivity
    nlinarith only [hsum, hn_pos]
  have ha_zero_nat : Fintype.card V = 4 * d := by
    by_contra hne
    have hlt : Fintype.card V + 1 ≤ 4 * d := by omega
    have ha1 : 1 ≤ a := by
      have : n + 1 ≤ 4 * (d : ℝ) := by dsimp only [n]; exact_mod_cast hlt
      dsimp only [a]; linarith only [this]
    have hE1 : erasureAvgExcess 4 n 1 = -11 * (n - 3) / 4 := by
      unfold erasureAvgExcess posPart; norm_num; ring
    have hle := erasureAvgExcess_mono_anti_q4 n a (by dsimp only [n]; exact_mod_cast hn) ha1
    have hn5 : (5 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    linarith only [havg_nn, hle, hE1, hn5]
  refine ⟨ha_zero_nat, ?_⟩
  have ha0 : a = 0 := by dsimp only [a, n]; rw [ha_zero_nat]; push_cast; ring
  have hE0 : erasureAvgExcess 4 n 0 = 4 := by
    unfold erasureAvgExcess posPart; norm_num; ring
  have hsum_in : ∑ i : V, ((D.inN i).card : ℝ) = n * (d : ℝ) := by
    have h1 : ∑ i : V, ((D.inN i).card : ℝ) = ∑ i : V, ∑ j : V, D.A j i := by
      apply Finset.sum_congr rfl; intro i _
      have := D.sum_AT_mul (fun _ => (1 : ℝ)) i
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul] at this
      exact this.symm
    rw [h1, Finset.sum_comm]
    have h2 : ∑ j : V, ∑ i : V, D.A j i = ∑ _j : V, (d : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      have := D.sum_A_mul (fun _ => (1 : ℝ)) j
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
      exact this
    rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hge_d : ∀ i : V, d ≤ (D.inN i).card := by
    intro i
    have hi := hdel_i i
    rw [ha0, hE0] at hi
    have hcoeff : (posPart (4 - 0)) ^ 2 + 2 * 4 / (4 - 2) = (20 : ℝ) := by
      unfold posPart; norm_num
    rw [hcoeff] at hi
    by_contra hlt; push Not at hlt
    have hle1 : ((D.inN i).card : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
    linarith only [hi, hle1]
  intro i
  by_contra hne
  have hgt : d + 1 ≤ (D.inN i).card := by have := hge_d i; omega
  have hgt_sum : ∑ j : V, (d : ℝ) < ∑ j : V, ((D.inN j).card : ℝ) :=
    Finset.sum_lt_sum (fun j _ => by exact_mod_cast hge_d j)
      ⟨i, Finset.mem_univ i, by exact_mod_cast hgt⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_in] at hgt_sum
  linarith only [hgt_sum]

/-- Helper: every nonempty finite digraph with no directed closed walk of length `≤ |S|`
has both a sink and a source in `S`. -/
lemma exists_sink_of_no_short_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (S : Finset V) (hS : S.Nonempty)
    (hacyc : ∀ k, 1 ≤ k → k ≤ S.card → ∀ u (hu : u ∈ S), ¬ (D.restrict S).DirWalk k ⟨u, hu⟩ ⟨u, hu⟩) :
    ∃ j, D.IsSinkIn S j := by
  by_contra hno; push Not at hno
  have hstep : ∀ u ∈ S, ∃ v ∈ S, D.adj u v = true := by
    intro u hu
    have h := hno u
    unfold OrientedDigraph.IsSinkIn at h
    push Not at h
    obtain ⟨v, hv, hav⟩ := h hu
    exact ⟨v, hv, by cases h0 : D.adj u v <;> simp_all⟩
  obtain ⟨u0, hu0⟩ := hS
  let seq : ℕ → {x // x ∈ S} := fun t =>
    Nat.rec ⟨u0, hu0⟩ (fun _ cur =>
      let hex := hstep cur.val cur.property
      ⟨hex.choose, hex.choose_spec.1⟩) t
  have hwalk : ∀ a b : ℕ, (D.restrict S).DirWalk b (seq a) (seq (a + b)) := by
    intro a b
    induction b generalizing a with
    | zero => exact rfl
    | succ b ih =>
      refine ⟨seq (a + 1), ?_, ?_⟩
      · exact (hstep (seq a).val (seq a).property).choose_spec.2
      · have heq : a + 1 + b = a + (b + 1) := by omega
        simpa [heq] using ih (a + 1)
  have hcard : S.card < (Finset.range (S.card + 1)).card := by simp
  have hinj : ¬ Function.Injective (fun t : Fin (S.card + 1) => seq t.val) := by
    intro hi
    have := Fintype.card_le_of_injective _ hi
    simp [Fintype.card_coe] at this
  unfold Function.Injective at hinj; push Not at hinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab_eq.symm hab_ne.symm (by omega)
  have hk_pos : 1 ≤ b.val - a.val := by omega
  have hk_le : b.val - a.val ≤ S.card := by omega
  have hw := hwalk a.val (b.val - a.val)
  have hadd : a.val + (b.val - a.val) = b.val := by omega
  rw [hadd, ← hab_eq] at hw
  exact hacyc (b.val - a.val) hk_pos hk_le (seq a.val).val (seq a.val).property hw

/-- **T46 §1.4**: At `q = 4`, `n = 4 * d`, `d`-in/outregular, `NoShortCycle 4` forces `d ≥ 5`. -/
theorem branch1_outreg_q4_d_ge_5 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (d : ℕ)
    (hn : Fintype.card V = 4 * d)
    (hout : ∀ i, (D.outN i).card = d)
    (hin : ∀ i, (D.inN i).card = d)
    (hgirth : D.NoShortCycle 4) :
    5 ≤ d := by
  by_contra hd_lt; push Not at hd_lt
  have hd_le4 : d ≤ 4 := by omega
  have hd_pos : 1 ≤ d := by have := Fintype.card_pos (α := V); omega
  obtain ⟨i0⟩ := ‹Nonempty V›
  have hlift : ∀ (S : Finset V) (k : ℕ) (u v : S),
      (D.restrict S).DirWalk k u v → D.DirWalk k u.val v.val := by
    intro S k; induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih =>
      rintro u v ⟨w, h1, h2⟩; exact ⟨w.val, h1, ih w v h2⟩
  have hsink_out : ∃ j, D.IsSinkIn (D.outN i0) j :=
    exists_sink_of_no_short_cycle D (D.outN i0)
      (Finset.card_pos.mp (by rw [hout]; omega))
      fun k hk1 hk2 u hu hw =>
        hgirth k hk1 (by rw [hout] at hk2; omega) u (hlift _ k _ _ hw)
  have hlift_rev : ∀ (S : Finset V) (k : ℕ) (u v : S),
      (D.rev.restrict S).DirWalk k u v → D.rev.DirWalk k u.val v.val := by
    intro S k; induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih =>
      rintro u v ⟨w, h1, h2⟩; exact ⟨w.val, h1, ih w v h2⟩
  have hrev_girth : D.rev.NoShortCycle 4 := by
    have hrev_walk : ∀ k u v, D.rev.DirWalk k u v → D.DirWalk k v u := by
      have hstep : ∀ k x y z, D.DirWalk k x y → D.adj y z = true → D.DirWalk (k + 1) x z := by
        intro k; induction k with
        | zero => intro x y z hxy hyz; subst hxy; exact ⟨z, hyz, rfl⟩
        | succ m ihm => rintro x y z ⟨t, hxt, hty⟩ hyz; exact ⟨t, hxt, ihm t y z hty hyz⟩
      intro k; induction k with
      | zero => intro u v h; exact h.symm
      | succ k ih => rintro u v ⟨w, h1, h2⟩; exact hstep k v w u (ih w v h2) h1
    intro k hk1 hk2 u hw; exact hgirth k hk1 hk2 u (hrev_walk k u u hw)
  have hsink_in : ∃ r, D.rev.IsSinkIn (D.inN i0) r :=
    exists_sink_of_no_short_cycle D.rev (D.inN i0)
      (Finset.card_pos.mp (by rw [hin]; omega))
      fun k hk1 hk2 u hu hw =>
        hrev_girth k hk1 (by rw [hin] at hk2; omega) u (hlift_rev _ k _ _ hw)
  obtain ⟨j, hj_mem, hj_sink⟩ := hsink_out
  obtain ⟨r, hr_mem, hr_sink⟩ := hsink_in
  have hj_out_gap : D.outN j ⊆ D.gapN i0 := by
    intro x hx
    rw [OrientedDigraph.mem_outN_iff] at hx; rw [OrientedDigraph.mem_outN_iff] at hj_mem
    rw [OrientedDigraph.mem_gapN_iff]
    refine ⟨(fun h => by rw [← h, D.oriented i0 j hj_mem] at hx; cases hx), ?_, ?_⟩
    · by_contra h1; simp only [Bool.not_eq_false] at h1
      have := hj_sink x (D.mem_outN_iff.mpr h1); rw [hx] at this; cases this
    · by_contra h2; simp only [Bool.not_eq_false] at h2
      exact hgirth 3 (by norm_num) (by norm_num) i0 ⟨j, hj_mem, x, hx, i0, h2, rfl⟩
  have hr_in_gap : D.inN r ⊆ D.gapN i0 := by
    intro x hx
    rw [OrientedDigraph.mem_inN_iff] at hx; rw [OrientedDigraph.mem_inN_iff] at hr_mem
    rw [OrientedDigraph.mem_gapN_iff]
    refine ⟨(fun h => by rw [← h, D.oriented r i0 hr_mem] at hx; cases hx), ?_, ?_⟩
    · by_contra h1; simp only [Bool.not_eq_false] at h1
      exact hgirth 3 (by norm_num) (by norm_num) i0 ⟨x, h1, r, hx, i0, hr_mem, rfl⟩
    · by_contra h2; simp only [Bool.not_eq_false] at h2
      have := hr_sink x (D.mem_inN_iff.mpr h2)
      change D.adj x r = false at this; rw [hx] at this; cases this
  have hdisj : Disjoint (D.outN j) (D.inN r) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [OrientedDigraph.mem_outN_iff] at hx1 hj_mem
    rw [OrientedDigraph.mem_inN_iff] at hx2 hr_mem
    exact hgirth 4 (by norm_num) (by norm_num) i0 ⟨j, hj_mem, x, hx1, r, hx2, i0, hr_mem, rfl⟩
  have hgap_ge : 2 * d ≤ (D.gapN i0).card := by
    calc 2 * d = (D.outN j).card + (D.inN r).card := by rw [hout j, hin r]; omega
      _ = (D.outN j ∪ D.inN r).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (D.gapN i0).card := Finset.card_le_card (Finset.union_subset hj_out_gap hr_in_gap)
  have hcard := D.card_out_in_gap i0
  rw [hout i0, hin i0, hn] at hcard; omega

/-- **T46 §1.4 Gram Lower Bound**: On a `d`-in/outregular `q = 4` digraph on `n = 4 d` vertices,
`2 * n * d^4 / (n - 1) ≤ ‖A^2‖_F^2 ≤ ‖Aᵀ A‖_F^2`. -/
theorem branch1_outreg_q4_gram_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (d : ℕ)
    (hn : 2 ≤ Fintype.card V)
    (hout : ∀ i, (D.outN i).card = d)
    (_hin : ∀ i, (D.inN i).card = d)
    (hgirth : D.NoShortCycle 4) :
    let n : ℝ := (Fintype.card V : ℝ)
    let A2 : V → V → ℝ := fun i j => ∑ k, D.A i k * D.A k j
    let C : V → V → ℝ := fun i j => ∑ k, D.A k i * D.A k j
    2 * n * (d : ℝ) ^ 4 / (n - 1) ≤ (∑ i, ∑ j, (A2 i j) ^ 2) ∧
    (∑ i, ∑ j, (A2 i j) ^ 2) ≤ (∑ i, ∑ j, (C i j) ^ 2) := by
  intro n A2 C
  have hN_pos : 0 < n - 1 := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    linarith
  have hno_opp : ∀ i j, A2 i j ≠ 0 → A2 j i = 0 := by
    intro i j hne
    by_contra h2
    have hex1 : ∃ k1, D.A i k1 * D.A k1 j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun k _ => hall k)
    have hex2 : ∃ k2, D.A j k2 * D.A k2 i ≠ 0 := by
      by_contra hall; push Not at hall
      exact h2 (Finset.sum_eq_zero fun k _ => hall k)
    obtain ⟨k1, hk1⟩ := hex1
    obtain ⟨k2, hk2⟩ := hex2
    have ha : ∀ u v, D.A u v ≠ 0 → D.adj u v = true := fun u v h => by
      unfold OrientedDigraph.A at h; by_contra hf; simp [hf] at h
    exact hgirth 4 (by norm_num) (by norm_num) i
      ⟨k1, ha i k1 (left_ne_zero_of_mul hk1),
       j, ha k1 j (right_ne_zero_of_mul hk1),
       k2, ha j k2 (left_ne_zero_of_mul hk2),
       i, ha k2 i (right_ne_zero_of_mul hk2), rfl⟩
  let S : Finset (V × V) := Finset.univ.filter fun p => p.1 ≠ p.2 ∧ A2 p.1 p.2 ≠ 0
  have hdiag_zero : ∀ i, A2 i i = 0 := fun i =>
    Finset.sum_eq_zero fun k _ => by
      simp only [OrientedDigraph.A]
      by_cases h1 : D.adj i k = true
      · simp [h1, D.oriented i k h1]
      · simp [h1]
  have hS_card : 2 * (S.card : ℝ) ≤ n * (n - 1) := by
    let S' : Finset (V × V) := S.image Prod.swap
    have hdisj : Disjoint S S' := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp2
      have h1 := (Finset.mem_filter.mp hp1).2.2
      have h2 := (Finset.mem_filter.mp hq).2.2
      rw [← hqp] at h1
      exact h1 (hno_opp q.1 q.2 h2)
    have hsub : S ∪ S' ⊆ Finset.univ.filter (fun p : V × V => p.1 ≠ p.2) := by
      intro p hp
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (Finset.mem_filter.mp hp1).2.1
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp2
        exact (Finset.mem_filter.mp hq).2.1.symm
    have hcard_swap : S'.card = S.card :=
      Finset.card_image_of_injective S Prod.swap_injective
    have hcard_off : (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)).card =
        Fintype.card V * (Fintype.card V - 1) := by
      have h := Finset.card_sdiff (s := Finset.univ.filter (fun p : V × V => p.1 = p.2))
        (t := (Finset.univ : Finset (V × V)))
      have heq : Finset.univ.filter (fun p : V × V => p.1 ≠ p.2) =
          Finset.univ \ Finset.univ.filter (fun p : V × V => p.1 = p.2) := by
        ext p; simp
      have hdiag : (Finset.univ.filter (fun p : V × V => p.1 = p.2)).card = Fintype.card V := by
        have : Finset.univ.filter (fun p : V × V => p.1 = p.2) =
            Finset.univ.image (fun v : V => (v, v)) := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
      rw [heq, h, Finset.inter_univ, Finset.card_univ, Fintype.card_prod, hdiag]
      have : Fintype.card V * Fintype.card V - Fintype.card V =
          Fintype.card V * (Fintype.card V - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      exact this
    have hnat : 2 * S.card ≤ Fintype.card V * (Fintype.card V - 1) := by
      calc 2 * S.card = S.card + S'.card := by rw [hcard_swap]; omega
        _ = (S ∪ S').card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ = Fintype.card V * (Fintype.card V - 1) := hcard_off
    have hreal : (2 * S.card : ℝ) ≤ ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hreal
    simpa [n] using hreal
  have hsum_A2 : ∑ p ∈ S, A2 p.1 p.2 = n * (d : ℝ) ^ 2 := by
    have h1 : ∑ p ∈ S, A2 p.1 p.2 = ∑ i : V, ∑ j : V, A2 i j := by
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_subset (Finset.subset_univ S) fun p _ hp => by
        rw [Finset.mem_filter] at hp; push Not at hp
        by_cases hne : p.1 = p.2
        · rw [hne, hdiag_zero]
        · exact hp (Finset.mem_univ p) hne
    rw [h1]
    have h2 : ∑ i : V, ∑ j : V, A2 i j = ∑ i : V, ∑ k : V, D.A i k * (∑ j : V, D.A k j) := by
      apply Finset.sum_congr rfl; intro i _
      dsimp only [A2]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    rw [h2]
    have hrowA : ∀ k : V, ∑ j : V, D.A k j = (d : ℝ) := fun k => by
      have := D.sum_A_mul (fun _ => (1 : ℝ)) k
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hout k] at this
      exact this
    have hsumA_all : ∑ i : V, ∑ k : V, D.A i k = n * (d : ℝ) := by
      dsimp only [n]; simp_rw [hrowA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ∑ i : V, ∑ k : V, D.A i k * (∑ j : V, D.A k j)
        = ∑ i : V, ∑ k : V, D.A i k * (d : ℝ) := by simp_rw [hrowA]
      _ = (∑ i : V, ∑ k : V, D.A i k) * (d : ℝ) := by simp_rw [← Finset.sum_mul]
      _ = n * (d : ℝ) ^ 2 := by rw [hsumA_all]; ring
  have hsum_sq_eq : ∑ i : V, ∑ j : V, (A2 i j) ^ 2 = ∑ p ∈ S, (A2 p.1 p.2) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    symm; exact Finset.sum_subset (Finset.subset_univ S) fun p _ hp => by
      rw [Finset.mem_filter] at hp; push Not at hp
      by_cases hne : p.1 = p.2
      · rw [hne, hdiag_zero]; ring
      · rw [hp (Finset.mem_univ p) hne]; ring
  have hcs1 : (∑ p ∈ S, A2 p.1 p.2) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, (A2 p.1 p.2) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun p => A2 p.1 p.2)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hlow : 2 * n * (d : ℝ) ^ 4 / (n - 1) ≤ ∑ i : V, ∑ j : V, (A2 i j) ^ 2 := by
    rw [hsum_sq_eq]; rw [hsum_A2] at hcs1
    have hsq_nn : 0 ≤ ∑ p ∈ S, (A2 p.1 p.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul : (n * (d : ℝ) ^ 2) ^ 2 ≤ (n * (n - 1) / 2) * ∑ p ∈ S, (A2 p.1 p.2) ^ 2 := by
      have : (S.card : ℝ) ≤ n * (n - 1) / 2 := by linarith only [hS_card]
      exact hcs1.trans (mul_le_mul_of_nonneg_right this hsq_nn)
    rw [div_le_iff₀ hN_pos]
    have hn_pos : 0 < n := by dsimp only [n]; positivity
    nlinarith only [hmul, hn_pos]
  let Bmat : V → V → ℝ := fun i j => ∑ k, D.A i k * D.A j k
  have hgram_eq : ∑ i, ∑ j, (A2 i j) ^ 2 = ∑ u, ∑ v, C u v * Bmat u v := by
    have h1 : ∀ i j, (A2 i j) ^ 2 = ∑ u, ∑ v, D.A i u * D.A u j * D.A i v * D.A v j := by
      intro i j; dsimp only [A2]; rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp_rw [h1]
    calc ∑ i, ∑ j, ∑ u, ∑ v, D.A i u * D.A u j * D.A i v * D.A v j
        = ∑ i, ∑ u, ∑ v, ∑ j, D.A i u * D.A u j * D.A i v * D.A v j :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ i, ∑ j, D.A i u * D.A u j * D.A i v * D.A v j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ v, C u v * Bmat u v :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            dsimp only [C, Bmat]; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
  have hBmat_eq_C : ∑ u, ∑ v, (Bmat u v) ^ 2 = ∑ u, ∑ v, (C u v) ^ 2 := by
    have hL : ∑ u, ∑ v, (Bmat u v) ^ 2 =
        ∑ u, ∑ v, ∑ i, ∑ j, D.A u i * D.A v i * D.A u j * D.A v j :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        dsimp only [Bmat]; rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    have hR : ∑ i, ∑ j, (C i j) ^ 2 =
        ∑ i, ∑ j, ∑ u, ∑ v, D.A u i * D.A u j * D.A v i * D.A v j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp only [C]; rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    rw [hL, hR]
    -- Reorder `(u, v, i, j) ↦ (i, j, u, v)`.
    calc ∑ u, ∑ v, ∑ i, ∑ j, D.A u i * D.A v i * D.A u j * D.A v j
        = ∑ u, ∑ i, ∑ v, ∑ j, D.A u i * D.A v i * D.A u j * D.A v j :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ i, ∑ u, ∑ v, ∑ j, D.A u i * D.A v i * D.A u j * D.A v j := Finset.sum_comm
      _ = ∑ i, ∑ u, ∑ j, ∑ v, D.A u i * D.A v i * D.A u j * D.A v j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ u, ∑ v, D.A u i * D.A v i * D.A u j * D.A v j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ u, ∑ v, D.A u i * D.A u j * D.A v i * D.A v j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hcs2 : (∑ u, ∑ v, C u v * Bmat u v) ^ 2 ≤
      (∑ u, ∑ v, (C u v) ^ 2) * (∑ u, ∑ v, (Bmat u v) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
      (fun p => C p.1 p.2) (fun p => Bmat p.1 p.2)
    have h1 : ∑ p : V × V, C p.1 p.2 * Bmat p.1 p.2 = ∑ u, ∑ v, C u v * Bmat u v :=
      Fintype.sum_prod_type' (fun u v => C u v * Bmat u v)
    have h2 : ∑ p : V × V, (C p.1 p.2) ^ 2 = ∑ u, ∑ v, (C u v) ^ 2 :=
      Fintype.sum_prod_type' (fun u v => (C u v) ^ 2)
    have h3 : ∑ p : V × V, (Bmat p.1 p.2) ^ 2 = ∑ u, ∑ v, (Bmat u v) ^ 2 :=
      Fintype.sum_prod_type' (fun u v => (Bmat u v) ^ 2)
    rwa [h1, h2, h3] at h
  refine ⟨hlow, ?_⟩
  rw [hgram_eq]
  rw [hBmat_eq_C] at hcs2
  have hC_nn : 0 ≤ ∑ u, ∑ v, (C u v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCB_nn : 0 ≤ ∑ u, ∑ v, C u v * Bmat u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (D.A_nonneg _ _) (D.A_nonneg _ _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (D.A_nonneg _ _) (D.A_nonneg _ _))
  nlinarith only [hcs2, hC_nn, hCB_nn]



/-- **T46 §1.4 Finite Outregular Branch 1 Exclusion at `q = 4`**:
No finite `d`-outregular oriented digraph of directed girth `> 4` with `n ≥ 5` and `n ≤ 4 * d`
can satisfy proper-deletion threshold validity `VA ≥ b^2`. -/
theorem branch1_outreg_q4_excluded {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (d : ℕ)
    (hn : 5 ≤ Fintype.card V)
    (hreg : ∀ i, (D.outN i).card = d)
    (ha_nn : Fintype.card V ≤ 4 * d)
    (hgirth : D.NoShortCycle 4)
    (hdel : ∀ (i : V) (x : V → ℝ) (b : ℝ), (∀ j, 0 ≤ x j) → x i = 0 → 0 ≤ b →
      b ^ 2 ≤ (∑ j ∈ Finset.univ.erase i, (posPart (b - 4 * ∑ l, D.A j l * x l)) ^ 2) +
        (4 / (4 - 2)) * D.Fquad x) : False := by
  obtain ⟨hn_eq, hin⟩ := branch1_outreg_q4_forces_balanced D d hn hreg ha_nn hdel
  have hd5 : 5 ≤ d := branch1_outreg_q4_d_ge_5 D d hn_eq hreg hin hgirth
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eqR : n = 4 * (d : ℝ) := by dsimp only [n]; exact_mod_cast hn_eq
  have hd5R : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hn_pos : 0 < n := by linarith
  have hN_pos : 0 < n - 1 := by linarith
  let C : V → V → ℝ := fun j i => ∑ k, D.A k j * D.A k i
  let R0 : ℝ := 16 * (d : ℝ) ^ 2 + 4 * (d : ℝ)
  have hR0_pos : 0 < R0 := by dsimp only [R0]; positivity
  let G : V → V → ℝ := fun j i =>
    if j = i then 0 else 2 * (2 * (d : ℝ) - 1 - D.F j i) - 16 * C j i
  -- Feasibility and quadratic upper bound at `x_j = 1 + v_j` (`v_i = 0`, `v_j ≥ -1`, `b = n`).
  have hC_nonneg : ∀ j i, 0 ≤ C j i := fun j i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (D.A_nonneg k j) (D.A_nonneg k i)
  have hC_symm : ∀ j i, C j i = C i j := fun j i =>
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hC_diag : ∀ i, C i i = (d : ℝ) := fun i => by
    dsimp only [C]; simp_rw [← sq, D.A_sq_eq]
    have := D.sum_AT_mul (fun _ => (1 : ℝ)) i
    simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hin i] at this
    exact this
  have hC_row_sum : ∀ j, ∑ i, C j i = (d : ℝ) ^ 2 := fun j => by
    dsimp only [C]; rw [Finset.sum_comm]
    have hsum_out : ∀ k, ∑ i, D.A k i = (d : ℝ) := fun k => by
      have := D.sum_A_mul (fun _ => (1 : ℝ)) k
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg k] at this
      exact this
    calc ∑ k, ∑ i, D.A k j * D.A k i
        = ∑ k, D.A k j * (∑ i, D.A k i) := Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = ∑ k, D.A k j * (d : ℝ) := by simp_rw [hsum_out]
      _ = (∑ k, D.A k j) * (d : ℝ) := (Finset.sum_mul ..).symm
      _ = (d : ℝ) ^ 2 := by
            have := D.sum_AT_mul (fun _ => (1 : ℝ)) j
            simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hin j] at this
            rw [this]; ring
  have hF_row_sum : ∀ j, ∑ i, D.F j i = 2 * (d : ℝ) - 1 := fun j => by
    have hp := D.partition_sum (fun _ => (1 : ℝ)) j
    rw [← D.sum_F_mul] at hp
    simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hreg j, hin j] at hp
    have : (Fintype.card V : ℝ) = 4 * (d : ℝ) := hn_eqR
    linarith only [hp, this]
  have hG_upper : ∀ j i, G j i ≤ 4 * (d : ℝ) := fun j i => by
    dsimp only [G]; by_cases hji : j = i
    · simp only [hji, ite_true]; linarith
    · simp only [hji, ite_false]
      linarith [hC_nonneg j i, D.F_nonneg j i]
  have hG_F_bound : ∑ i, ∑ j, (G j i) ^ 2 ≤ 4 * n * R0 := by
    have hper_i : ∀ i : V, ∑ j, (G j i) ^ 2 ≤ 4 * R0 := by
      intro i
      let v : V → ℝ := fun j => -G j i / R0
      let x : V → ℝ := fun j => if j = i then 0 else 1 + v j
      have hx_nn : ∀ j, 0 ≤ x j := fun j => by
        dsimp only [x, v]; by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ite_false]
          have h1 : G j i ≤ R0 := (hG_upper j i).trans (by dsimp only [R0]; nlinarith)
          rw [show 1 + -G j i / R0 = (R0 - G j i) / R0 by field_simp [hR0_pos.ne']; ring]
          exact div_nonneg (by linarith) hR0_pos.le
      have hxi : x i = 0 := by simp [x]
      have hd_i := hdel i x n hx_nn hxi hn_pos.le
      have hclip_le : ∑ j ∈ Finset.univ.erase i, (posPart (n - 4 * ∑ l, D.A j l * x l)) ^ 2 ≤
          ∑ j, (n - 4 * ∑ l, D.A j l * x l) ^ 2 := by
        have h1 : ∀ j, (posPart (n - 4 * ∑ l, D.A j l * x l)) ^ 2 ≤
            (n - 4 * ∑ l, D.A j l * x l) ^ 2 := fun j => by
          unfold posPart; by_cases ht : 0 ≤ n - 4 * ∑ l, D.A j l * x l
          · rw [max_eq_right ht]
          · push Not at ht; rw [max_eq_left ht.le]; nlinarith
        calc ∑ j ∈ Finset.univ.erase i, (posPart (n - 4 * ∑ l, D.A j l * x l)) ^ 2
            ≤ ∑ j ∈ Finset.univ.erase i, (n - 4 * ∑ l, D.A j l * x l) ^ 2 :=
              Finset.sum_le_sum fun j _ => h1 j
          _ ≤ ∑ j, (n - 4 * ∑ l, D.A j l * x l) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
      have hvi : v i = 0 := by simp [v, G]
      have hx_eq : ∀ l, x l = 1 - (if l = i then 1 else 0) + v l := fun l => by
        dsimp only [x]; by_cases hli : l = i <;> simp [hli, hvi]
      have hord_exp : (∑ j, (n - 4 * ∑ l, D.A j l * x l) ^ 2) + 2 * D.Fquad x - n ^ 2 =
          4 + 2 * (∑ j, G j i * v j) +
          (16 * (∑ j, ∑ l, C j l * v j * v l) + 2 * D.Fquad v) := by
        have hres : ∀ j, n - 4 * ∑ l, D.A j l * x l = 4 * D.A j i - 4 * ∑ l, D.A j l * v l := by
          intro j
          have hsum_A : ∑ l, D.A j l = (d : ℝ) := by
            have := D.sum_A_mul (fun _ => (1 : ℝ)) j
            simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
            exact this
          have hAx : ∑ l, D.A j l * x l = (d : ℝ) - D.A j i + ∑ l, D.A j l * v l := by
            have ht : ∀ l, D.A j l * x l = D.A j l - (if l = i then D.A j i else 0) + D.A j l * v l := by
              intro l; rw [hx_eq l]
              by_cases hli : l = i
              · simp [hli]
              · simp [hli]; ring
            simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsum_A]
          rw [hAx, hn_eqR]; ring
        have hsq_sum : ∑ j, (4 * D.A j i - 4 * ∑ l, D.A j l * v l) ^ 2 =
            16 * (d : ℝ) - 32 * (∑ l, C l i * v l) + 16 * (∑ j, ∑ l, C j l * v j * v l) := by
          have ht : ∀ j, (4 * D.A j i - 4 * ∑ l, D.A j l * v l) ^ 2 =
              16 * (D.A j i) ^ 2 - 32 * (D.A j i * ∑ l, D.A j l * v l) +
              16 * (∑ l, D.A j l * v l) ^ 2 := fun j => by ring
          simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1 : ∑ j, (D.A j i) ^ 2 = (d : ℝ) := by
            simp_rw [D.A_sq_eq]
            have := D.sum_AT_mul (fun _ => (1 : ℝ)) i
            simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hin i] at this
            exact this
          have h2 : ∑ j, D.A j i * ∑ l, D.A j l * v l = ∑ l, C l i * v l := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro l _
            dsimp only [C]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
          have h3 : ∑ j, (∑ l, D.A j l * v l) ^ 2 = ∑ u, ∑ l, C u l * v u * v l := by
            have ht' : ∀ j, (∑ l, D.A j l * v l) ^ 2 =
                ∑ u, ∑ l, D.A j u * D.A j l * v u * v l := fun j => by
              rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
            simp_rw [ht']; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro l _
            dsimp only [C]; rw [Finset.sum_mul, Finset.sum_mul]
          rw [h1, h2, h3]
        have hF_exp : D.Fquad x = (n - 2) * (2 * (d : ℝ) - 1) +
            2 * (∑ j, (2 * (d : ℝ) - 1 - D.F j i) * v j) + D.Fquad v := by
          let x0 : V → ℝ := fun l => 1 - (if l = i then 1 else 0)
          have ht : ∀ j l, D.F j l * x j * x l =
              D.F j l * x0 j * x0 l + (D.F j l * x0 l * v j + D.F j l * x0 j * v l) +
              D.F j l * v j * v l := fun j l => by
            dsimp only [x0]; rw [hx_eq j, hx_eq l]; ring
          unfold OrientedDigraph.Fquad; simp_rw [ht, Finset.sum_add_distrib]
          have h0 : ∑ j, ∑ l, D.F j l * x0 j * x0 l = (n - 2) * (2 * (d : ℝ) - 1) := by
            have ht0 : ∀ j l, D.F j l * x0 j * x0 l =
                D.F j l - (if j = i then D.F i l else 0) - (if l = i then D.F j i else 0) := by
              intro j l; dsimp only [x0]
              by_cases hji : j = i
              · subst hji; by_cases hli : l = j <;> simp [hli, D.F_self]
              · by_cases hli : l = i <;> simp [hji, hli]
            simp_rw [ht0, Finset.sum_sub_distrib]
            have hA1 : ∑ j : V, ∑ l : V, D.F j l = n * (2 * (d : ℝ) - 1) := by
              dsimp only [n]; simp_rw [hF_row_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hA2 : ∑ j : V, ∑ l : V, (if j = i then D.F i l else 0) = 2 * (d : ℝ) - 1 := by
              have : ∀ j : V, ∑ l : V, (if j = i then D.F i l else 0) =
                  if j = i then ∑ l, D.F i l else 0 := fun j => by by_cases hj : j = i <;> simp [hj]
              simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hF_row_sum]
            have hA3 : ∑ j : V, ∑ l : V, (if l = i then D.F j i else 0) = 2 * (d : ℝ) - 1 := by
              simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              have : ∑ j, D.F j i = ∑ j, D.F i j := Finset.sum_congr rfl fun j _ => D.F_symm j i
              rw [this, hF_row_sum]
            rw [hA1, hA2, hA3]; ring
          have hlin : ∑ j, ∑ l, (D.F j l * x0 l * v j + D.F j l * x0 j * v l) =
              2 * ∑ j, (2 * (d : ℝ) - 1 - D.F j i) * v j := by
            have hsp : ∑ j, ∑ l, (D.F j l * x0 l * v j + D.F j l * x0 j * v l) =
                (∑ j, ∑ l, D.F j l * x0 l * v j) + (∑ j, ∑ l, D.F j l * x0 j * v l) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
            rw [hsp]
            have hsym : ∑ j, ∑ l, D.F j l * x0 j * v l = ∑ j, ∑ l, D.F j l * x0 l * v j := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro l _; rw [D.F_symm l j]
            rw [hsym]
            have hone : ∑ j, ∑ l, D.F j l * x0 l * v j =
                ∑ j, (2 * (d : ℝ) - 1 - D.F j i) * v j := by
              apply Finset.sum_congr rfl; intro j _; rw [← Finset.sum_mul]; congr 1
              have : ∀ l, D.F j l * x0 l = D.F j l - (if l = i then D.F j i else 0) := by
                intro l; dsimp only [x0]; by_cases hli : l = i <;> simp [hli]
              simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ite_true, hF_row_sum]
            rw [hone]; ring
          have hlin_s : (∑ j, ∑ l, D.F j l * x0 l * v j) + (∑ j, ∑ l, D.F j l * x0 j * v l) =
              2 * ∑ j, (2 * (d : ℝ) - 1 - D.F j i) * v j := by
            rw [← hlin, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => (Finset.sum_add_distrib ..).symm
          rw [h0, hlin_s]
        have hG_sum : ∑ j, G j i * v j =
            2 * (∑ j, (2 * (d : ℝ) - 1 - D.F j i) * v j) - 16 * (∑ j, C j i * v j) := by
          have ht : ∀ j, G j i * v j =
              2 * ((2 * (d : ℝ) - 1 - D.F j i) * v j) - 16 * (C j i * v j) := by
            intro j; dsimp only [G]
            by_cases hji : j = i
            · subst hji; simp [hvi]
            · simp [hji]; ring
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hconst : 16 * (d : ℝ) + 2 * ((n - 2) * (2 * (d : ℝ) - 1)) - n ^ 2 = 4 := by
          rw [hn_eqR]; ring
        simp_rw [hres]; rw [hsq_sum, hF_exp, hG_sum]
        linarith only [hconst]
      have hquad_le : 16 * (∑ j, ∑ l, C j l * v j * v l) + 2 * D.Fquad v ≤
          R0 * ∑ j, (v j) ^ 2 := by
        have hM_le : ∀ (M : V → V → ℝ) (rowS : ℝ),
            (∀ j l, 0 ≤ M j l) → (∀ j l, M j l = M l j) → (∀ j, ∑ l, M j l = rowS) →
            ∑ j, ∑ l, M j l * v j * v l ≤ rowS * ∑ j, (v j) ^ 2 := by
          intro M rowS hMnn hMsym hMrow
          have hsq_nn : 0 ≤ ∑ j, ∑ l, M j l * (v j - v l) ^ 2 :=
            Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
              mul_nonneg (hMnn j l) (sq_nonneg _)
          have hexp : ∑ j, ∑ l, M j l * (v j - v l) ^ 2 =
              2 * rowS * (∑ j, (v j) ^ 2) - 2 * ∑ j, ∑ l, M j l * v j * v l := by
            have ht : ∀ j l, M j l * (v j - v l) ^ 2 =
                M j l * (v j) ^ 2 + M j l * (v l) ^ 2 - 2 * (M j l * v j * v l) := by
              intro j l; ring
            simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 : ∑ j, ∑ l, M j l * (v j) ^ 2 = rowS * ∑ j, (v j) ^ 2 := by
              simp_rw [← Finset.sum_mul, hMrow, ← Finset.mul_sum]
            have h2 : ∑ j, ∑ l, M j l * (v l) ^ 2 = rowS * ∑ l, (v l) ^ 2 := by
              rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
              have : ∀ l, ∑ j, M j l = rowS := fun l => by
                calc ∑ j, M j l = ∑ j, M l j := Finset.sum_congr rfl fun j _ => hMsym j l
                  _ = rowS := hMrow l
              simp_rw [this, ← Finset.mul_sum]
            rw [h1, h2]; ring
          linarith only [hsq_nn, hexp]
        have hC_bd := hM_le C ((d : ℝ) ^ 2) hC_nonneg hC_symm hC_row_sum
        have hF_bd := hM_le D.F (2 * (d : ℝ) - 1) D.F_nonneg D.F_symm hF_row_sum
        unfold OrientedDigraph.Fquad
        dsimp only [R0]
        nlinarith only [hC_bd, hF_bd, Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (v j)]
      have heval : 2 * (∑ j, G j i * v j) + R0 * ∑ j, (v j) ^ 2 = -(∑ j, (G j i) ^ 2) / R0 := by
        have ht1 : ∀ j, G j i * v j = -(G j i) ^ 2 / R0 := fun j => by dsimp only [v]; ring
        have ht2 : ∀ j, (v j) ^ 2 = (G j i) ^ 2 / R0 ^ 2 := fun j => by dsimp only [v]; ring
        simp_rw [ht1, ht2, ← Finset.sum_div]; field_simp [hR0_pos.ne']
        rw [Finset.sum_neg_distrib]; ring
      have hineq : 0 ≤ 4 + -(∑ j, (G j i) ^ 2) / R0 := by
        have h42 : (4 : ℝ) / (4 - 2) = 2 := by norm_num
        rw [h42] at hd_i
        linarith only [hd_i, hclip_le, hord_exp, hquad_le, heval]
      have : (∑ j, (G j i) ^ 2) / R0 ≤ 4 := by rw [neg_div] at hineq; linarith only [hineq]
      rwa [div_le_iff₀ hR0_pos] at this
    calc ∑ i, ∑ j, (G j i) ^ 2 ≤ ∑ _i : V, 4 * R0 := Finset.sum_le_sum fun i _ => hper_i i
      _ = n * (4 * R0) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 4 * n * R0 := by ring
  -- Lower bound `‖G‖_F` using `‖C - (d/4) J - diag‖_F^2 ≥ d^4 - 9 d^3 / 4`!
  have hgram := branch1_outreg_q4_gram_lower_bound D d (by omega) hreg hin hgirth
  dsimp only at hgram
  have hC_F_low : (d : ℝ) ^ 4 ≤ ∑ j, ∑ i, (C j i) ^ 2 := by
    have h1 := hgram.2
    have h2 := hgram.1
    have h3 : (d : ℝ) ^ 4 ≤ 2 * n * (d : ℝ) ^ 4 / (n - 1) := by
      rw [le_div_iff₀ hN_pos]; nlinarith [pow_nonneg hd_pos.le 4, hn_pos]
    exact h3.trans (h2.trans h1)
  let C0 : V → V → ℝ := fun j i => if j = i then 0 else C j i - (d : ℝ) / 4
  have hC0_sq : (d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4 ≤ ∑ j, ∑ i, (C0 j i) ^ 2 := by
    have hcenter : ∑ j, ∑ i, (C j i - (d : ℝ) / 4) ^ 2 =
        (∑ j, ∑ i, (C j i) ^ 2) - (d : ℝ) ^ 4 := by
      have ht : ∀ j i, (C j i - (d : ℝ) / 4) ^ 2 =
          (C j i) ^ 2 - ((d : ℝ) / 2) * C j i + (d : ℝ) ^ 2 / 16 := fun j i => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hC_all : ∑ j, ∑ i, C j i = n * (d : ℝ) ^ 2 := by
        dsimp only [n]; simp_rw [hC_row_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h16 : ∑ _j : V, ∑ _i : V, (d : ℝ) ^ 2 / 16 = n * n * ((d : ℝ) ^ 2 / 16) := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hC_all, h16, hn_eqR]; ring
    have hdiag_loss : ∑ j, ∑ i, (C j i - (d : ℝ) / 4) ^ 2 =
        (∑ j, ∑ i, (C0 j i) ^ 2) + 9 * (d : ℝ) ^ 3 / 4 := by
      have ht : ∀ j i, (C j i - (d : ℝ) / 4) ^ 2 =
          (C0 j i) ^ 2 + (if j = i then (3 * (d : ℝ) / 4) ^ 2 else 0) := by
        intro j i; dsimp only [C0]
        by_cases hji : j = i
        · subst hji; simp [hC_diag]; ring
        · simp [hji]
      simp_rw [ht, Finset.sum_add_distrib]
      have hd_sum : ∑ j : V, ∑ i : V, (if j = i then (3 * (d : ℝ) / 4) ^ 2 else 0) =
          n * (3 * (d : ℝ) / 4) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      rw [hd_sum, hn_eqR]; ring
    have hge_low : 2 * n * (d : ℝ) ^ 4 / (n - 1) - (d : ℝ) ^ 4 ≥ (d : ℝ) ^ 4 := by
      have hmul : 2 * (d : ℝ) ^ 4 * (n - 1) ≤ 2 * n * (d : ℝ) ^ 4 := by
        nlinarith [pow_nonneg hd_pos.le 4]
      rw [ge_iff_le]
      have : 2 * (d : ℝ) ^ 4 ≤ 2 * n * (d : ℝ) ^ 4 / (n - 1) := by
        rw [le_div_iff₀ hN_pos]; exact hmul
      linarith
    linarith only [hgram.1, hgram.2, hcenter, hdiag_loss, hge_low]
  let E : V → V → ℝ := fun j i => if j = i then 0 else 2 * (1 + D.F j i)
  have hG_decomp : ∀ j i, G j i = -16 * C0 j i - E j i := by
    intro j i; dsimp only [G, C0, E]
    by_cases hji : j = i
    · subst hji; simp
    · simp only [hji, ite_false]; ring
  -- Triangle inequality on Frobenius norm: `16 ‖C0‖_F ≤ ‖G‖_F + ‖E‖_F ≤ 2 √(n R0) + 4 n`.
  have hE_F_le : ∑ j, ∑ i, (E j i) ^ 2 ≤ 16 * n ^ 2 := by
    calc ∑ j, ∑ i, (E j i) ^ 2
        ≤ ∑ _j : V, ∑ _i : V, (4 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
            dsimp only [E]; by_cases hji : j = i
            · simp [hji]
            · simp only [hji, ite_false]
              have hF0 := D.F_nonneg j i
              have hF1 : D.F j i ≤ 1 := by simp only [OrientedDigraph.F]; split_ifs <;> norm_num
              nlinarith
      _ = 16 * n ^ 2 := by simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have htri : 16 * Real.sqrt (∑ j, ∑ i, (C0 j i) ^ 2) ≤
      Real.sqrt (∑ j, ∑ i, (G j i) ^ 2) + Real.sqrt (∑ j, ∑ i, (E j i) ^ 2) := by
    have h16 : ∀ j i, -16 * C0 j i = G j i + E j i := fun j i => by linarith only [hG_decomp j i]
    have hsq_eq : 256 * ∑ j, ∑ i, (C0 j i) ^ 2 = ∑ j, ∑ i, (G j i + E j i) ^ 2 := by
      calc 256 * ∑ j, ∑ i, (C0 j i) ^ 2
          = ∑ j, ∑ i, (-16 * C0 j i) ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j, ∑ i, (G j i + E j i) ^ 2 :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h16 j i]
    have hcs : ∑ j, ∑ i, G j i * E j i ≤
        Real.sqrt (∑ j, ∑ i, (G j i) ^ 2) * Real.sqrt (∑ j, ∑ i, (E j i) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
        (fun p => G p.1 p.2) (fun p => E p.1 p.2)
      have h1 : ∑ p : V × V, G p.1 p.2 * E p.1 p.2 = ∑ j, ∑ i, G j i * E j i :=
        Fintype.sum_prod_type' (fun j i => G j i * E j i)
      have h2 : ∑ p : V × V, (G p.1 p.2) ^ 2 = ∑ j, ∑ i, (G j i) ^ 2 :=
        Fintype.sum_prod_type' (fun j i => (G j i) ^ 2)
      have h3 : ∑ p : V × V, (E p.1 p.2) ^ 2 = ∑ j, ∑ i, (E j i) ^ 2 :=
        Fintype.sum_prod_type' (fun j i => (E j i) ^ 2)
      rw [h1, h2, h3] at h
      have hGnn : 0 ≤ ∑ j, ∑ i, (G j i) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hEnn : 0 ≤ ∑ j, ∑ i, (E j i) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.sqrt_mul hGnn]
      exact le_of_sq_le_sq (h.trans_eq (Real.sq_sqrt (mul_nonneg hGnn hEnn)).symm) (Real.sqrt_nonneg _)
    have hexp : ∑ j, ∑ i, (G j i + E j i) ^ 2 =
        (∑ j, ∑ i, (G j i) ^ 2) + 2 * (∑ j, ∑ i, G j i * E j i) + (∑ j, ∑ i, (E j i) ^ 2) := by
      have ht : ∀ j i, (G j i + E j i) ^ 2 = (G j i) ^ 2 + 2 * (G j i * E j i) + (E j i) ^ 2 := by
        intro j i; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hC0nn : 0 ≤ ∑ j, ∑ i, (C0 j i) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hGnn : 0 ≤ ∑ j, ∑ i, (G j i) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hEnn : 0 ≤ ∑ j, ∑ i, (E j i) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_le : (16 * Real.sqrt (∑ j, ∑ i, (C0 j i) ^ 2)) ^ 2 ≤
        (Real.sqrt (∑ j, ∑ i, (G j i) ^ 2) + Real.sqrt (∑ j, ∑ i, (E j i) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC0nn, show (16 : ℝ) ^ 2 = 256 by norm_num, hsq_eq, hexp]
      nlinarith only [hcs, Real.sq_sqrt hGnn, Real.sq_sqrt hEnn]
    exact le_of_sq_le_sq hsq_le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hG_swap : ∑ j, ∑ i, (G j i) ^ 2 = ∑ i, ∑ j, (G j i) ^ 2 := Finset.sum_comm
  have hG_sqrt : Real.sqrt (∑ j, ∑ i, (G j i) ^ 2) ≤ 2 * Real.sqrt (n * R0) := by
    rw [hG_swap]
    have : 4 * n * R0 = (2 * Real.sqrt (n * R0)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hR0_pos.le)]; ring
    exact (Real.sqrt_le_sqrt hG_F_bound).trans_eq (by rw [this, Real.sqrt_sq (by positivity)])
  have hE_sqrt : Real.sqrt (∑ j, ∑ i, (E j i) ^ 2) ≤ 4 * n := by
    have : 16 * n ^ 2 = (4 * n) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hE_F_le).trans_eq (by rw [this, Real.sqrt_sq (by positivity)])
  have hineq_num : 16 * Real.sqrt ((d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4) ≤ 2 * Real.sqrt (n * R0) + 4 * n :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC0_sq) (by norm_num)).trans
      (htri.trans (add_le_add hG_sqrt hE_sqrt))
  -- Contradict `d ≥ 5` with pure polynomial algebra!
  have hnum_lt : 2 * Real.sqrt (n * R0) + 4 * n < 16 * Real.sqrt ((d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4) := by
    have hlhs_sq : (2 * Real.sqrt (n * R0)) ^ 2 = 256 * (d : ℝ) ^ 3 + 64 * (d : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hR0_pos.le)]; dsimp only [R0]; rw [hn_eqR]; ring
    have h4n : 4 * n = 16 * (d : ℝ) := by rw [hn_eqR]; ring
    have hrad_nn : 0 ≤ (d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4 := by
      nlinarith [pow_nonneg hd_pos.le 3, hd5R]
    -- Show `2 * sqrt(n * R0) < 16 * (sqrt(d^4 - 9 d^3 / 4) - d)`.
    have hsub_pos : 0 < Real.sqrt ((d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4) - (d : ℝ) := by
      have : (d : ℝ) ^ 2 < (d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4 := by
        have h1 : (d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4 - (d : ℝ) ^ 2 =
            (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 9 * (d : ℝ) / 4 - 1) := by ring
        have h2 : 0 < (d : ℝ) ^ 2 - 9 * (d : ℝ) / 4 - 1 := by nlinarith [hd5R]
        nlinarith [h1, h2, sq_pos_of_pos hd_pos]
      linarith [Real.lt_sqrt_of_sq_lt this]
    -- Even cleaner: compare squares with `2 * sqrt(n * R0) ≤ 16 * (d^(3/2)) * (1 + 1/(8d))`
    -- vs `16 * (sqrt(d^4 - 9 d^3 / 4) - d) ≥ 16 * (1.6 d^(3/2) - d)`.
    have hupper1 : 2 * Real.sqrt (n * R0) ≤ 16 * ((d : ℝ) * Real.sqrt (d : ℝ)) * (1 + 1 / (8 * (d : ℝ))) := by
      have hrhs_sq : (16 * ((d : ℝ) * Real.sqrt (d : ℝ)) * (1 + 1 / (8 * (d : ℝ)))) ^ 2 =
          256 * (d : ℝ) ^ 3 + 64 * (d : ℝ) ^ 2 + 4 * (d : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']; ring
      have : (2 * Real.sqrt (n * R0)) ^ 2 ≤
          (16 * ((d : ℝ) * Real.sqrt (d : ℝ)) * (1 + 1 / (8 * (d : ℝ)))) ^ 2 := by
        rw [hlhs_sq, hrhs_sq]; linarith [hd_pos]
      exact le_of_sq_le_sq this (by positivity)
    have hlower1 : (8 / 5 : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) ≤ Real.sqrt ((d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4) := by
      have : ((8 / 5 : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ))) ^ 2 ≤ (d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
        have : ((d : ℝ) ^ 4 - 9 * (d : ℝ) ^ 3 / 4) - (8 / 5 : ℝ) ^ 2 * ((d : ℝ) ^ 2 * (d : ℝ)) =
            (d : ℝ) ^ 3 * ((d : ℝ) - 481 / 100) := by ring
        nlinarith [this, hd5R, pow_nonneg hd_pos.le 3]
      exact Real.le_sqrt_of_sq_le this
    have hgap : (d : ℝ) * Real.sqrt (d : ℝ) * (1 + 1 / (8 * (d : ℝ))) + (d : ℝ) <
        (8 / 5 : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) := by
      -- Divide by `d > 0`: `sqrt d * (1 + 1/(8d)) + 1 < (8/5) * sqrt d`, i.e., `1 < sqrt d * (3/5 - 1/(8d))`.
      have hsqd : (22 / 10 : ℝ) < Real.sqrt (d : ℝ) := by
        exact Real.lt_sqrt_of_sq_lt (by norm_num; linarith [hd5R])
      have hcoef : (3 / 5 : ℝ) - 1 / (8 * (d : ℝ)) ≥ 23 / 40 := by
        have : 1 / (8 * (d : ℝ)) ≤ 1 / 40 := by
          apply one_div_le_one_div_of_le (by norm_num) (by linarith [hd5R])
        linarith
      have hmul : (1 : ℝ) < Real.sqrt (d : ℝ) * (3 / 5 - 1 / (8 * (d : ℝ))) := by
        have := mul_lt_mul_of_pos_right hsqd (by norm_num : (0 : ℝ) < 23 / 40)
        have hle := mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg (d : ℝ))
        linarith
      have hmul_d := mul_lt_mul_of_pos_left hmul hd_pos
      have : (d : ℝ) * (Real.sqrt (d : ℝ) * (3 / 5 - 1 / (8 * (d : ℝ)))) =
          (8 / 5 : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) -
          (d : ℝ) * Real.sqrt (d : ℝ) * (1 + 1 / (8 * (d : ℝ))) := by ring
      linarith only [hmul_d, this]
    linarith only [hupper1, hlower1, hgap, h4n]
  linarith only [hineq_num, hnum_lt]

/-- **T46 §1.4 Finite Inregular Branch 1 Exclusion at `q = 4`**:
Immediate corollary of `branch1_outreg_q4_excluded` applied to `D.rev`. -/
theorem branch1_inreg_q4_excluded {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (d : ℕ)
    (hn : 5 ≤ Fintype.card V)
    (hreg : ∀ i, (D.inN i).card = d)
    (ha_nn : Fintype.card V ≤ 4 * d)
    (hgirth : D.NoShortCycle 4)
    (hdel : ∀ (i : V) (x : V → ℝ) (b : ℝ), (∀ j, 0 ≤ x j) → x i = 0 → 0 ≤ b →
      b ^ 2 ≤ (∑ j ∈ Finset.univ.erase i, (posPart (b - 4 * ∑ l, D.A l j * x l)) ^ 2) +
        (4 / (4 - 2)) * D.Fquad x) : False := by
  have hrev_girth : D.rev.NoShortCycle 4 := by
    have hrev_walk : ∀ k u v, D.rev.DirWalk k u v → D.DirWalk k v u := by
      have hstep : ∀ k x y z, D.DirWalk k x y → D.adj y z = true → D.DirWalk (k + 1) x z := by
        intro k; induction k with
        | zero => intro x y z hxy hyz; subst hxy; exact ⟨z, hyz, rfl⟩
        | succ m ihm => rintro x y z ⟨t, hxt, hty⟩ hyz; exact ⟨t, hxt, ihm t y z hty hyz⟩
      intro k; induction k with
      | zero => intro u v h; exact h.symm
      | succ k ih => rintro u v ⟨w, h1, h2⟩; exact hstep k v w u (ih w v h2) h1
    intro k hk1 hk2 u hw; exact hgirth k hk1 hk2 u (hrev_walk k u u hw)
  exact branch1_outreg_q4_excluded D.rev d hn hreg ha_nn hrev_girth fun i x b hx hxi hb => by
    rw [D.Fquad_rev]; exact hdel i x b hx hxi hb

/-! ### Section 2: Signed Projection Erasure Inequality `(48.8)` (T48 §1.5) -/

/-- **T48 §1.5 `(48.8)` Signed Projection Erasure Inequality**:
At any `q ≥ 3`, `d`-outregular digraph on `n = q * d` vertices, and any real symmetric
idempotent projection `P0` killing `1` and `Aᵀ 1` (`∑_j P0_{ij} = 0`, `∑_j P0_{ij} |I_j| = 0`),
with `Δ = (2 * (q - 1) / (q - 2)) * n + 1` and `tr(P0) = n - r`, proper-deletion ordinary
excess nonnegativity implies:
`Δ * (n - r)^2 / n ≤ q^2 * ‖A P0‖_F^2 + (q / (q - 2)) * tr(F P0)`. -/
theorem signed_projection_erasure_ineq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (q : ℝ) (hq : 3 ≤ q) (d : ℕ)
    (hn_eq : (Fintype.card V : ℝ) = q * (d : ℝ))
    (hreg : ∀ i, (D.outN i).card = d)
    (P0 : V → V → ℝ)
    (hP_symm : ∀ i j, P0 i j = P0 j i)
    (hP_idem : ∀ i j, ∑ k, P0 i k * P0 k j = P0 i j)
    (hP_kill1 : ∀ i, ∑ j, P0 i j = 0)
    (hP_killV : ∀ i, ∑ j, P0 i j * ((D.inN j).card : ℝ) = 0)
    (hdel : ∀ (i : V) (x : V → ℝ) (b : ℝ), (∀ j, 0 ≤ x j) → x i = 0 → 0 ≤ b →
      b ^ 2 ≤ (∑ j ∈ Finset.univ.erase i, (posPart (b - q * ∑ l, D.A j l * x l)) ^ 2) +
        (q / (q - 2)) * D.Fquad x) :
    let n : ℝ := (Fintype.card V : ℝ)
    let h : ℝ := q - 2
    let k : ℝ := q - 1
    let Δ : ℝ := (2 * k / h) * n + 1
    let trP : ℝ := ∑ i, P0 i i
    let AP_F2 : ℝ := ∑ i, ∑ j, (∑ l, D.A i l * P0 l j) ^ 2
    let trFP : ℝ := ∑ i, ∑ j, D.F i j * P0 j i
    Δ * trP ^ 2 / n ≤ q ^ 2 * AP_F2 + (q / h) * trFP := by
  intro n h k Δ trP AP_F2 trFP
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := by dsimp only [h]; linarith
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hΔ_pos : 0 < Δ := by
    have hk0 : 0 < k := by dsimp only [k]; linarith
    dsimp only [Δ]; positivity
  -- Base ordinary excess at `(1, n + 1)` equals `-Δ`!
  have hsum_A : ∀ j, ∑ l, D.A j l = (d : ℝ) := fun j => by
    have := D.sum_A_mul (fun _ => (1 : ℝ)) j
    simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
    exact this
  have hsum_in : ∑ j : V, ((D.inN j).card : ℝ) = n * (d : ℝ) := by
    have h1 : ∑ j : V, ((D.inN j).card : ℝ) = ∑ j : V, ∑ l : V, D.A l j :=
      Finset.sum_congr rfl fun j _ => by
        have := D.sum_AT_mul (fun _ => (1 : ℝ)) j
        simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul] at this
        exact this.symm
    rw [h1, Finset.sum_comm]; simp_rw [hsum_A, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hbase_F : D.Fquad (fun _ => 1) = n * (n - 1 - 2 * (d : ℝ)) := by
    rw [D.Fquad_eq]
    have h1 : ∑ _i : V, (1 : ℝ) = n := by simp [n]
    have h2 : ∑ _i : V, (1 : ℝ) ^ 2 = n := by simp [n]
    have h3 : ∑ i : V, ∑ j : V, D.A i j * 1 * 1 = n * (d : ℝ) := by
      dsimp only [n]; simp_rw [mul_one, hsum_A, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, h2, h3]; ring
  have hbase : ordExcess D q (fun _ => 1) (n + 1) = -Δ := by
    unfold ordExcess; simp_rw [mul_one, hsum_A]
    have hnq : n - q * (d : ℝ) = 0 := by dsimp only [n]; linarith only [hn_eq]
    have hcard : ∑ _i : V, (n + 1 - q * (d : ℝ)) ^ 2 = n := by
      have : n + 1 - q * (d : ℝ) = 1 := by linarith only [hnq]
      simp [this, n]
    rw [hcard, hbase_F]; dsimp only [Δ, h, k]
    have hd_eq : (d : ℝ) = n / q := by dsimp only [n]; field_simp [hq0.ne']; linarith only [hn_eq]
    rw [hd_eq]
    have hq_ne : q ≠ 0 := hq0.ne'
    have hh_ne : q - 2 ≠ 0 := hh0.ne'
    field_simp [hq_ne, hh_ne]; ring
  -- Diagonal of `P0`: `0 ≤ P0 i i` and for each `i`, `Δ * (P0 i i)^2 ≤ quad(P0_{· i})`.
  have hP_diag_nn : ∀ i, 0 ≤ P0 i i := fun i => by
    rw [← hP_idem i i]
    exact Finset.sum_nonneg fun k _ => by rw [hP_symm k i]; exact mul_self_nonneg _
  have hP_per_i : ∀ i : V,
      Δ * (P0 i i) ^ 2 ≤
        q ^ 2 * (∑ j, (∑ l, D.A j l * P0 l i) ^ 2) + (q / h) * (∑ j, ∑ l, D.F j l * P0 j i * P0 l i) := by
    intro i
    let u : V → ℝ := fun l => P0 l i
    have hsum_u_sq : ∑ l, (u l) ^ 2 = P0 i i := by
      have := hP_idem i i
      simpa only [u, ← sq, hP_symm i _] using this
    by_cases hzero : P0 i i = 0
    · rw [hzero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      have hu0 : ∀ l, u l = 0 := fun l => by
        have h1 := Finset.single_le_sum (fun m _ => sq_nonneg (u m)) (Finset.mem_univ l)
        rw [hsum_u_sq, hzero] at h1
        exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
      have hP0 : ∀ l, P0 l i = 0 := hu0
      simp only [hP0, mul_zero, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, le_refl]
    · have hPi_pos : 0 < P0 i i := lt_of_le_of_ne (hP_diag_nn i) (Ne.symm hzero)
      obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image Finset.univ u ⟨i, Finset.mem_univ i⟩
      set m_i := u j0
      have hm_ge : P0 i i ≤ m_i := hj0_max i (Finset.mem_univ i)
      have hm_pos : 0 < m_i := lt_of_lt_of_le hPi_pos hm_ge
      let x : V → ℝ := fun l => 1 - u l / m_i
      have hx_nn : ∀ l, 0 ≤ x l := fun l => by
        dsimp only [x]
        have : u l / m_i ≤ 1 := (div_le_one hm_pos).mpr (hj0_max l (Finset.mem_univ l))
        linarith
      have hxj0 : x j0 = 0 := by dsimp only [x]; rw [div_self hm_pos.ne', sub_self]
      have hd_j0 := hdel j0 x (n + 1) hx_nn hxj0 (by linarith)
      have hclip_le : (∑ j ∈ Finset.univ.erase j0, (posPart (n + 1 - q * ∑ l, D.A j l * x l)) ^ 2) +
          (q / h) * D.Fquad x - (n + 1) ^ 2 ≤ ordExcess D q x (n + 1) := by
        unfold ordExcess
        have h1 : ∀ j, (posPart (n + 1 - q * ∑ l, D.A j l * x l)) ^ 2 ≤
            (n + 1 - q * ∑ l, D.A j l * x l) ^ 2 := fun j => by
          unfold posPart; by_cases ht : 0 ≤ n + 1 - q * ∑ l, D.A j l * x l
          · rw [max_eq_right ht]
          · push Not at ht; rw [max_eq_left ht.le]; nlinarith
        have h2 : ∑ j ∈ Finset.univ.erase j0, (posPart (n + 1 - q * ∑ l, D.A j l * x l)) ^ 2 ≤
            ∑ j, (n + 1 - q * ∑ l, D.A j l * x l) ^ 2 :=
          (Finset.sum_le_sum fun j _ => h1 j).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _)
        dsimp only [h]; linarith only [h2]
      have hord_ge : 0 ≤ ordExcess D q x (n + 1) := by
        have : (n + 1) ^ 2 ≤ (∑ j ∈ Finset.univ.erase j0, (posPart (n + 1 - q * ∑ l, D.A j l * x l)) ^ 2) +
            (q / h) * D.Fquad x := hd_j0
        linarith only [this, hclip_le]
      -- Linear term vanishes because `P0` kills `1` and `Aᵀ 1`!
      have hu_sum0 : ∑ l, u l = 0 := by
        calc ∑ l, P0 l i = ∑ l, P0 i l := Finset.sum_congr rfl fun l _ => hP_symm l i
          _ = 0 := hP_kill1 i
      have hu_V0 : ∑ l, u l * ((D.inN l).card : ℝ) = 0 := by
        calc ∑ l, P0 l i * ((D.inN l).card : ℝ)
            = ∑ l, P0 i l * ((D.inN l).card : ℝ) := Finset.sum_congr rfl fun l _ => by rw [hP_symm l i]
          _ = 0 := hP_killV i
      have hlin_A : ∑ j, ∑ l, D.A j l * u l = 0 := by
        rw [Finset.sum_comm]
        have h2 : ∀ l : V, ∑ j : V, D.A j l * u l = u l * ((D.inN l).card : ℝ) := fun l => by
          rw [← Finset.sum_mul]
          have := D.sum_AT_mul (fun _ => (1 : ℝ)) l
          simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul] at this
          rw [this, mul_comm]
        calc ∑ l : V, ∑ j : V, D.A j l * u l
            = ∑ l : V, u l * ((D.inN l).card : ℝ) := Finset.sum_congr rfl fun l _ => h2 l
          _ = 0 := hu_V0
      have hlin_F : ∑ j, ∑ l, D.F j l * u l = 0 := by
        have h1 : ∀ j, ∑ l, D.F j l * u l = -u j - ∑ l, D.A j l * u l - ∑ l, D.A l j * u l := by
          intro j; have hp := D.partition_sum u j
          rw [← D.sum_A_mul, ← D.sum_AT_mul, ← D.sum_F_mul, hu_sum0] at hp
          linarith only [hp]
        have hsum_neg : ∑ j, -u j = 0 := by rw [Finset.sum_neg_distrib, hu_sum0, neg_zero]
        have hsum_AT : ∑ j, ∑ l, D.A l j * u l = 0 := by
          rw [Finset.sum_comm]
          have : ∀ l, ∑ j, D.A l j * u l = (d : ℝ) * u l := fun l => by
            rw [← Finset.sum_mul, hsum_A]
          calc ∑ l, ∑ j, D.A l j * u l = ∑ l, (d : ℝ) * u l := Finset.sum_congr rfl fun l _ => this l
            _ = (d : ℝ) * ∑ l, u l := (Finset.mul_sum ..).symm
            _ = 0 := by rw [hu_sum0, mul_zero]
        calc ∑ j, ∑ l, D.F j l * u l
            = ∑ j, (-u j - ∑ l, D.A j l * u l - ∑ l, D.A l j * u l) := Finset.sum_congr rfl fun j _ => h1 j
          _ = (∑ j, -u j) - (∑ j, ∑ l, D.A j l * u l) - (∑ j, ∑ l, D.A l j * u l) := by
              simp_rw [Finset.sum_sub_distrib]
          _ = 0 := by rw [hsum_neg, hlin_A, hsum_AT]; ring
      have hord_exp : ordExcess D q x (n + 1) =
          -Δ + (1 / m_i) ^ 2 *
            (q ^ 2 * (∑ j, (∑ l, D.A j l * u l) ^ 2) + (q / h) * D.Fquad u) := by
        have hres : ∀ j, n + 1 - q * ∑ l, D.A j l * x l = 1 + (q / m_i) * ∑ l, D.A j l * u l := by
          intro j; dsimp only [x]
          have : ∑ l, D.A j l * (1 - u l / m_i) = (d : ℝ) - (∑ l, D.A j l * u l) / m_i := by
            have ht : ∀ l, D.A j l * (1 - u l / m_i) = D.A j l - (D.A j l * u l) / m_i := fun l => by ring
            simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_div, hsum_A]
          rw [this]; dsimp only [n]; rw [hn_eq]; ring
        have hsq_exp : ∑ j, (1 + (q / m_i) * ∑ l, D.A j l * u l) ^ 2 =
            n + (1 / m_i) ^ 2 * (q ^ 2 * ∑ j, (∑ l, D.A j l * u l) ^ 2) := by
          have ht : ∀ j, (1 + (q / m_i) * ∑ l, D.A j l * u l) ^ 2 =
              1 + (2 * q / m_i) * (∑ l, D.A j l * u l) +
              (1 / m_i) ^ 2 * (q ^ 2 * (∑ l, D.A j l * u l) ^ 2) := fun j => by ring
          simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hlin_A]
          simp [n]
        have hF_exp : D.Fquad x = D.Fquad (fun _ => 1) + (1 / m_i) ^ 2 * D.Fquad u := by
          unfold OrientedDigraph.Fquad; dsimp only [x]
          have ht : ∀ j l, D.F j l * (1 - u j / m_i) * (1 - u l / m_i) =
              D.F j l * 1 * 1 - (1 / m_i) * (D.F j l * u l) - (1 / m_i) * (D.F j l * u j) +
              (1 / m_i) ^ 2 * (D.F j l * u j * u l) := fun j l => by ring
          simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hlin_F]
          have hsym : ∑ j, ∑ l, D.F j l * u j = 0 := by
            rw [Finset.sum_comm]
            calc ∑ l, ∑ j, D.F j l * u j = ∑ l, ∑ j, D.F l j * u j :=
                    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [D.F_symm j l]
              _ = 0 := hlin_F
          rw [hsym]; ring
        unfold ordExcess; simp_rw [hres]; rw [hsq_exp, hF_exp]
        have hb := hbase; unfold ordExcess at hb
        simp_rw [mul_one, hsum_A, ← hn_eq] at hb
        have hcard : ∑ _i : V, (n + 1 - n) ^ 2 = n := by simp [n]
        rw [hcard] at hb
        dsimp only [h] at hb ⊢
        linarith only [hb]
      rw [hord_exp] at hord_ge
      have hmul := mul_le_mul_of_nonneg_left hord_ge (sq_nonneg m_i)
      have hm_ne : m_i ≠ 0 := hm_pos.ne'
      have hsimp : m_i ^ 2 * (-Δ + (1 / m_i) ^ 2 *
          (q ^ 2 * (∑ j, (∑ l, D.A j l * u l) ^ 2) + (q / h) * D.Fquad u)) =
          -Δ * m_i ^ 2 + (q ^ 2 * (∑ j, (∑ l, D.A j l * u l) ^ 2) + (q / h) * D.Fquad u) := by
        field_simp [hm_ne]
      rw [mul_zero, hsimp] at hmul
      have hsq_ge : (P0 i i) ^ 2 ≤ m_i ^ 2 := by nlinarith only [hPi_pos, hm_ge]
      unfold OrientedDigraph.Fquad at hmul
      nlinarith only [hmul, hsq_ge, hΔ_pos]
  have hsum_F_P : ∑ i, ∑ j, ∑ l, D.F j l * P0 j i * P0 l i = trFP := by
    calc ∑ i, ∑ j, ∑ l, D.F j l * P0 j i * P0 l i
        = ∑ j, ∑ l, D.F j l * (∑ i, P0 l i * P0 i j) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [hP_symm j i]; ring
      _ = ∑ j, ∑ l, D.F j l * P0 l j :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [hP_idem l j]
      _ = trFP := rfl
  have hsum_per := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hP_per_i i
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_per
  rw [hsum_F_P] at hsum_per
  have hcs : trP ^ 2 ≤ n * ∑ i, (P0 i i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) (fun i => P0 i i)
    simpa [trP, n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have hLHS : Δ * trP ^ 2 / n ≤ Δ * ∑ i, (P0 i i) ^ 2 := by
    rw [div_le_iff₀ hn_pos]; nlinarith only [hcs, hΔ_pos]
  have hAP_swap : ∑ i, ∑ j, (∑ l, D.A j l * P0 l i) ^ 2 = AP_F2 := Finset.sum_comm
  rw [hAP_swap] at hsum_per
  exact hLHS.trans hsum_per

/-! ### Section 3: Two-Cap `Φ_1 ≥ 0` on Marked-Arc & Triangle-Free Graphs at `q = 3` (T46 Thm 2A, `(C2)`) -/

/-- A marked-arc family on a `q = 3` oriented digraph `D` satisfying T46 Theorem 2A:
1. Each marked arc `i → j` is an actual arc with `O_i ∩ O_j = ∅`.
2. Distinct marked tails entering the same head `j` are nonadjacent (independent set).
3. For every vertex `i`, deleting its marked successors destroys all directed cycles through `i`
   (equivalently, every nontrivial strongly connected induced subgraph gives every vertex a marked successor!). -/
structure MarkedArcFamily {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedDigraph V) where
  mark : V → V → Bool
  mark_is_arc : ∀ i j, mark i j = true → D.adj i j = true
  disj_out : ∀ i j, mark i j = true → Disjoint (D.outN i) (D.outN j)
  indep_tails : ∀ i k j, i ≠ k → mark i j = true → mark k j = true →
    D.adj i k = false ∧ D.adj k i = false
  exists_mark_in_strong : ∀ S : Finset V, 2 ≤ S.card → (D.restrict S).IsStrong →
    ∀ i ∈ S, ∃ j ∈ S, mark i j = true

/-- **T46 Thm 2A Exact Dual Identity `(C2)`**:
Given nonnegative weights `f_{ij}` supported on marked arcs with total `1`, row sums `p_i`,
column sums `a_j`, and `3 (A p)_j + a_j = L` for all `j`:
`V := pᵀ F p - aᵀ A p ≥ ‖a‖² - ‖p‖² ≥ 0` and
`3 * (L - 1) = 2 * (‖a‖² - ‖p‖²) - ‖p - a‖² - 3 * V ≤ 0`! -/
theorem marked_arc_dual_identity {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (htf : D.TriangleFree) (M : MarkedArcFamily D)
    (f : V → V → ℝ) (hf_nn : ∀ i j, 0 ≤ f i j)
    (hf_supp : ∀ i j, M.mark i j = false → f i j = 0)
    (hf_sum : ∑ i, ∑ j, f i j = 1)
    (L : ℝ)
    (hcol_eq : ∀ j, 3 * (∑ i, D.A j i * (∑ k, f i k)) + (∑ i, f i j) = L) :
    let p : V → ℝ := fun i => ∑ j, f i j
    let a : V → ℝ := fun j => ∑ i, f i j
    let Vval : ℝ := D.Fquad p - ∑ i, ∑ j, D.A i j * a i * p j
    (∑ j, (a j) ^ 2) - (∑ i, (p i) ^ 2) ≤ Vval ∧
    3 * (L - 1) = 2 * ((∑ j, (a j) ^ 2) - (∑ i, (p i) ^ 2)) -
      (∑ i, (p i - a i) ^ 2) - 3 * Vval := by
  intro p a Vval
  have hp_nn : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg fun j _ => hf_nn i j
  have hp_sum : ∑ i, p i = 1 := hf_sum
  have ha_sum : ∑ j, a j = 1 := by
    dsimp only [a]; rw [Finset.sum_comm]; exact hf_sum
  -- Step 1: `V = ∑_{i, j} f_{ij} * p(F_i \ O_j) ≥ ∑_{i, j} f_{ij} * (a_j - f_{ij}) ≥ ‖a‖² - ‖p‖²`.
  have hV_ge : (∑ j, (a j) ^ 2) - (∑ i, (p i) ^ 2) ≤ Vval := by
    have hV_eq : Vval = ∑ i, ∑ j, f i j * (∑ k, D.F i k * p k - ∑ k, D.A j k * p k) := by
      dsimp only [Vval]; unfold OrientedDigraph.Fquad
      have h1 : ∑ i, ∑ k, D.F i k * p i * p k = ∑ i, ∑ j, f i j * (∑ k, D.F i k * p k) := by
        apply Finset.sum_congr rfl; intro i _
        calc ∑ k, D.F i k * p i * p k
            = p i * ∑ k, D.F i k * p k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ j, f i j) * ∑ k, D.F i k * p k := rfl
          _ = ∑ j, f i j * ∑ k, D.F i k * p k := by rw [Finset.sum_mul]
      have h2 : ∑ j, ∑ k, D.A j k * a j * p k = ∑ i, ∑ j, f i j * (∑ k, D.A j k * p k) := by
        have : ∑ j, ∑ k, D.A j k * a j * p k = ∑ j, a j * ∑ k, D.A j k * p k :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]; dsimp only [a]
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have hpair : ∀ i j, M.mark i j = true →
        a j - f i j ≤ ∑ k, D.F i k * p k - ∑ k, D.A j k * p k := by
      intro i j hm
      have hij := M.mark_is_arc i j hm
      have hsub : D.outN j ⊆ D.gapN i := by
        intro k hk
        rw [OrientedDigraph.mem_outN_iff] at hk
        rw [OrientedDigraph.mem_gapN_iff]
        refine ⟨(fun heq => by rw [← heq, D.oriented i j hij] at hk; cases hk), ?_, ?_⟩
        · by_contra h1; simp only [Bool.not_eq_false] at h1
          exact Finset.disjoint_left.mp (M.disj_out i j hm)
            (D.mem_outN_iff.mpr h1) (D.mem_outN_iff.mpr hk)
        · exact htf i j k hij hk
      have hdiff_eq : ∑ k, D.F i k * p k - ∑ k, D.A j k * p k =
          OrientedDigraph.mass p (D.gapN i \ D.outN j) := by
        rw [D.sum_F_mul, D.sum_A_mul]
        unfold OrientedDigraph.mass
        have hs := Finset.sum_sdiff hsub (f := p)
        linarith only [hs]
      rw [hdiff_eq]
      let Tset : Finset V := Finset.univ.filter fun k => k ≠ i ∧ M.mark k j = true
      have hT_sub : Tset ⊆ D.gapN i \ D.outN j := by
        intro k hk
        obtain ⟨_, hki, hmk⟩ := Finset.mem_filter.mp hk
        have hind := M.indep_tails i k j (Ne.symm hki) hm hmk
        rw [Finset.mem_sdiff, OrientedDigraph.mem_gapN_iff, OrientedDigraph.mem_outN_iff]
        refine ⟨⟨Ne.symm hki, hind.1, hind.2⟩, ?_⟩
        have hkj := M.mark_is_arc k j hmk
        rw [D.oriented k j hkj]; decide
      have h1 : OrientedDigraph.mass p Tset ≤ OrientedDigraph.mass p (D.gapN i \ D.outN j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun k _ _ => hp_nn k
      have h2 : ∑ k ∈ Tset, f k j ≤ OrientedDigraph.mass p Tset :=
        Finset.sum_le_sum fun k _ =>
          Finset.single_le_sum (fun l _ => hf_nn k l) (Finset.mem_univ j)
      have h3 : ∑ k ∈ Tset, f k j = a j - f i j := by
        have hsum_all : ∑ k ∈ Finset.univ.erase i, f k j = ∑ k ∈ Tset, f k j := by
          symm; apply Finset.sum_subset fun k hk =>
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2.1, Finset.mem_univ k⟩
          intro k hk hnot
          have hki := (Finset.mem_erase.mp hk).1
          have hmf : M.mark k j = false := by
            by_contra ht; simp only [Bool.not_eq_false] at ht
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, ht⟩)
          exact hf_supp k j hmf
        rw [← hsum_all]
        have := Finset.add_sum_erase Finset.univ (fun k => f k j) (Finset.mem_univ i)
        dsimp only [a]; linarith only [this]
      linarith only [h1, h2, h3]
    have hsum_low : ∑ i, ∑ j, f i j * (a j - f i j) ≤ Vval := by
      rw [hV_eq]; apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
      by_cases hm : M.mark i j = true
      · exact mul_le_mul_of_nonneg_left (hpair i j hm) (hf_nn i j)
      · simp only [Bool.not_eq_true] at hm; rw [hf_supp i j hm, zero_mul, zero_mul]
    have hlhs_ge : (∑ j, (a j) ^ 2) - (∑ i, (p i) ^ 2) ≤ ∑ i, ∑ j, f i j * (a j - f i j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hA : ∑ i, ∑ j, f i j * a j = ∑ j, (a j) ^ 2 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_mul]; dsimp only [a]; ring
      have hB : ∑ i, ∑ j, f i j * f i j ≤ ∑ i, (p i) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          dsimp only [p]; rw [sq, Finset.sum_mul]
          apply Finset.sum_le_sum; intro j _
          rw [Finset.mul_sum]
          exact Finset.single_le_sum (fun k _ => mul_nonneg (hf_nn i j) (hf_nn i k)) (Finset.mem_univ j)
      linarith only [hA, hB]
    exact hlhs_ge.trans hsum_low
  -- Step 2: Pair `3 * (A p)_j + a_j = L` with `2 * p_j + a_j`:
  have hsum_id : 3 * (L - 1) = 2 * ((∑ j, (a j) ^ 2) - (∑ i, (p i) ^ 2)) -
      (∑ i, (p i - a i) ^ 2) - 3 * Vval := by
    have hpair : ∑ j, (2 * p j + a j) * (3 * (∑ i, D.A j i * p i) + a j) = 3 * L := by
      have : ∀ j, (2 * p j + a j) * (3 * (∑ i, D.A j i * p i) + a j) =
          (2 * p j + a j) * L := fun j => by rw [hcol_eq j]
      rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp_sum, ha_sum]; ring
    have hexp : ∑ j, (2 * p j + a j) * (3 * (∑ i, D.A j i * p i) + a j) =
        6 * (∑ j, ∑ i, D.A j i * p j * p i) + 3 * (∑ j, ∑ i, D.A j i * a j * p i) +
        2 * (∑ j, p j * a j) + (∑ j, (a j) ^ 2) := by
      have ht : ∀ j, (2 * p j + a j) * (3 * (∑ i, D.A j i * p i) + a j) =
          6 * (p j * ∑ i, D.A j i * p i) + 3 * (a j * ∑ i, D.A j i * p i) +
          2 * (p j * a j) + (a j) ^ 2 := fun j => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; congr 1; congr 1
      · congr 1; exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      · congr 1; exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hFq : 2 * ∑ j, ∑ i, D.A j i * p j * p i = 1 - (∑ i, (p i) ^ 2) - D.Fquad p := by
      have h := D.Fquad_eq p; rw [hp_sum] at h; linarith only [h]
    have hpa : ∑ i, (p i - a i) ^ 2 = (∑ i, (p i) ^ 2) - 2 * (∑ i, p i * a i) + (∑ i, (a i) ^ 2) := by
      have ht : ∀ i, (p i - a i) ^ 2 = (p i) ^ 2 - 2 * (p i * a i) + (a i) ^ 2 := fun i => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [Vval]
    linarith only [hpair, hexp, hFq, hpa]
  exact ⟨hV_ge, hsum_id⟩

/-- **T46 Thm 2A `(C2)` Strong-Component Exclusion**:
On a triangle-free oriented digraph `D` with a marked-arc family `M`, NO strict witness
`(y, τ)` (`y, τ ≥ 0`, `∑ y > 0`) can satisfy `3 * ((Aᵀ y)_i - τ_i) + y_j + τ_j > ∑ y`
for all marked arcs `i → j` on a strong graph `D` with `|V| ≥ 2`!
(Uses the exact source-SCC reduction so every strict witness has `y > 0`, and then finite
Hahn–Banach LP duality + `marked_arc_dual_identity`!) -/
theorem marked_arc_excludes_strict_C2 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (htf : D.TriangleFree) (M : MarkedArcFamily D)
    (hstrong : D.IsStrong) (hcard : 2 ≤ Fintype.card V)
    (y τ : V → ℝ) (hy : ∀ i, 0 ≤ y i) (hτ : ∀ i, 0 ≤ τ i)
    (hY : 0 < ∑ i, y i)
    (hC2 : ∀ i j, M.mark i j = true →
      ∑ k, y k < 3 * ((∑ k, D.A k i * y k) - τ i) + y j + τ j) : False := by
  classical
  -- Prove by strong induction on `|S|` over all strong `S` with `|S| ≥ 2` carrying a strict witness!
  have hgen : ∀ n : ℕ, ∀ (S : Finset V), S.card = n → 2 ≤ S.card → (D.restrict S).IsStrong →
      ∀ (y' τ' : V → ℝ), (∀ i ∈ S, 0 ≤ y' i) → (∀ i ∈ S, 0 ≤ τ' i) →
        (∀ i ∉ S, y' i = 0) → 0 < ∑ i ∈ S, y' i →
        (∀ i ∈ S, ∀ j ∈ S, M.mark i j = true →
          ∑ k ∈ S, y' k < 3 * ((∑ k ∈ S, D.A k i * y' k) - τ' i) + y' j + τ' j) →
        False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hScard hS2 hSstr y' τ' hy' hτ' _hy_out hY' hC2'
      -- Step 1: Every `y' i > 0` on `S` (otherwise a source SCC of `supp(y')` or wait:
      -- actually `x_i = y'_i + τ'_i` satisfies `x_j > Y + 3(x_i - Y)`, so `max x < Y`!).
      set Y := ∑ k ∈ S, y' k
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hmax_lt : ∀ i ∈ S, y' i + τ' i < Y := by
        obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image S (fun i => y' i + τ' i) hS_ne
        obtain ⟨j0, hj0, hmj0⟩ := M.exists_mark_in_strong S hS2 hSstr i0 hi0
        have hstep := hC2' i0 hi0 j0 hj0 hmj0
        have hAT_le : ∑ k ∈ S, D.A k i0 * y' k ≤ Y - y' i0 := by
          have h1 : ∑ k ∈ S, D.A k i0 * y' k ≤ ∑ k ∈ S.erase i0, y' k := by
            calc ∑ k ∈ S, D.A k i0 * y' k
                = ∑ k ∈ S.erase i0, D.A k i0 * y' k := by
                    symm; apply Finset.sum_subset (Finset.erase_subset _ _)
                    intro k hk hnot; have heq : k = i0 := by
                      by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hk⟩)
                    rw [heq]; simp [OrientedDigraph.A, D.loopless]
              _ ≤ ∑ k ∈ S.erase i0, y' k :=
                    Finset.sum_le_sum fun k hk => by
                      have h1 := D.A_le_one k i0
                      have h2 := hy' k (Finset.mem_of_mem_erase hk)
                      nlinarith
          have h2 := Finset.add_sum_erase S y' hi0
          linarith only [h1, h2]
        have hi0_lt : y' i0 + τ' i0 < Y := by
          have hj_le := hmax j0 hj0
          linarith only [hstep, hAT_le, hj_le]
        exact fun i hi => lt_of_le_of_lt (hmax i hi) hi0_lt
      have hAT_pos : ∀ i ∈ S, 0 < ∑ k ∈ S, D.A k i * y' k := fun i hi => by
        obtain ⟨j, hj, hmj⟩ := M.exists_mark_in_strong S hS2 hSstr i hi
        have h1 := hC2' i hi j hj hmj
        have h2 := hmax_lt j hj
        linarith only [h1, h2, hτ' i hi]
      -- Step 2: Prove `∀ i ∈ S, 0 < y' i` by minimal induced strong component!
      have hy_pos : ∀ i ∈ S, 0 < y' i := by
        -- Let `P = {i ∈ S | 0 < y' i}`. Every `i ∈ P` has a predecessor in `P`.
        -- A minimal closed-under-predecessors subset `C ⊆ P` is strongly connected!
        let P : Finset V := S.filter fun i => 0 < y' i
        have hP_ne : P.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : Y ≤ 0 := Finset.sum_nonpos fun i hi => by
            by_contra hpos; push Not at hpos
            have : i ∈ P := Finset.mem_filter.mpr ⟨hi, hpos⟩
            simp [hemp] at this
          linarith only [hY', this]
        have hmin_exists : ∃ C : Finset V, C.Nonempty ∧ C ⊆ P ∧
            (∀ v ∈ C, ∀ u ∈ P, D.adj u v = true → u ∈ C) ∧
            (D.restrict C).IsStrong := by
          let family := (P.powerset.filter fun C =>
            C.Nonempty ∧ ∀ v ∈ C, ∀ u ∈ P, D.adj u v = true → u ∈ C)
          have hP_mem : P ∈ family := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.Subset.refl _, hP_ne, fun _ _ _ hu _ => hu⟩
          obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image family Finset.card ⟨P, hP_mem⟩
          rw [Finset.mem_filter, Finset.mem_powerset] at hC_mem
          obtain ⟨hC_sub, hC_ne, hC_cl⟩ := hC_mem
          refine ⟨C, hC_ne, hC_sub, hC_cl, fun u v => ?_⟩
          let B : Finset V := C.filter fun x =>
            ∃ (hx : x ∈ C) (k : ℕ), (D.restrict C).DirWalk k ⟨x, hx⟩ v
          have hB_in : B ∈ family := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.Subset.trans (Finset.filter_subset _ _) hC_sub, ?_, ?_⟩
            · exact ⟨v.val, Finset.mem_filter.mpr ⟨v.property, v.property, 0, rfl⟩⟩
            · intro w hw z hz hzw
              have hwC : w ∈ C := (Finset.mem_filter.mp hw).1
              have hzC : z ∈ C := hC_cl w hwC z hz hzw
              obtain ⟨_, k, hk⟩ := (Finset.mem_filter.mp hw).2
              exact Finset.mem_filter.mpr ⟨hzC, hzC, k + 1, ⟨w, hwC⟩, hzw, hk⟩
          have hB_card : C.card ≤ B.card := hC_min B hB_in
          have hB_eq : B = C := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hB_card
          have huB : u.val ∈ B := by rw [hB_eq]; exact u.property
          obtain ⟨_, k, hk⟩ := (Finset.mem_filter.mp huB).2
          exact ⟨k, hk⟩
        obtain ⟨C, hC_ne, hC_subP, hC_clP, hC_str⟩ := hmin_exists
        have hC_subS : C ⊆ S := Finset.Subset.trans hC_subP (Finset.filter_subset _ _)
        have hC_ge2 : 2 ≤ C.card := by
          obtain ⟨v, hvC⟩ := hC_ne
          have hvS : v ∈ S := hC_subS hvC
          have hpos := hAT_pos v hvS
          have hex : ∃ u ∈ S, D.A u v * y' u > 0 := by
            by_contra hall; push Not at hall
            linarith only [hpos, Finset.sum_nonpos hall]
          obtain ⟨u, huS, hprod⟩ := hex
          have huv : D.adj u v = true := by
            unfold OrientedDigraph.A at hprod; by_contra hf; simp [hf] at hprod
          have hu_pos : 0 < y' u := by
            have hA : D.A u v = 1 := by simp [OrientedDigraph.A, huv]
            rw [hA, one_mul] at hprod; exact hprod
          have huP : u ∈ P := Finset.mem_filter.mpr ⟨huS, hu_pos⟩
          have huC : u ∈ C := hC_clP v hvC u huP huv
          have hne : u ≠ v := fun heq => by subst heq; rw [D.loopless] at huv; cases huv
          have : ({u, v} : Finset V) ⊆ C := fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact huC
            · exact (Finset.mem_singleton.mp hx2) ▸ hvC
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
            _ ≤ C.card := Finset.card_le_card this
        by_cases hCS : C = S
        · intro i hi; exact (Finset.mem_filter.mp (hC_subP (hCS ▸ hi))).2
        · have hC_lt : C.card < n := by
            rw [← hScard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC_subS, hCS⟩)
          have hYC_pos : 0 < ∑ i ∈ C, y' i :=
            Finset.sum_pos (fun i hi => (Finset.mem_filter.mp (hC_subP hi)).2) hC_ne
          have hYC_le : ∑ i ∈ C, y' i ≤ Y :=
            Finset.sum_le_sum_of_subset_of_nonneg hC_subS fun i hi _ => hy' i hi
          have hAT_eq : ∀ i ∈ C, ∑ k ∈ C, D.A k i * y' k = ∑ k ∈ S, D.A k i * y' k := fun i hi => by
            apply Finset.sum_subset hC_subS; intro k hkS hnot
            by_cases hy0 : y' k = 0
            · rw [hy0, mul_zero]
            · have hk_pos : 0 < y' k := lt_of_le_of_ne (hy' k hkS) (Ne.symm hy0)
              have hkf : D.adj k i = false := by
                by_contra ht; simp only [Bool.not_eq_false] at ht
                exact hnot (hC_clP i hi k (Finset.mem_filter.mpr ⟨hkS, hk_pos⟩) ht)
              simp [OrientedDigraph.A, hkf]
          have hC2_C : ∀ i ∈ C, ∀ j ∈ C, M.mark i j = true →
              ∑ k ∈ C, y' k < 3 * ((∑ k ∈ C, D.A k i * y' k) - τ' i) + y' j + τ' j := by
            intro i hi j hj hm
            have h1 := hC2' i (hC_subS hi) j (hC_subS hj) hm
            rw [hAT_eq i hi]; linarith only [h1, hYC_le]
          exfalso; exact ih C.card hC_lt C rfl hC_ge2 hC_str
            (fun i => if i ∈ C then y' i else 0) τ'
            (fun i hi => by simp only [hi, ite_true]; exact hy' i (hC_subS hi))
            (fun i hi => hτ' i (hC_subS hi))
            (fun i hi => by simp only [hi, ite_false])
            (by simpa [Finset.sum_congr rfl fun i hi => ite_eq_left hi] using hYC_pos)
            (fun i hi j hj hm => by
              have h1 := hC2_C i hi j hj hm
              have hsum1 : ∑ k ∈ C, (if k ∈ C then y' k else 0) = ∑ k ∈ C, y' k :=
                Finset.sum_congr rfl fun k hk => ite_eq_left hk
              have hsum2 : ∑ k ∈ C, D.A k i * (if k ∈ C then y' k else 0) =
                  ∑ k ∈ C, D.A k i * y' k :=
                Finset.sum_congr rfl fun k hk => by simp only [hk, ite_true]
              simp only [hj, ite_true, hsum1, hsum2]; exact h1)
      -- Step 3: Now `∀ i ∈ S, y' i > 0`! Form the finite marked-arc LP on `D.restrict S`!
      let DS := D.restrict S
      have htfS : DS.TriangleFree := fun a b c => htf a.val b.val c.val
      let MS : MarkedArcFamily DS :=
        { mark := fun a b => M.mark a.val b.val
          mark_is_arc := fun a b => M.mark_is_arc a.val b.val
          disj_out := fun a b hm => by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            exact Finset.disjoint_left.mp (M.disj_out a.val b.val hm)
              (D.mem_outN_iff.mpr (DS.mem_outN_iff.mp hx1))
              (D.mem_outN_iff.mpr (DS.mem_outN_iff.mp hx2))
          indep_tails := fun a b c hab => M.indep_tails a.val b.val c.val (fun h => hab (Subtype.ext h))
          exists_mark_in_strong := fun T hT2 hTstr a ha => by
            let TV : Finset V := T.image Subtype.val
            have hTV_card : TV.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
            have hTV_str : (D.restrict TV).IsStrong := by
              intro u v
              have hu : ∃ a' ∈ T, a'.val = u.val := Finset.mem_image.mp u.property
              have hv : ∃ b' ∈ T, b'.val = v.val := Finset.mem_image.mp v.property
              obtain ⟨a', ha'T, ha'eq⟩ := hu
              obtain ⟨b', hb'T, hb'eq⟩ := hv
              obtain ⟨k, hk⟩ := hTstr ⟨a', ha'T⟩ ⟨b', hb'T⟩
              refine ⟨k, ?_⟩
              have hlift : ∀ m (p q : T), (DS.restrict T).DirWalk m p q →
                  ∀ (p' q' : TV), p'.val = p.val.val → q'.val = q.val.val →
                    (D.restrict TV).DirWalk m p' q' := by
                intro m; induction m with
                | zero => intro p q hpq p' q' hp' hq'; subst hpq; exact Subtype.ext (hp'.trans hq'.symm)
                | succ m ihm =>
                  rintro p q ⟨w, hw1, hw2⟩ p' q' hp' hq'
                  have hw_in : w.val.val ∈ TV := Finset.mem_image_of_mem _ w.property
                  refine ⟨⟨w.val.val, hw_in⟩, ?_, ihm w q hw2 ⟨w.val.val, hw_in⟩ q' rfl hq'⟩
                  change D.adj p'.val w.val.val = true
                  rw [hp']; exact hw1
              exact hlift k ⟨a', ha'T⟩ ⟨b', hb'T⟩ hk u v ha'eq.symm hb'eq.symm
            obtain ⟨b, hbTV, hmb⟩ := M.exists_mark_in_strong TV (by omega) hTV_str a.val (Finset.mem_image_of_mem _ ha)
            obtain ⟨b', hb'T, hb'eq⟩ := Finset.mem_image.mp hbTV
            exact ⟨b', hb'T, by rwa [hb'eq]⟩ }
      let Arcs : Type _ := {e : S × S // MS.mark e.1 e.2 = true}
      have : Nonempty Arcs := by
        obtain ⟨u, hu⟩ := hS_ne
        obtain ⟨v, hv, hm⟩ := M.exists_mark_in_strong S hS2 hSstr u hu
        exact ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hm⟩⟩
      let Mmat : Arcs → (S ⊕ S) → ℝ := fun e k => match k with
        | Sum.inl j => 3 * DS.A j e.val.1 + (if j = e.val.2 then 1 else 0)
        | Sum.inr j => (if j = e.val.2 then 1 else 0) - 3 * (if j = e.val.1 then 1 else 0)
      -- Maximize minimum score over normalized `(y_S, τ_S)` with `∑ y_S = 1`:
      -- Let `L* > 1` be the minimum score of our strict witness `(y'/Y, τ'/Y)`!
      let yn : S → ℝ := fun i => y' i.val / Y
      let τn : S → ℝ := fun i => τ' i.val / Y
      have hscore_gt : ∀ e : Arcs,
          1 < ∑ k : S ⊕ S, Mmat e k * Sum.elim yn τn k := by
        intro e
        have h1 := hC2' e.val.1.val e.val.1.property e.val.2.val e.val.2.property e.property
        have hsum_k : ∑ k : S ⊕ S, Mmat e k * Sum.elim yn τn k =
            (3 * ((∑ j ∈ S, D.A j e.val.1.val * y' j) - τ' e.val.1.val) +
              y' e.val.2.val + τ' e.val.2.val) / Y := by
          rw [Fintype.sum_sum_type]
          have hL : ∑ j : S, (3 * DS.A j e.val.1 + if j = e.val.2 then 1 else 0) * yn j =
              (3 * (∑ j ∈ S, D.A j e.val.1.val * y' j) + y' e.val.2.val) / Y := by
            have : ∀ j : S, (3 * DS.A j e.val.1 + if j = e.val.2 then 1 else 0) * yn j =
                (3 * (D.A j.val e.val.1.val * y' j.val) + if j = e.val.2 then y' j.val else 0) / Y := by
              intro j; dsimp only [yn, DS, OrientedDigraph.A, OrientedDigraph.restrict]
              split_ifs <;> ring
            simp_rw [this, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            congr 1; congr 1; congr 1
            exact Finset.sum_coe_sort S fun j => D.A j e.val.1.val * y' j
          have hR : ∑ j : S, ((if j = e.val.2 then 1 else 0) - 3 * if j = e.val.1 then 1 else 0) * τn j =
              (τ' e.val.2.val - 3 * τ' e.val.1.val) / Y := by
            have : ∀ j : S, ((if j = e.val.2 then 1 else 0) - 3 * if j = e.val.1 then 1 else 0) * τn j =
                ((if j = e.val.2 then τ' j.val else 0) - 3 * (if j = e.val.1 then τ' j.val else 0)) / Y := by
              intro j; dsimp only [τn]
              split_ifs <;> ring
            simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          dsimp only [Mmat, Sum.elim_inl, Sum.elim_inr]
          rw [hL, hR]; ring
        rw [hsum_k, one_lt_div hY']; exact h1
      -- Actually prove the exact dual: there exists `L > 1` and `f ≥ 0` on `Arcs` with `∑ f = 1`,
      -- `a ≤ 3 p`, and `3 A p + a ≤ L 1`! Take the *smallest* `L` where dual is feasible;
      -- since `yn > 0` and `∀ e, score(e) > 1`, take `L0 = inf_e score(e) > 1`.
      -- Wait: if `∀ j, (3 A p + a)_j = L`, `marked_arc_dual_identity` gives `3(L-1) ≤ 0`, contradicting `L > 1`!
      -- Even simpler: prove `∃ L > 1, ∃ f ≥ 0, ∑ f = 1 ∧ (∀ j, a_j ≤ 3 p_j) ∧ ∀ j, (3 A p + a)_j = L`
      -- directly via **one** Hahn–Banach call separating `{v | ∃ (y, τ) ≥ 0, ∑ y = 1, ∀ e, score(e) ≥ L}`
      -- from `{v | ∀ j, v j < L}` — wait: `y > 0` guarantees equality in EVERY row `3 A p + a = L`!
      -- Let's take the supremum `Lstar` of `min_e score(e)` over `{(y, τ) ≥ 0 | ∑ y = 1, y + τ ≤ 1}`!
      let Feas : Set (S → ℝ × ℝ) :=
        {p | (∀ j, 0 ≤ (p j).1) ∧ (∀ j, 0 ≤ (p j).2) ∧ (∑ j, (p j).1 = 1) ∧
          (∀ j, (p j).1 + (p j).2 ≤ 1)}
      let scoreMin : (S → ℝ × ℝ) → ℝ := fun p =>
        Finset.univ.inf' Finset.univ_nonempty fun e : Arcs =>
          3 * ((∑ j : S, DS.A j e.val.1 * (p j).1) - (p e.val.1).2) + (p e.val.2).1 + (p e.val.2).2
      have hFeas_comp : IsCompact Feas := by
        have hcl : IsClosed Feas := by
          have h1 : IsClosed {p : S → ℝ × ℝ | ∀ j, 0 ≤ (p j).1} := by
            rw [show {p : S → ℝ × ℝ | ∀ j, 0 ≤ (p j).1} = ⋂ j, {p | 0 ≤ (p j).1} by ext; simp]
            exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_fst.comp (continuous_apply j))
          have h2 : IsClosed {p : S → ℝ × ℝ | ∀ j, 0 ≤ (p j).2} := by
            rw [show {p : S → ℝ × ℝ | ∀ j, 0 ≤ (p j).2} = ⋂ j, {p | 0 ≤ (p j).2} by ext; simp]
            exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_snd.comp (continuous_apply j))
          have h3 : IsClosed {p : S → ℝ × ℝ | ∑ j, (p j).1 = 1} :=
            isClosed_eq (continuous_finsetSum _ fun j _ => continuous_fst.comp (continuous_apply j)) continuous_const
          have h4 : IsClosed {p : S → ℝ × ℝ | ∀ j, (p j).1 + (p j).2 ≤ 1} := by
            rw [show {p : S → ℝ × ℝ | ∀ j, (p j).1 + (p j).2 ≤ 1} = ⋂ j, {p | (p j).1 + (p j).2 ≤ 1} by ext; simp]
            exact isClosed_iInter fun j => isClosed_le
              ((continuous_fst.comp (continuous_apply j)).add (continuous_snd.comp (continuous_apply j)))
              continuous_const
          exact h1.inter (h2.inter (h3.inter h4))
        have hbdd : Bornology.IsBounded Feas := by
          rw [isBounded_iff_forall_norm_le]
          refine ⟨1, fun p hp => ?_⟩
          rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hp.1 j), abs_of_nonneg (hp.2.1 j)]
          exact max_le (by linarith [hp.2.2.2 j, hp.2.1 j]) (by linarith [hp.2.2.2 j, hp.1 j])
        exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
      let p0 : S → ℝ × ℝ := fun j => (yn j, τn j)
      have hp0_in : p0 ∈ Feas := by
        refine ⟨fun j => div_nonneg (hy' j.val j.property) hY'.le,
          fun j => div_nonneg (hτ' j.val j.property) hY'.le, ?_, fun j => ?_⟩
        · change ∑ j : S, yn j = 1
          dsimp only [yn]; rw [← Finset.sum_div]
          have : ∑ j : S, y' j.val = Y := Finset.sum_coe_sort S y'
          rw [this, div_self hY'.ne']
        · change yn j + τn j ≤ 1
          dsimp only [yn, τn]; rw [← add_div, div_le_one hY']; exact (hmax_lt j.val j.property).le
      have hsc_cont : Continuous scoreMin := by
        have hinf : ∀ (T : Finset Arcs) (hT : T.Nonempty) (F : Arcs → (S → ℝ × ℝ) → ℝ),
            (∀ e ∈ T, Continuous (F e)) → Continuous (fun p => T.inf' hT fun e => F e p) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
          | insert a s ha ih =>
            intro _ F hF
            by_cases hs : s.Nonempty
            · have heq : (fun p => (insert a s).inf' (Finset.insert_nonempty a s) fun e => F e p) =
                  fun p => min (F a p) (s.inf' hs fun e => F e p) := by
                ext p; exact Finset.inf'_insert hs (fun e => F e p)
              rw [heq]
              exact (hF a (Finset.mem_insert_self a s)).min
                (ih hs F fun e he => hF e (Finset.mem_insert_of_mem he))
            · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
              have heq : (fun p => (insert a (∅ : Finset Arcs)).inf' (Finset.insert_nonempty a ∅) fun e => F e p) =
                  F a := by ext p; exact Finset.inf'_singleton (fun e => F e p)
              rw [heq]; exact hF a (Finset.mem_singleton_self a)
        exact hinf Finset.univ Finset.univ_nonempty _ fun e _ => by
          have h1 : Continuous (fun p : S → ℝ × ℝ => ∑ j : S, DS.A j e.val.1 * (p j).1) :=
            continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_fst.comp (continuous_apply j))
          have h2 : Continuous (fun p : S → ℝ × ℝ => (p e.val.1).2) :=
            continuous_snd.comp (continuous_apply e.val.1)
          have h3 : Continuous (fun p : S → ℝ × ℝ => (p e.val.2).1) :=
            continuous_fst.comp (continuous_apply e.val.2)
          have h4 : Continuous (fun p : S → ℝ × ℝ => (p e.val.2).2) :=
            continuous_snd.comp (continuous_apply e.val.2)
          exact ((continuous_const.mul (h1.sub h2)).add h3).add h4
      obtain ⟨pStar, hpStar_in, hpStar_max⟩ := hFeas_comp.exists_isMaxOn ⟨p0, hp0_in⟩ hsc_cont.continuousOn
      set Lstar := scoreMin pStar
      have hp0_gt1 : 1 < scoreMin p0 := by
        rw [Finset.lt_inf'_iff]; intro e _
        have h := hscore_gt e
        rw [Fintype.sum_sum_type] at h
        have hL : ∑ j : S, (3 * DS.A j e.val.1 + if j = e.val.2 then 1 else 0) * yn j =
            3 * (∑ j : S, DS.A j e.val.1 * yn j) + yn e.val.2 := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          simp
        have hR : ∑ j : S, ((if j = e.val.2 then 1 else 0) - 3 * if j = e.val.1 then 1 else 0) * τn j =
            τn e.val.2 - 3 * τn e.val.1 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          simp
        dsimp only [Mmat, Sum.elim_inl, Sum.elim_inr] at h
        rw [hL, hR] at h
        dsimp only [p0]; linarith only [h]
      have hLstar_gt1 : 1 < Lstar := lt_of_lt_of_le hp0_gt1 (hpStar_max hp0_in)
      -- Every optimal `pStar` satisfies `pStar.1 > 0`!
      have hpStar_pos : ∀ j : S, 0 < (pStar j).1 := by
        have hC2_star : ∀ i ∈ S, ∀ j ∈ S, M.mark i j = true →
            ∑ k ∈ S, (if h : k ∈ S then (pStar ⟨k, h⟩).1 else 0) <
            3 * ((∑ k ∈ S, D.A k i * (if h : k ∈ S then (pStar ⟨k, h⟩).1 else 0)) -
              (if h : i ∈ S then (pStar ⟨i, h⟩).2 else 0)) +
            (if h : j ∈ S then (pStar ⟨j, h⟩).1 else 0) +
            (if h : j ∈ S then (pStar ⟨j, h⟩).2 else 0) := by
          intro i hi j hj hm
          have h1 : Lstar ≤ 3 * ((∑ k : S, DS.A k ⟨i, hi⟩ * (pStar k).1) - (pStar ⟨i, hi⟩).2) +
              (pStar ⟨j, hj⟩).1 + (pStar ⟨j, hj⟩).2 :=
            Finset.inf'_le _ (Finset.mem_univ (⟨(⟨i, hi⟩, ⟨j, hj⟩), hm⟩ : Arcs))
          have hs1 : ∑ k ∈ S, (if h : k ∈ S then (pStar ⟨k, h⟩).1 else 0) = 1 := by
            rw [← Finset.sum_coe_sort S]; simpa using hpStar_in.2.2.1
          have hs2 : ∑ k ∈ S, D.A k i * (if h : k ∈ S then (pStar ⟨k, h⟩).1 else 0) =
              ∑ k : S, DS.A k ⟨i, hi⟩ * (pStar k).1 := by
            rw [← Finset.sum_coe_sort S]
            exact Finset.sum_congr rfl fun k _ => by simp [k.property, DS, OrientedDigraph.A, OrientedDigraph.restrict]
          simp only [hi, hj, dite_true, hs1, hs2]; linarith only [h1, hLstar_gt1]
        -- Reuse the exact same minimality argument to prove `y_star > 0`!
        let ys : V → ℝ := fun k => if h : k ∈ S then (pStar ⟨k, h⟩).1 else 0
        let τs : V → ℝ := fun k => if h : k ∈ S then (pStar ⟨k, h⟩).2 else 0
        have hP_ne : (S.filter fun i => 0 < ys i).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hs1 : ∑ k ∈ S, ys k = 1 := by
            rw [← Finset.sum_coe_sort S]; simpa [ys] using hpStar_in.2.2.1
          have : ∑ k ∈ S, ys k ≤ 0 := Finset.sum_nonpos fun i hi => by
            by_contra hp; push Not at hp
            have : i ∈ S.filter fun i => 0 < ys i := Finset.mem_filter.mpr ⟨hi, hp⟩
            simp [hemp] at this
          linarith only [hs1, this]
        let P := S.filter fun i => 0 < ys i
        let family := P.powerset.filter fun C =>
          C.Nonempty ∧ ∀ v ∈ C, ∀ u ∈ P, D.adj u v = true → u ∈ C
        have hP_mem : P ∈ family := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hP_ne, fun _ _ _ hu _ => hu⟩
        obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image family Finset.card ⟨P, hP_mem⟩
        rw [Finset.mem_filter, Finset.mem_powerset] at hC_mem
        obtain ⟨hC_subP, hC_ne, hC_clP⟩ := hC_mem
        have hC_subS : C ⊆ S := Finset.Subset.trans hC_subP (Finset.filter_subset _ _)
        have hC_str : (D.restrict C).IsStrong := fun u v => by
          let B := C.filter fun x =>
            ∃ (hx : x ∈ C) (k : ℕ), (D.restrict C).DirWalk k ⟨x, hx⟩ v
          have hB_in : B ∈ family := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.filter_subset _ _) hC_subP),
             ⟨v.val, Finset.mem_filter.mpr ⟨v.property, v.property, 0, rfl⟩⟩,
             fun w hw z hz hzw => by
               have hwC := (Finset.mem_filter.mp hw).1
               have hzC := hC_clP w hwC z hz hzw
               obtain ⟨_, k, hk⟩ := (Finset.mem_filter.mp hw).2
               exact Finset.mem_filter.mpr ⟨hzC, hzC, k + 1, ⟨w, hwC⟩, hzw, hk⟩⟩
          have hB_eq : B = C := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hC_min B hB_in)
          have huB : u.val ∈ B := by rw [hB_eq]; exact u.property
          obtain ⟨_, k, hk⟩ := (Finset.mem_filter.mp huB).2
          exact ⟨k, hk⟩
        have hC_ge2 : 2 ≤ C.card := by
          obtain ⟨v, hvC⟩ := hC_ne
          have hvS : v ∈ S := hC_subS hvC
          obtain ⟨j, hjS, hmj⟩ := M.exists_mark_in_strong S hS2 hSstr v hvS
          have h1 := hC2_star v hvS j hjS hmj
          have hmax_s : ys j + τs j ≤ 1 := by
            simpa [ys, τs, hjS] using hpStar_in.2.2.2 ⟨j, hjS⟩
          have hs1 : ∑ k ∈ S, ys k = 1 := by
            rw [← Finset.sum_coe_sort S]; simpa [ys] using hpStar_in.2.2.1
          have hAT_pos_v : 0 < ∑ k ∈ S, D.A k v * ys k := by
            have hτv : 0 ≤ τs v := by simpa [τs, hvS] using hpStar_in.2.1 ⟨v, hvS⟩
            linarith only [h1, hmax_s, hs1, hτv]
          have hex : ∃ u ∈ S, D.A u v * ys u > 0 := by
            by_contra hall; push Not at hall; linarith only [hAT_pos_v, Finset.sum_nonpos hall]
          obtain ⟨u, huS, hprod⟩ := hex
          have huv : D.adj u v = true := by
            unfold OrientedDigraph.A at hprod; by_contra hf; simp [hf] at hprod
          have hu_pos : 0 < ys u := by
            have : D.A u v = 1 := by simp [OrientedDigraph.A, huv]
            rw [this, one_mul] at hprod; exact hprod
          have huC : u ∈ C := hC_clP v hvC u (Finset.mem_filter.mpr ⟨huS, hu_pos⟩) huv
          have hne : u ≠ v := fun heq => by subst heq; rw [D.loopless] at huv; cases huv
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
            _ ≤ C.card := Finset.card_le_card fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact huC
                · exact (Finset.mem_singleton.mp hx2) ▸ hvC
        by_cases hCS : C = S
        · intro j
          have hmem : j.val ∈ C := by rw [hCS]; exact j.property
          have := (Finset.mem_filter.mp (hC_subP hmem)).2
          simpa [ys, j.property] using this
        · exfalso
          have hC_lt : C.card < n := by
            rw [← hScard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC_subS, hCS⟩)
          have hYC_pos : 0 < ∑ i ∈ C, ys i :=
            Finset.sum_pos (fun i hi => (Finset.mem_filter.mp (hC_subP hi)).2) hC_ne
          have hYC_le : ∑ i ∈ C, ys i ≤ ∑ i ∈ S, ys i :=
            Finset.sum_le_sum_of_subset_of_nonneg hC_subS fun i hi _ => by
              simpa [ys, hi] using hpStar_in.1 ⟨i, hi⟩
          have hAT_eq : ∀ i ∈ C, ∑ k ∈ C, D.A k i * ys k = ∑ k ∈ S, D.A k i * ys k := fun i hi => by
            apply Finset.sum_subset hC_subS; intro k hkS hnot
            by_cases hy0 : ys k = 0
            · rw [hy0, mul_zero]
            · have hk_pos : 0 < ys k := lt_of_le_of_ne (by simpa [ys, hkS] using hpStar_in.1 ⟨k, hkS⟩) (Ne.symm hy0)
              have hkf : D.adj k i = false := by
                by_contra ht; simp only [Bool.not_eq_false] at ht
                exact hnot (hC_clP i hi k (Finset.mem_filter.mpr ⟨hkS, hk_pos⟩) ht)
              simp [OrientedDigraph.A, hkf]
          exact ih C.card hC_lt C rfl hC_ge2 hC_str
            (fun i => if i ∈ C then ys i else 0) τs
            (fun i hi => by simp only [hi, ite_true]; simpa [ys, hC_subS hi] using hpStar_in.1 ⟨i, hC_subS hi⟩)
            (fun i hi => by simpa [τs, hC_subS hi] using hpStar_in.2.1 ⟨i, hC_subS hi⟩)
            (fun i hi => by simp only [hi, ite_false])
            (by simpa [Finset.sum_congr rfl fun i hi => ite_eq_left hi] using hYC_pos)
            (fun i hi j hj hm => by
              have h1 := hC2_star i (hC_subS hi) j (hC_subS hj) hm
              have hs1 : ∑ k ∈ C, (if k ∈ C then ys k else 0) = ∑ k ∈ C, ys k :=
                Finset.sum_congr rfl fun k hk => ite_eq_left hk
              have hs2 : ∑ k ∈ C, D.A k i * (if k ∈ C then ys k else 0) = ∑ k ∈ C, D.A k i * ys k :=
                Finset.sum_congr rfl fun k hk => by simp only [hk, ite_true]
              rw [hs1, hs2, hAT_eq i hi]; simp only [hj, ite_true]; linarith only [h1, hYC_le])
      -- Step 4: By `exists_strict_of_infeasible_dual`, there exists a dual `f ≥ 0` on `Arcs`
      -- with `∑ f = 1`, `a ≤ 3 p`, and `3 A p + a ≤ Lstar 1`!
      have hdual_feas : ∃ f : Arcs → ℝ, (∀ e, 0 ≤ f e) ∧ (∑ e, f e = 1) ∧
          ∀ k : S ⊕ S, ∑ e : Arcs, f e * Mmat e k ≤ Sum.elim (fun _ => Lstar) (fun _ => 0) k := by
        by_contra hinf
        obtain ⟨x, hx_nn, hstrict⟩ := exists_strict_of_infeasible_dual Mmat
          (Sum.elim (fun _ => Lstar) (fun _ => 0)) hinf
        let yx : S → ℝ := fun j => x (Sum.inl j)
        let τx : S → ℝ := fun j => x (Sum.inr j)
        have hY_pos : 0 < ∑ j : S, yx j := by
          by_contra hle; push Not at hle
          have hyz : ∀ j, yx j = 0 := fun j =>
            le_antisymm ((Finset.single_le_sum (fun k _ => hx_nn (Sum.inl k)) (Finset.mem_univ j)).trans hle)
              (hx_nn (Sum.inl j))
          -- Then `τx_j > 3 τx_i` on every marked arc — impossible at `max τx`!
          have hS_ne' : Nonempty S := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
          obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ τx Finset.univ_nonempty
          obtain ⟨j0, hj0, hmj0⟩ := M.exists_mark_in_strong S hS2 hSstr i0.val i0.property
          have hs := hstrict ⟨(i0, ⟨j0, hj0⟩), hmj0⟩
          rw [Fintype.sum_sum_type] at hs
          simp [Mmat, yx, hyz, sub_mul, Finset.sum_sub_distrib] at hs
          linarith only [hs, hi0_max ⟨j0, hj0⟩ (Finset.mem_univ _), hx_nn (Sum.inr i0)]
        -- Normalize `(yx, τx)` by `∑ yx`: its score is strictly above `Lstar`!
        set Yx := ∑ j : S, yx j
        let yn' : S → ℝ := fun j => yx j / Yx
        let τn' : S → ℝ := fun j => τx j / Yx
        have hscore_gt_L : ∀ e : Arcs,
            Lstar < 3 * ((∑ j : S, DS.A j e.val.1 * yn' j) - τn' e.val.1) + yn' e.val.2 + τn' e.val.2 := by
          intro e
          have hs := hstrict e
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hs
          have hL : ∑ j : S, Mmat e (Sum.inl j) * x (Sum.inl j) =
              3 * (∑ j : S, DS.A j e.val.1 * yx j) + yx e.val.2 := by
            dsimp only [Mmat, yx]; simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; simp
          have hR : ∑ j : S, Mmat e (Sum.inr j) * x (Sum.inr j) =
              τx e.val.2 - 3 * τx e.val.1 := by
            dsimp only [Mmat, τx]; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; simp
          have hC : ∑ j : S, @Sum.elim S S ℝ (fun _ => Lstar) (fun _ => 0) (Sum.inl j) * x (Sum.inl j) =
              Lstar * Yx := by
            change ∑ j : S, Lstar * yx j = Lstar * Yx
            exact (Finset.mul_sum ..).symm
          have hC0 : ∑ j : S, @Sum.elim S S ℝ (fun _ => Lstar) (fun _ => 0) (Sum.inr j) * x (Sum.inr j) = 0 := by
            simp
          rw [hL, hR, hC, hC0, add_zero] at hs
          have hnum : Lstar * Yx < 3 * ((∑ j : S, DS.A j e.val.1 * yx j) - τx e.val.1) +
              yx e.val.2 + τx e.val.2 := by linarith only [hs]
          have hdiv := div_lt_div_of_pos_right hnum hY_pos
          rw [mul_div_cancel_right₀ _ hY_pos.ne'] at hdiv
          have hrhs : (3 * ((∑ j : S, DS.A j e.val.1 * yx j) - τx e.val.1) + yx e.val.2 + τx e.val.2) / Yx =
              3 * ((∑ j : S, DS.A j e.val.1 * yn' j) - τn' e.val.1) + yn' e.val.2 + τn' e.val.2 := by
            have hsumA : ∑ j : S, DS.A j e.val.1 * yn' j = (∑ j : S, DS.A j e.val.1 * yx j) / Yx := by
              dsimp only [yn']; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [hsumA]; dsimp only [yn', τn']; field_simp [hY_pos.ne']
          linarith only [hdiv, hrhs]
        -- Check `yn' j + τn' j < 1` (so `(yn', τn') ∈ Feas`)!
        have hlt1 : ∀ j : S, yn' j + τn' j < 1 := by
          have : Nonempty S := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
          obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun j => yn' j + τn' j) Finset.univ_nonempty
          obtain ⟨j0, hj0, hmj0⟩ := M.exists_mark_in_strong S hS2 hSstr i0.val i0.property
          have hsc := hscore_gt_L ⟨(i0, ⟨j0, hj0⟩), hmj0⟩
          have hsum_yn : ∑ j : S, yn' j = 1 := by
            dsimp only [yn']; rw [← Finset.sum_div]; exact div_self hY_pos.ne'
          have hAT_le : ∑ j : S, DS.A j i0 * yn' j ≤ 1 - yn' i0 := by
            have h1 : ∑ j : S, DS.A j i0 * yn' j ≤ ∑ j ∈ Finset.univ.erase i0, yn' j := by
              calc ∑ j : S, DS.A j i0 * yn' j
                  = ∑ j ∈ Finset.univ.erase i0, DS.A j i0 * yn' j := by
                      symm; apply Finset.sum_subset (Finset.erase_subset _ _)
                      intro j _ hnot; have heq : j = i0 := by
                        by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
                      rw [heq]; simp [OrientedDigraph.A, DS.loopless]
                _ ≤ ∑ j ∈ Finset.univ.erase i0, yn' j :=
                      Finset.sum_le_sum fun j _ => by
                        have h1 := DS.A_le_one j i0
                        have h2 := div_nonneg (hx_nn (Sum.inl j)) hY_pos.le
                        nlinarith
            have h2 := Finset.add_sum_erase Finset.univ yn' (Finset.mem_univ i0)
            linarith only [h1, h2, hsum_yn]
          have hi0_lt : yn' i0 + τn' i0 < 1 := by
            linarith only [hsc, hLstar_gt1, hAT_le, hi0_max ⟨j0, hj0⟩ (Finset.mem_univ _)]
          exact fun j => lt_of_le_of_lt (hi0_max j (Finset.mem_univ _)) hi0_lt
        let p' : S → ℝ × ℝ := fun j => (yn' j, τn' j)
        have hp'_in : p' ∈ Feas :=
          ⟨fun j => div_nonneg (hx_nn (Sum.inl j)) hY_pos.le,
           fun j => div_nonneg (hx_nn (Sum.inr j)) hY_pos.le,
           by change ∑ j : S, yx j / Yx = 1; rw [← Finset.sum_div]; exact div_self hY_pos.ne',
           fun j => (hlt1 j).le⟩
        have hgt : Lstar < scoreMin p' := by
          rw [Finset.lt_inf'_iff]; intro e _; exact hscore_gt_L e
        have hle : scoreMin p' ≤ Lstar := hpStar_max hp'_in
        linarith only [hgt, hle]
      obtain ⟨fA, hfA_nn, hfA_sum, hfA_col⟩ := hdual_feas
      -- Step 5: Complementary slackness via `pStar.1 > 0` forces EQUALITY in every row `Sum.inl j`!
      have hcol_eq_inl : ∀ j : S, ∑ e : Arcs, fA e * Mmat e (Sum.inl j) = Lstar := by
        have hsum_le : ∑ j : S, (pStar j).1 * (Lstar - ∑ e : Arcs, fA e * Mmat e (Sum.inl j)) ≤ 0 := by
          have h1 : ∑ j : S, (pStar j).1 * (∑ e : Arcs, fA e * Mmat e (Sum.inl j)) +
              ∑ j : S, (pStar j).2 * (∑ e : Arcs, fA e * Mmat e (Sum.inr j)) ≥ Lstar := by
            have hswap1 : ∑ j : S, (pStar j).1 * (∑ e : Arcs, fA e * Mmat e (Sum.inl j)) =
                ∑ e : Arcs, fA e * (∑ j : S, Mmat e (Sum.inl j) * (pStar j).1) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => by ring
            have hswap2 : ∑ j : S, (pStar j).2 * (∑ e : Arcs, fA e * Mmat e (Sum.inr j)) =
                ∑ e : Arcs, fA e * (∑ j : S, Mmat e (Sum.inr j) * (pStar j).2) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => by ring
            rw [hswap1, hswap2, ← Finset.sum_add_distrib]
            calc Lstar = (∑ e : Arcs, fA e) * Lstar := by rw [hfA_sum, one_mul]
              _ = ∑ e : Arcs, fA e * Lstar := Finset.sum_mul ..
              _ ≤ ∑ e : Arcs, fA e * (∑ j : S, Mmat e (Sum.inl j) * (pStar j).1 +
                    ∑ j : S, Mmat e (Sum.inr j) * (pStar j).2) :=
                  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by
                    have hle : Lstar ≤ 3 * ((∑ j : S, DS.A j e.val.1 * (pStar j).1) - (pStar e.val.1).2) +
                        (pStar e.val.2).1 + (pStar e.val.2).2 :=
                      Finset.inf'_le _ (Finset.mem_univ e)
                    have hL : ∑ j : S, Mmat e (Sum.inl j) * (pStar j).1 =
                        3 * (∑ j : S, DS.A j e.val.1 * (pStar j).1) + (pStar e.val.2).1 := by
                      dsimp only [Mmat]; simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; simp
                    have hR : ∑ j : S, Mmat e (Sum.inr j) * (pStar j).2 =
                        (pStar e.val.2).2 - 3 * (pStar e.val.1).2 := by
                      dsimp only [Mmat]; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; simp
                    rw [hL, hR]; linarith only [hle]) (hfA_nn e)
              _ = _ := Finset.sum_congr rfl fun e _ => by ring
          have h2 : ∑ j : S, (pStar j).2 * (∑ e : Arcs, fA e * Mmat e (Sum.inr j)) ≤ 0 :=
            Finset.sum_nonpos fun j _ =>
              mul_nonpos_of_nonneg_of_nonpos (hpStar_in.2.1 j) (hfA_col (Sum.inr j))
          have h3 : ∑ j : S, (pStar j).1 * Lstar = Lstar := by
            rw [← Finset.sum_mul, hpStar_in.2.2.1, one_mul]
          simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith only [h1, h2, h3]
        have hnn : ∀ j : S, 0 ≤ (pStar j).1 * (Lstar - ∑ e : Arcs, fA e * Mmat e (Sum.inl j)) :=
          fun j => mul_nonneg (hpStar_pos j).le (by
            have h := hfA_col (Sum.inl j); dsimp only [Sum.elim_inl] at h; linarith only [h])
        intro j
        have hz : (pStar j).1 * (Lstar - ∑ e : Arcs, fA e * Mmat e (Sum.inl j)) = 0 :=
          le_antisymm ((Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)).trans hsum_le) (hnn j)
        linarith only [(mul_eq_zero.mp hz).resolve_left (hpStar_pos j).ne']
      -- Step 6: Apply `marked_arc_dual_identity` to get `3(Lstar - 1) ≤ 0`, contradicting `Lstar > 1`!
      let f : S → S → ℝ := fun i j => if hm : MS.mark i j = true then fA ⟨(i, j), hm⟩ else 0
      have hf_nn : ∀ i j, 0 ≤ f i j := fun i j => by
        dsimp only [f]; split_ifs with hm
        · exact hfA_nn ⟨(i, j), hm⟩
        · exact le_rfl
      have hf_supp : ∀ i j, MS.mark i j = false → f i j = 0 := fun i j hm => by
        dsimp only [f]; rw [dite_eq_right (by rw [hm]; decide)]
      have hf_sum : ∑ i : S, ∑ j : S, f i j = 1 := by
        rw [← Fintype.sum_prod_type']
        calc ∑ p : S × S, f p.1 p.2
            = ∑ p ∈ Finset.univ.filter (fun p : S × S => MS.mark p.1 p.2 = true), f p.1 p.2 := by
                symm; apply Finset.sum_subset (Finset.subset_univ _)
                intro p _ hnot; rw [Finset.mem_filter] at hnot; push Not at hnot
                exact hf_supp p.1 p.2 (Bool.eq_false_iff.mpr (hnot (Finset.mem_univ _)))
          _ = ∑ e : Arcs, fA e := by
                refine (Finset.sum_bij (fun (e : Arcs) _ => e.val)
                  (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun e _ => by dsimp only [f]; rw [dite_eq_left e.property])).symm
          _ = 1 := hfA_sum
      have hcol_eq : ∀ j : S, 3 * (∑ i : S, DS.A j i * (∑ k : S, f i k)) + (∑ i : S, f i j) = Lstar := by
        intro j
        have h := hcol_eq_inl j
        have heq : ∑ e : Arcs, fA e * Mmat e (Sum.inl j) =
            3 * (∑ i : S, DS.A j i * (∑ k : S, f i k)) + (∑ i : S, f i j) := by
          have h1 : ∑ e : Arcs, fA e * Mmat e (Sum.inl j) =
              ∑ p : S × S, f p.1 p.2 * (3 * DS.A j p.1 + if j = p.2 then 1 else 0) := by
            rw [show ∑ p : S × S, f p.1 p.2 * (3 * DS.A j p.1 + if j = p.2 then 1 else 0) =
                ∑ p ∈ Finset.univ.filter (fun p : S × S => MS.mark p.1 p.2 = true),
                  f p.1 p.2 * (3 * DS.A j p.1 + if j = p.2 then 1 else 0) by
              symm; apply Finset.sum_subset (Finset.subset_univ _)
              intro p _ hnot; rw [Finset.mem_filter] at hnot; push Not at hnot
              rw [hf_supp p.1 p.2 (Bool.eq_false_iff.mpr (hnot (Finset.mem_univ _))), zero_mul]]
            refine Finset.sum_bij (fun (e : Arcs) _ => e.val)
              (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
              (fun e _ => by dsimp only [f, Mmat]; rw [dite_eq_left e.property])
          rw [h1, Fintype.sum_prod_type' (fun i k => f i k * (3 * DS.A j i + if j = k then 1 else 0))]
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          · apply Finset.sum_congr rfl; intro i _
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        linarith only [h, heq]
      obtain ⟨hV_ge, hid⟩ := marked_arc_dual_identity DS htfS MS f hf_nn hf_supp hf_sum Lstar hcol_eq
      have hV_nn : 0 ≤ DS.Fquad (fun i => ∑ j, f i j) -
          ∑ i, ∑ j, DS.A i j * (∑ k, f k i) * (∑ k, f j k) := by
        have hL : DS.Fquad (fun i => ∑ j, f i j) =
            ∑ i, ∑ j, f i j * (∑ k, DS.F i k * (∑ l, f k l)) := by
          unfold OrientedDigraph.Fquad
          calc ∑ i, ∑ k, DS.F i k * (∑ j, f i j) * (∑ l, f k l)
              = ∑ i, ∑ k, (∑ j, f i j) * (DS.F i k * (∑ l, f k l)) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ i, ∑ j, f i j * (∑ k, DS.F i k * (∑ l, f k l)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
        have hR : ∑ i, ∑ j, DS.A i j * (∑ k, f k i) * (∑ k, f j k) =
            ∑ i, ∑ j, f i j * (∑ k, DS.A j k * (∑ l, f k l)) := by
          calc ∑ i, ∑ j, DS.A i j * (∑ k, f k i) * (∑ k, f j k)
              = ∑ i, ∑ j, (∑ k, f k i) * (DS.A i j * (∑ l, f j l)) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i, ∑ k, f k i * (∑ j, DS.A i j * (∑ l, f j l)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
            _ = ∑ k, ∑ i, f k i * (∑ j, DS.A i j * (∑ l, f j l)) := Finset.sum_comm
            _ = ∑ i, ∑ j, f i j * (∑ k, DS.A j k * (∑ l, f k l)) := rfl
        rw [hL, hR, ← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun j _ => ?_
        rw [← mul_sub]
        by_cases hm : MS.mark i j = true
        · refine mul_nonneg (hf_nn i j) ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_nonneg fun k _ => ?_
          rw [← sub_mul]
          refine mul_nonneg ?_ (Finset.sum_nonneg fun l _ => hf_nn k l)
          have hij : DS.adj i j = true := MS.mark_is_arc i j hm
          by_cases hjk : DS.adj j k = true
          · have hki_ne : k ≠ i := fun heq => by
              rw [heq] at hjk
              have hfalse : DS.adj j i = false := DS.oriented i j hij
              rw [hfalse] at hjk; cases hjk
            have hik_f : DS.adj i k = false := by
              by_contra ht; simp only [Bool.not_eq_false] at ht
              exact Finset.disjoint_left.mp (MS.disj_out i j hm)
                (DS.mem_outN_iff.mpr ht) (DS.mem_outN_iff.mpr hjk)
            have hki_f : DS.adj k i = false := htfS i j k hij hjk
            simp [OrientedDigraph.A, OrientedDigraph.F, hjk, hki_ne.symm, hik_f, hki_f]
          · simp only [Bool.not_eq_true] at hjk
            simp only [OrientedDigraph.A, hjk, Bool.false_eq_true, ite_false, sub_zero]
            exact DS.F_nonneg i k
        · simp only [Bool.not_eq_true] at hm; rw [hf_supp i j hm, zero_mul]
      have hpa_nn : 0 ≤ ∑ i : S, ((∑ j : S, f i j) - (∑ j : S, f j i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3L_le : 3 * (Lstar - 1) ≤ 0 := by
        by_cases hD : 0 ≤ (∑ j : S, (∑ i : S, f i j) ^ 2) - (∑ i : S, (∑ j : S, f i j) ^ 2)
        · linarith only [hV_ge, hid, hpa_nn, hD]
        · linarith only [hV_nn, hid, hpa_nn, hD]
      linarith only [h3L_le, hLstar_gt1]
  exact hgen (Fintype.card V) Finset.univ rfl hcard
    (fun u v => by
      obtain ⟨k, hk⟩ := hstrong u.val v.val
      refine ⟨k, ?_⟩
      have hlift : ∀ m x y, D.DirWalk m x y →
          (D.restrict Finset.univ).DirWalk m ⟨x, Finset.mem_univ _⟩ ⟨y, Finset.mem_univ _⟩ := by
        intro m; induction m with
        | zero => intro x y h; subst h; rfl
        | succ m ihm => rintro x y ⟨w, hw1, hw2⟩; exact ⟨⟨w, Finset.mem_univ _⟩, hw1, ihm w y hw2⟩
      exact hlift k u.val v.val hk)
    y τ (fun i _ => hy i) (fun i _ => hτ i) (fun i hi => absurd (Finset.mem_univ i) hi) hY
    (fun i _ j _ hm => hC2 i j hm)

/-- **T46 Theorem 2A (Marked-Arc Two-Cap Theorem at `q = 3`)**:
No triangle-free oriented digraph with a marked-arc family `M` can admit a strong two-cap
onset `(C1)` at `q = 3` (hence `Φ_1 ≥ 0` holds hereditarily on every marked-arc graph!). -/
theorem two_cap_phi1_nonneg_marked_arcs {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (htf : D.TriangleFree) (M : MarkedArcFamily D)
    (hstrong : D.IsStrong) (hcard : 2 ≤ Fintype.card V)
    {c : ℝ} (O : TwoCapOnset D 3 c) : False := by
  have hb_pos : 0 < ∑ i, O.l i := by
    by_contra hle; push Not at hle
    have hl0 : ∀ i, O.l i = 0 := fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => O.hl_nn j) (Finset.mem_univ i)).trans hle) (O.hl_nn i)
    obtain ⟨i0, _⟩ := Finset.card_pos.mp (by rw [Finset.card_univ]; omega : 0 < (Finset.univ : Finset V).card)
    have hlt := O.m_ATl_gt_Fw i0
    simp_rw [hl0, mul_zero, Finset.sum_const_zero, mul_zero] at hlt
    have hFw_nn : 0 ≤ ∑ j, D.F i0 j * O.w j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nonneg i0 j) (O.hw_pos j).le
    linarith only [hlt, hFw_nn]
  apply marked_arc_excludes_strict_C2 D htf M hstrong hcard O.l O.t O.hl_nn O.ht_nn hb_pos
  intro i j hm
  have hij := M.mark_is_arc i j hm
  have hsub : D.outN j ⊆ D.gapN i := by
    intro k hk
    rw [OrientedDigraph.mem_outN_iff] at hk
    rw [OrientedDigraph.mem_gapN_iff]
    refine ⟨(fun heq => by rw [← heq, D.oriented i j hij] at hk; cases hk), ?_, ?_⟩
    · by_contra h1; simp only [Bool.not_eq_false] at h1
      exact Finset.disjoint_left.mp (M.disj_out i j hm)
        (D.mem_outN_iff.mpr h1) (D.mem_outN_iff.mpr hk)
    · exact htf i j k hij hk
  have hFw_ge : ∑ k, D.A j k * O.w k ≤ ∑ k, D.F i k * O.w k := by
    rw [D.sum_A_mul, D.sum_F_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (O.hw_pos k).le
  have hst := O.hstat i
  have hδw : 0 < (1 - c) * O.w i := mul_pos (by linarith [O.hc1]) (O.hw_pos i)
  have h3_gt : ∑ k, D.F i k * O.w k < 3 * c * ((∑ k, D.A k i * O.l k) - O.t i) := by
    norm_num at hst; linarith only [hst, hδw]
  have h3_gt' : ∑ k, D.A j k * O.w k < 3 * ((∑ k, D.A k i * O.l k) - O.t i) := by
    have h1 : (∑ k, D.F i k * O.w k) / c < 3 * ((∑ k, D.A k i * O.l k) - O.t i) := by
      rw [div_lt_iff₀ O.hc0]; linarith only [h3_gt]
    have h2 : ∑ k, D.F i k * O.w k ≤ (∑ k, D.F i k * O.w k) / c := by
      have hFw_nn : 0 ≤ ∑ k, D.F i k * O.w k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (D.F_nonneg i k) (O.hw_pos k).le
      rw [le_div_iff₀ O.hc0]; nlinarith only [O.hc1, hFw_nn]
    linarith only [hFw_ge, h1, h2]
  have hrow_j := O.hrow j
  have hbj : O.b - c * O.l j - O.t j ≤ ∑ k, D.A j k * O.w k := by
    linarith only [hrow_j, O.hs_nn j]
  have hcl : c * O.l j ≤ O.l j := by nlinarith only [O.hc1, O.hl_nn j]
  linarith only [h3_gt', hbj, hcl, O.hl_sum]

/-- **T46 Theorem 2A Corollary (Underlying Triangle-Free Graphs at `q = 3`)**:
Every orientation of an undirected triangle-free graph carries a canonical `MarkedArcFamily`
(mark ALL arcs!), so no strong two-cap onset `(C1)` exists at `q = 3`! -/
theorem two_cap_phi1_nonneg_triangle_free_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (hutf : D.UndirTriangleFree)
    (hstrong : D.IsStrong) (hcard : 2 ≤ Fintype.card V)
    {c : ℝ} (O : TwoCapOnset D 3 c) : False := by
  have htf : D.TriangleFree := fun a b c hab hbc => by
    by_contra hca; simp only [Bool.not_eq_false] at hca
    exact hutf a b c ⟨Or.inl hab, Or.inl hbc, Or.inr hca⟩
  let M : MarkedArcFamily D :=
    { mark := D.adj
      mark_is_arc := fun _ _ h => h
      disj_out := fun i j hij => by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rw [OrientedDigraph.mem_outN_iff] at hk1 hk2
        exact hutf i j k ⟨Or.inl hij, Or.inl hk2, Or.inl hk1⟩
      indep_tails := fun i k j _ hij hkj => by
        refine ⟨?_, ?_⟩
        · by_contra h1; simp only [Bool.not_eq_false] at h1
          exact hutf i k j ⟨Or.inl h1, Or.inl hkj, Or.inl hij⟩
        · by_contra h2; simp only [Bool.not_eq_false] at h2
          exact hutf i k j ⟨Or.inr h2, Or.inl hkj, Or.inl hij⟩
      exists_mark_in_strong := fun S hS2 hSstr i hi => by
        obtain ⟨j, hjS, hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
        obtain ⟨k, hk⟩ := hSstr ⟨i, hi⟩ ⟨j, hjS⟩
        cases k with
        | zero => exact absurd (congrArg Subtype.val hk).symm hne
        | succ m =>
          obtain ⟨w, hw1, _⟩ := hk
          exact ⟨w.val, w.property, hw1⟩ }
  exact two_cap_phi1_nonneg_marked_arcs D htf M hstrong hcard O

/-! ### Section 4: All-`q` Two-Cap `Φ_1 ≥ 0` at Undirected Girth `> q` (T48 Thm 2A, `(P2)–(P3)`) -/

/-- **T48 Theorem 2A `(P2)` Exclusion**:
At every `q ≥ 3`, if `D` admits a nonnegative nonzero price vector `p` with
`(q - 2) * A p ≤ F p` and `(q - 2) * Aᵀ p ≤ F p`, then no two-cap onset `(P1)` can exist! -/
theorem two_cap_P2_excludes_onset {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q c : ℝ} (O : TwoCapOnset D q c)
    (p : V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_pos : 0 < ∑ i, p i)
    (hP2_fwd : ∀ i, (q - 2) * ∑ j, D.A i j * p j ≤ ∑ j, D.F i j * p j)
    (hP2_rev : ∀ i, (q - 2) * ∑ j, D.A j i * p j ≤ ∑ j, D.F i j * p j) : False := by
  have hq0 : 0 < q := by linarith [O.hq]
  have hk_nn : 0 ≤ q - 1 := by linarith [O.hq]
  -- Add `k * (m Aᵀ l > F w)` + `(m A d > F (k^2 l + d))` and divide by `q`:
  -- `(q - 2) * (A d + k Aᵀ l) > F (k l + d)` in every row!
  have hrow_strict : ∀ i : V,
      ∑ j, D.F i j * ((q - 1) * O.l j + O.d j) <
      (q - 2) * ((∑ j, D.A i j * O.d j) + (q - 1) * (∑ j, D.A j i * O.l j)) := by
    intro i
    have h1 := O.m_ATl_gt_Fw i
    have h2 := O.m_Ad_gt_F_k2l_d i
    have hcomb : (q - 1) * (∑ j, D.F i j * O.w j) +
        (∑ j, D.F i j * ((q - 1) ^ 2 * O.l j + O.d j)) <
        (q - 1) * (q * (q - 2) * ∑ j, D.A j i * O.l j) +
        q * (q - 2) * ∑ j, D.A i j * O.d j := by
      have hm1 := mul_lt_mul_of_pos_left h1 (by linarith [O.hq] : 0 < q - 1)
      linarith only [hm1, h2]
    have hLHS : (q - 1) * (∑ j, D.F i j * O.w j) +
        (∑ j, D.F i j * ((q - 1) ^ 2 * O.l j + O.d j)) =
        q * ∑ j, D.F i j * ((q - 1) * O.l j + O.d j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← O.hld j]; ring
    have hRHS : (q - 1) * (q * (q - 2) * ∑ j, D.A j i * O.l j) +
        q * (q - 2) * ∑ j, D.A i j * O.d j =
        q * ((q - 2) * ((∑ j, D.A i j * O.d j) + (q - 1) * (∑ j, D.A j i * O.l j))) := by ring
    rw [hLHS, hRHS] at hcomb
    nlinarith only [hcomb, hq0]
  -- Pair with `p` and contradict `(P2)`!
  have hex : ∃ i0, 0 < p i0 := by
    by_contra hall; push Not at hall
    linarith only [hp_pos, Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i]
  have hsum_lt : ∑ i, p i * (∑ j, D.F i j * ((q - 1) * O.l j + O.d j)) <
      ∑ i, p i * ((q - 2) * ((∑ j, D.A i j * O.d j) + (q - 1) * (∑ j, D.A j i * O.l j))) :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow_strict i).le (hp_nn i))
      (let ⟨i0, hi0⟩ := hex; ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hrow_strict i0) hi0⟩)
  have hL_eq : ∑ i, p i * (∑ j, D.F i j * ((q - 1) * O.l j + O.d j)) =
      ∑ j, ((q - 1) * O.l j + O.d j) * (∑ i, D.F j i * p i) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by rw [D.F_symm i j]; ring
  have hR_eq : ∑ i, p i * ((q - 2) * ((∑ j, D.A i j * O.d j) + (q - 1) * (∑ j, D.A j i * O.l j))) =
      ∑ j, O.d j * ((q - 2) * ∑ i, D.A i j * p i) +
      ∑ j, ((q - 1) * O.l j) * ((q - 2) * ∑ i, D.A j i * p i) := by
    have h1 : ∀ i, p i * ((q - 2) * ((∑ j, D.A i j * O.d j) + (q - 1) * (∑ j, D.A j i * O.l j))) =
        (q - 2) * (p i * ∑ j, D.A i j * O.d j) + (q - 2) * (q - 1) * (p i * ∑ j, D.A j i * O.l j) :=
      fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hR_le : ∑ j, O.d j * ((q - 2) * ∑ i, D.A i j * p i) +
      ∑ j, ((q - 1) * O.l j) * ((q - 2) * ∑ i, D.A j i * p i) ≤
      ∑ j, ((q - 1) * O.l j + O.d j) * (∑ i, D.F j i * p i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      have h1 := mul_le_mul_of_nonneg_left (hP2_rev j) (O.hd_nn j)
      have h2 := mul_le_mul_of_nonneg_left (hP2_fwd j) (mul_nonneg hk_nn (O.hl_nn j))
      linarith only [h1, h2]
  linarith only [hsum_lt, hL_eq, hR_eq, hR_le]

/-- **T48 Theorem 2A `(P3)` Chordless Cycle Criterion**:
An induced directed `g`-cycle (`g ≥ q + 1`) where every exterior vertex `v` has
`R_v = |I_v ∩ C|` and `S_v = |O_v ∩ C|` satisfying `k * R_v + S_v ≤ g ∧ R_v + k * S_v ≤ g`
satisfies `(P2)` with uniform prices on the cycle! -/
theorem chordless_cycle_P3_gives_P2 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℕ) (hq : 3 ≤ q)
    (g : ℕ) (hg : q + 1 ≤ g)
    (cyc : Fin g → V) (hinj : Function.Injective cyc)
    (hcyc_eq : ∀ i j : Fin g, D.adj (cyc i) (cyc j) = true ↔ j.val = (i.val + 1) % g)
    (hP3 : ∀ v : V, v ∉ Finset.univ.image cyc →
      (q - 1) * (D.inN v ∩ Finset.univ.image cyc).card + (D.outN v ∩ Finset.univ.image cyc).card ≤ g ∧
      (D.inN v ∩ Finset.univ.image cyc).card + (q - 1) * (D.outN v ∩ Finset.univ.image cyc).card ≤ g) :
    let C := Finset.univ.image cyc
    let p : V → ℝ := fun v => if v ∈ C then 1 else 0
    (∀ v, 0 ≤ p v) ∧ 0 < ∑ v, p v ∧
    (∀ v, ((q : ℝ) - 2) * ∑ u, D.A v u * p u ≤ ∑ u, D.F v u * p u) ∧
    (∀ v, ((q : ℝ) - 2) * ∑ u, D.A u v * p u ≤ ∑ u, D.F v u * p u) := by
  intro C p
  have hC_card : C.card = g := by
    dsimp only [C]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hp_sum : ∑ v, p v = (g : ℝ) := by
    simp only [p, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hC_card]
  have hA_eq : ∀ v, ∑ u, D.A v u * p u = ((D.outN v ∩ C).card : ℝ) := fun v => by
    rw [D.sum_A_mul, OrientedDigraph.mass]
    simp only [p, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hAT_eq : ∀ v, ∑ u, D.A u v * p u = ((D.inN v ∩ C).card : ℝ) := fun v => by
    rw [D.sum_AT_mul, OrientedDigraph.mass]
    simp only [p, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hF_eq : ∀ v, ∑ u, D.F v u * p u = ((D.gapN v ∩ C).card : ℝ) := fun v => by
    rw [D.sum_F_mul, OrientedDigraph.mass]
    simp only [p, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart_C : ∀ v,
      (if v ∈ C then (1 : ℕ) else 0) + (D.outN v ∩ C).card + (D.inN v ∩ C).card +
        (D.gapN v ∩ C).card = g := by
    intro v
    have hp := D.partition_sum p v
    rw [hp_sum, ← D.sum_A_mul, ← D.sum_AT_mul, ← D.sum_F_mul, hA_eq, hAT_eq, hF_eq] at hp
    have hnat : ((if v ∈ C then (1 : ℕ) else 0) + (D.outN v ∩ C).card +
        (D.inN v ∩ C).card + (D.gapN v ∩ C).card : ℝ) = (g : ℝ) := by
      dsimp only [p] at hp; by_cases hv : v ∈ C <;> simp [hv] at hp ⊢ <;> linarith only [hp]
    exact_mod_cast hnat
  have hcyc_deg : ∀ i : Fin g, (D.outN (cyc i) ∩ C).card = 1 ∧ (D.inN (cyc i) ∩ C).card = 1 := by
    intro i
    let nxt : Fin g := ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩
    let prv : Fin g := ⟨(i.val + g - 1) % g, Nat.mod_lt _ (by omega)⟩
    have hout_eq : D.outN (cyc i) ∩ C = {cyc nxt} := by
      ext u; simp only [Finset.mem_inter, OrientedDigraph.mem_outN_iff, Finset.mem_singleton, C, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, j, rfl⟩
        have hj := (hcyc_eq i j).mp ha
        congr 1; exact Fin.ext hj
      · rintro rfl; exact ⟨(hcyc_eq i nxt).mpr rfl, nxt, rfl⟩
    have hin_eq : D.inN (cyc i) ∩ C = {cyc prv} := by
      ext u; simp only [Finset.mem_inter, OrientedDigraph.mem_inN_iff, Finset.mem_singleton, C, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, j, rfl⟩
        have hj := (hcyc_eq j i).mp ha
        congr 1; exact Fin.ext (by
          have := j.isLt; have := i.isLt
          dsimp only [prv]
          by_cases hj1 : j.val + 1 < g
          · rw [Nat.mod_eq_of_lt hj1] at hj
            rw [hj, show j.val + 1 + g - 1 = j.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have : j.val + 1 = g := by omega
            rw [this, Nat.mod_self] at hj
            rw [hj]; simp [Nat.mod_eq_of_lt (by omega : g - 1 < g)]; omega)
      · rintro rfl; refine ⟨(hcyc_eq prv i).mpr ?_, prv, rfl⟩
        have := i.isLt; dsimp only [prv]
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : g - 1 < g),
            show g - 1 + 1 = g by omega, Nat.mod_self]
        · rw [show i.val + g - 1 = (i.val - 1) + g by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < g), show i.val - 1 + 1 = i.val by omega,
            Nat.mod_eq_of_lt (by omega)]
    rw [hout_eq, hin_eq]; simp
  refine ⟨fun v => by dsimp only [p]; split_ifs <;> norm_num,
    by rw [hp_sum]; exact_mod_cast (by omega : 0 < g), ?_, ?_⟩
  · intro v; rw [hA_eq, hF_eq]
    have hp := hpart_C v
    by_cases hv : v ∈ C
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have ⟨ho, hi⟩ := hcyc_deg i
      simp only [hv, ite_true, ho, hi] at hp
      rw [ho]
      have hgap : (q - 2 : ℕ) ≤ (D.gapN (cyc i) ∩ C).card := by omega
      have hcast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
      have hreal : ((q - 2 : ℕ) : ℝ) ≤ ((D.gapN (cyc i) ∩ C).card : ℝ) := by exact_mod_cast hgap
      rw [hcast] at hreal; simp only [Nat.cast_one, mul_one]; exact hreal
    · simp only [hv, ite_false, zero_add] at hp
      have h := (hP3 v hv).2
      change (D.inN v ∩ C).card + (q - 1) * (D.outN v ∩ C).card ≤ g at h
      have hnat : (q - 2) * (D.outN v ∩ C).card ≤ (D.gapN v ∩ C).card := by
        have hq1 : (q - 1) * (D.outN v ∩ C).card = (q - 2) * (D.outN v ∩ C).card + (D.outN v ∩ C).card := by
          have : q - 1 = (q - 2) + 1 := by omega
          rw [this, add_mul, one_mul]
        rw [hq1] at h
        omega
      have hcast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
      have hreal : (((q - 2) * (D.outN v ∩ C).card : ℕ) : ℝ) ≤ ((D.gapN v ∩ C).card : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_mul, hcast] at hreal
  · intro v; rw [hAT_eq, hF_eq]
    have hp := hpart_C v
    by_cases hv : v ∈ C
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have ⟨ho, hi⟩ := hcyc_deg i
      simp only [hv, ite_true, ho, hi] at hp
      rw [hi]
      have hgap : (q - 2 : ℕ) ≤ (D.gapN (cyc i) ∩ C).card := by omega
      have hcast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
      have hreal : ((q - 2 : ℕ) : ℝ) ≤ ((D.gapN (cyc i) ∩ C).card : ℝ) := by exact_mod_cast hgap
      rw [hcast] at hreal; simp only [Nat.cast_one, mul_one]; exact hreal
    · simp only [hv, ite_false, zero_add] at hp
      have h := (hP3 v hv).1
      change (q - 1) * (D.inN v ∩ C).card + (D.outN v ∩ C).card ≤ g at h
      have hnat : (q - 2) * (D.inN v ∩ C).card ≤ (D.gapN v ∩ C).card := by
        have hq1 : (q - 1) * (D.inN v ∩ C).card = (q - 2) * (D.inN v ∩ C).card + (D.inN v ∩ C).card := by
          have : q - 1 = (q - 2) + 1 := by omega
          rw [this, add_mul, one_mul]
        rw [hq1] at h
        omega
      have hcast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
      have hreal : (((q - 2) * (D.inN v ∩ C).card : ℕ) : ℝ) ≤ ((D.gapN v ∩ C).card : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_mul, hcast] at hreal

/-- **T48 Theorem 2A (Wheel-Free Graphs at `q = 3`)**:
If a legal `q = 3` digraph contains an induced directed cycle of length `g ≥ 4` such that every
outside vertex has at most `2` undirected neighbors on the cycle, no two-cap onset exists! -/
theorem two_cap_phi1_nonneg_wheel_free_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {c : ℝ} (O : TwoCapOnset D 3 c)
    (g : ℕ) (hg : 4 ≤ g)
    (cyc : Fin g → V) (hinj : Function.Injective cyc)
    (hcyc_eq : ∀ i j : Fin g, D.adj (cyc i) (cyc j) = true ↔ j.val = (i.val + 1) % g)
    (hno_wheel : ∀ v : V, v ∉ Finset.univ.image cyc →
      (D.inN v ∩ Finset.univ.image cyc).card + (D.outN v ∩ Finset.univ.image cyc).card ≤ 2) :
    False := by
  have hP3 : ∀ v : V, v ∉ Finset.univ.image cyc →
      (3 - 1) * (D.inN v ∩ Finset.univ.image cyc).card + (D.outN v ∩ Finset.univ.image cyc).card ≤ g ∧
      (D.inN v ∩ Finset.univ.image cyc).card + (3 - 1) * (D.outN v ∩ Finset.univ.image cyc).card ≤ g := by
    intro v hv; have h := hno_wheel v hv; omega
  obtain ⟨hp_nn, hp_pos, hfwd, hrev⟩ := chordless_cycle_P3_gives_P2 D 3 (by norm_num) g hg cyc hinj hcyc_eq hP3
  exact two_cap_P2_excludes_onset D O _ hp_nn hp_pos (by simpa using hfwd) (by simpa using hrev)

/-- **T48 Theorem 2A (All-`q` Undirected Girth `> q`)**:
At every `q ≥ 3`, if a strong oriented digraph `D` on `|V| ≥ 2` vertices contains a chordless
directed cycle `C` of length `g ≥ q + 1` and has undirected girth `> q` (so every outside vertex
can have at most `1` contact on `C` if `g ≤ 2q - 1`, or in general `R_v + S_v ≤ ⌊g / (q - 1)⌋`
by cyclic separation `≥ q - 1`!), then no two-cap onset `(P1)` can exist! -/
theorem two_cap_phi1_nonneg_undirected_girth_gt_q {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℕ) (hq : 3 ≤ q) {c : ℝ} (O : TwoCapOnset D (q : ℝ) c)
    (g : ℕ) (hg : q + 1 ≤ g)
    (cyc : Fin g → V) (hinj : Function.Injective cyc)
    (hcyc_eq : ∀ i j : Fin g, D.adj (cyc i) (cyc j) = true ↔ j.val = (i.val + 1) % g)
    (hsep : ∀ v : V, v ∉ Finset.univ.image cyc →
      (q - 1) * ((D.inN v ∩ Finset.univ.image cyc).card + (D.outN v ∩ Finset.univ.image cyc).card) ≤ g) :
    False := by
  have hP3 : ∀ v : V, v ∉ Finset.univ.image cyc →
      (q - 1) * (D.inN v ∩ Finset.univ.image cyc).card + (D.outN v ∩ Finset.univ.image cyc).card ≤ g ∧
      (D.inN v ∩ Finset.univ.image cyc).card + (q - 1) * (D.outN v ∩ Finset.univ.image cyc).card ≤ g := by
    intro v hv; have h := hsep v hv
    have h1 : (q - 1) * (D.inN v ∩ Finset.univ.image cyc).card + (D.outN v ∩ Finset.univ.image cyc).card ≤
        (q - 1) * ((D.inN v ∩ Finset.univ.image cyc).card + (D.outN v ∩ Finset.univ.image cyc).card) := by
      rw [mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
    have h2 : (D.inN v ∩ Finset.univ.image cyc).card + (q - 1) * (D.outN v ∩ Finset.univ.image cyc).card ≤
        (q - 1) * ((D.inN v ∩ Finset.univ.image cyc).card + (D.outN v ∩ Finset.univ.image cyc).card) := by
      rw [mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
    exact ⟨h1.trans h, h2.trans h⟩
  obtain ⟨hp_nn, hp_pos, hfwd, hrev⟩ := chordless_cycle_P3_gives_P2 D q hq g hg cyc hinj hcyc_eq hP3
  exact two_cap_P2_excludes_onset D O _ hp_nn hp_pos hfwd hrev

/-! ### Section 5: Complementary Two-Branch Certification `(P6)–(P8)` & Extension by Zero (T48 Thm 2B) -/

/-- Certificate `(P7)` for a permission pair `(D0, T0)` at `q = 3`. -/
structure CertP7 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (D0 T0 : Finset V) where
  u : V → ℝ
  v : V → ℝ
  hu_nn : ∀ i, 0 ≤ u i
  hv_nn : ∀ i, 0 ≤ v i
  hu_sum : ∑ i, u i = 1
  hrow : ∀ i, ((∑ j, D.A j i * u j) - ∑ j, D.F i j * v j) + u i + 3 * (∑ j, D.A i j * v j) ≤ 1
  hD0 : ∀ i ∈ D0, (∑ j, D.A j i * u j) - ∑ j, D.F i j * v j ≤ 0
  hT0 : ∀ i ∈ T0, u i ≤ 3 * v i

/-- **T48 Thm 2B `(P6)–(P7)` Exclusion**:
On any permission pair `(D0, T0)` covering a two-cap onset's `d_i * t_i = 0` split
(`∀ i, d i > 0 → i ∈ D0`, `∀ i, t i > 0 → i ∈ T0`), a certificate `CertP7 D D0 T0`
strictly contradicts the onset `(P1)` at `q = 3`! -/
theorem complementary_P7_excludes_onset {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {c : ℝ} (O : TwoCapOnset D 3 c)
    (D0 T0 : Finset V)
    (hD0 : ∀ i, 0 < O.d i → i ∈ D0)
    (hT0 : ∀ i, 0 < O.t i → i ∈ T0)
    (cert : CertP7 D D0 T0) : False := by
  have hb_pos : 0 < O.b := by
    by_contra hle; push Not at hle
    have hl0 : ∀ i, O.l i = 0 := fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => O.hl_nn j) (Finset.mem_univ i)).trans (by linarith [O.hl_sum]))
        (O.hl_nn i)
    -- Then `D.F w < 3 Aᵀ l = 0`, contradicting `w > 0`!
    by_cases hne : (Finset.univ : Finset V).Nonempty
    · obtain ⟨i0, _⟩ := hne
      have hlt := O.m_ATl_gt_Fw i0
      simp_rw [hl0, mul_zero, Finset.sum_const_zero, mul_zero] at hlt
      have hFw_nn : 0 ≤ ∑ j, D.F i0 j * O.w j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nonneg i0 j) (O.hw_pos j).le
      linarith only [hlt, hFw_nn]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have := cert.hu_sum; simp [hne] at this
  -- Pair `u` with row inequality `A(l + d) + l + t ≥ b 1` (actually `A w + c l + t = b 1 + s` gives
  -- `A w + l + t ≥ b 1`, strictly so when we scale `d` by `1 + ε` since `A d > 0` in every row!).
  have hAd_pos : ∀ i, 0 < ∑ j, D.A i j * O.d j := fun i => by
    have h := O.m_Ad_gt_F_k2l_d i
    have hFnn : 0 ≤ ∑ j, D.F i j * ((3 - 1) ^ 2 * O.l j + O.d j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nonneg i j)
        (add_nonneg (mul_nonneg (by norm_num) (O.hl_nn j)) (O.hd_nn j))
    linarith only [h, hFnn]
  have hslack_pos : ∀ i, 0 < 3 * (∑ j, D.A j i * O.l j) - 3 * O.t i - ∑ j, D.F i j * O.w j := fun i => by
    have hst := O.hstat i
    have hδw : 0 < (1 - c) * O.w i := mul_pos (by linarith [O.hc1]) (O.hw_pos i)
    have h1 : ∑ j, D.F i j * O.w j < 3 * c * ((∑ j, D.A j i * O.l j) - O.t i) := by
      norm_num at hst; linarith only [hst, hδw]
    have hAT_t_nn : 0 ≤ (∑ j, D.A j i * O.l j) - O.t i := by
      have hFw_nn : 0 ≤ ∑ j, D.F i j * O.w j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nonneg i j) (O.hw_pos j).le
      nlinarith only [h1, hFw_nn, O.hc0]
    nlinarith only [h1, O.hc1, hAT_t_nn]
  -- Pick `ε > 0` small enough that `ε * (F d)_i ≤ slack_i` for all `i`!
  have hneV : (Finset.univ : Finset V).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := cert.hu_sum; simp [hemp] at this
  let slack : V → ℝ := fun i => 3 * (∑ j, D.A j i * O.l j) - 3 * O.t i - ∑ j, D.F i j * O.w j
  let ε : ℝ := Finset.univ.inf' hneV fun i => slack i / (1 + ∑ j, D.F i j * O.d j)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro i _
    exact div_pos (hslack_pos i) (by
      have := Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (D.F_nonneg i j) (O.hd_nn j)
      linarith)
  have hε_feas : ∀ i, ε * ∑ j, D.F i j * O.d j ≤ slack i := fun i => by
    have hle : ε ≤ slack i / (1 + ∑ j, D.F i j * O.d j) := Finset.inf'_le _ (Finset.mem_univ i)
    have hden : 0 < 1 + ∑ j, D.F i j * O.d j := by
      have := Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (D.F_nonneg i j) (O.hd_nn j)
      linarith
    rw [le_div_iff₀ hden] at hle
    nlinarith only [hle, hε_pos]
  let y : V → ℝ := fun i => O.l i / O.b
  let z : V → ℝ := fun i => (1 + ε) * O.d i / O.b
  let τ : V → ℝ := fun i => O.t i / O.b
  -- Check the two `(P6)` inequalities for `(y, z, τ)`!
  have hP6_1 : ∀ i, O.b / O.b < (∑ j, D.A i j * (y j + z j)) + y i + τ i := fun i => by
    have h1 := O.hrow i
    have hcl : c * O.l i ≤ O.l i := by nlinarith only [O.hc1, O.hl_nn i]
    have hAw : ∑ j, D.A i j * (O.l j + O.d j) = ∑ j, D.A i j * O.w j :=
      Finset.sum_congr rfl fun j _ => by rw [O.hld j]
    have hnum : O.b < (∑ j, D.A i j * (O.l j + (1 + ε) * O.d j)) + O.l i + O.t i := by
      have hsplit : ∑ j, D.A i j * (O.l j + (1 + ε) * O.d j) =
          (∑ j, D.A i j * O.w j) + ε * ∑ j, D.A i j * O.d j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← O.hld j]; ring
      rw [hsplit]
      have hAdε : 0 < ε * ∑ j, D.A i j * O.d j := mul_pos hε_pos (hAd_pos i)
      linarith only [h1, hcl, O.hs_nn i, hAdε]
    have hdiv := div_lt_div_of_pos_right hnum hb_pos
    have hR : ((∑ j, D.A i j * (O.l j + (1 + ε) * O.d j)) + O.l i + O.t i) / O.b =
        (∑ j, D.A i j * (y j + z j)) + y i + τ i := by
      dsimp only [y, z, τ]; rw [add_div, add_div, Finset.sum_div]
      congr 1; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rwa [hR] at hdiv
  have hP6_2 : ∀ i, (∑ j, D.F i j * (y j + z j)) + 3 * τ i ≤ 3 * ∑ j, D.A j i * y j := fun i => by
    have hsplit : ∑ j, D.F i j * (O.l j + (1 + ε) * O.d j) =
        (∑ j, D.F i j * O.w j) + ε * ∑ j, D.F i j * O.d j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← O.hld j]; ring
    have hnum : (∑ j, D.F i j * (O.l j + (1 + ε) * O.d j)) + 3 * O.t i ≤
        3 * ∑ j, D.A j i * O.l j := by
      rw [hsplit]; have := hε_feas i; dsimp only [slack] at this; linarith only [this]
    have hdiv := div_le_div_of_nonneg_right hnum hb_pos.le
    have hL : ((∑ j, D.F i j * (O.l j + (1 + ε) * O.d j)) + 3 * O.t i) / O.b =
        (∑ j, D.F i j * (y j + z j)) + 3 * τ i := by
      dsimp only [y, z, τ]; rw [add_div, Finset.sum_div]; congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    have hR : (3 * ∑ j, D.A j i * O.l j) / O.b = 3 * ∑ j, D.A j i * y j := by
      dsimp only [y]; rw [mul_div_assoc, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rwa [hL, hR] at hdiv
  -- Pair `u` with `hP6_1` and `v` with `hP6_2`!
  have h1 : 1 < ∑ i, cert.u i * ((∑ j, D.A i j * (y j + z j)) + y i + τ i) := by
    have hex : ∃ i0, 0 < cert.u i0 := by
      by_contra hall; push Not at hall
      linarith only [cert.hu_sum, Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i]
    calc 1 = ∑ i, cert.u i * 1 := by simp [cert.hu_sum]
      _ < ∑ i, cert.u i * ((∑ j, D.A i j * (y j + z j)) + y i + τ i) :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (by simpa [div_self hb_pos.ne'] using (hP6_1 i).le) (cert.hu_nn i))
            (let ⟨i0, hi0⟩ := hex; ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (by simpa [div_self hb_pos.ne'] using hP6_1 i0) hi0⟩)
  have h2 : ∑ i, cert.v i * ((∑ j, D.F i j * (y j + z j)) + 3 * τ i) ≤
      ∑ i, cert.v i * (3 * ∑ j, D.A j i * y j) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hP6_2 i) (cert.hv_nn i)
  -- Collect coefficients of `y, z, τ`!
  let Q : V → ℝ := fun j => (∑ i, D.A i j * cert.u i) - ∑ i, D.F j i * cert.v i
  have hy_sum : ∑ j, y j = 1 := by dsimp only [y]; rw [← Finset.sum_div, O.hl_sum, div_self hb_pos.ne']
  have hcomb' : ∑ i, cert.u i * ((∑ j, D.A i j * (y j + z j)) + y i + τ i) +
      (∑ i, cert.v i * (3 * ∑ j, D.A j i * y j) -
        ∑ i, cert.v i * ((∑ j, D.F i j * (y j + z j)) + 3 * τ i)) =
      ∑ j, (Q j + cert.u j + 3 * ∑ i, D.A j i * cert.v i) * y j +
      ∑ j, Q j * z j + ∑ j, (cert.u j - 3 * cert.v j) * τ j := by
    have hAu : ∑ i, cert.u i * ∑ j, D.A i j * (y j + z j) = ∑ j, (∑ i, D.A i j * cert.u i) * (y j + z j) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have hFv : ∑ i, cert.v i * ∑ j, D.F i j * (y j + z j) = ∑ j, (∑ i, D.F j i * cert.v i) * (y j + z j) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [D.F_symm i j]; ring
    have hATv : ∑ i, cert.v i * (3 * ∑ j, D.A j i * y j) = ∑ j, (3 * ∑ i, D.A j i * cert.v i) * y j := by
      simp_rw [← mul_assoc, mul_comm _ (3 : ℝ), mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hLHS1 : ∑ i, cert.u i * ((∑ j, D.A i j * (y j + z j)) + y i + τ i) =
        ∑ j, (∑ i, D.A i j * cert.u i) * (y j + z j) + ∑ j, cert.u j * y j + ∑ j, cert.u j * τ j := by
      have ht : ∀ i, cert.u i * ((∑ j, D.A i j * (y j + z j)) + y i + τ i) =
          cert.u i * (∑ j, D.A i j * (y j + z j)) + cert.u i * y i + cert.u i * τ i := fun _ => by ring
      simp_rw [ht, Finset.sum_add_distrib, hAu]
    have hLHS2 : ∑ i, cert.v i * ((∑ j, D.F i j * (y j + z j)) + 3 * τ i) =
        ∑ j, (∑ i, D.F j i * cert.v i) * (y j + z j) + ∑ j, 3 * cert.v j * τ j := by
      have ht : ∀ i, cert.v i * ((∑ j, D.F i j * (y j + z j)) + 3 * τ i) =
          cert.v i * (∑ j, D.F i j * (y j + z j)) + 3 * cert.v i * τ i := fun _ => by ring
      simp_rw [ht, Finset.sum_add_distrib, hFv]
    rw [hLHS1, hLHS2, hATv]
    dsimp only [Q]
    simp_rw [add_mul, mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hRHS_le : ∑ j, (Q j + cert.u j + 3 * ∑ i, D.A j i * cert.v i) * y j +
      ∑ j, Q j * z j + ∑ j, (cert.u j - 3 * cert.v j) * τ j ≤ 1 := by
    have hr1 : ∑ j, (Q j + cert.u j + 3 * ∑ i, D.A j i * cert.v i) * y j ≤ 1 := by
      calc ∑ j, (Q j + cert.u j + 3 * ∑ i, D.A j i * cert.v i) * y j
          ≤ ∑ j, 1 * y j := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (cert.hrow j) (div_nonneg (O.hl_nn j) hb_pos.le)
        _ = 1 := by simp [hy_sum]
    have hr2 : ∑ j, Q j * z j ≤ 0 := Finset.sum_nonpos fun j _ => by
      by_cases hdj : O.d j = 0
      · simp [z, hdj]
      · have hdp : 0 < O.d j := lt_of_le_of_ne (O.hd_nn j) (Ne.symm hdj)
        exact mul_nonpos_of_nonpos_of_nonneg (cert.hD0 j (hD0 j hdp))
          (div_nonneg (mul_nonneg (by linarith [hε_pos]) (O.hd_nn j)) hb_pos.le)
    have hr3 : ∑ j, (cert.u j - 3 * cert.v j) * τ j ≤ 0 := Finset.sum_nonpos fun j _ => by
      by_cases htj : O.t j = 0
      · simp [τ, htj]
      · have htp : 0 < O.t j := lt_of_le_of_ne (O.ht_nn j) (Ne.symm htj)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [cert.hT0 j (hT0 j htp)])
          (div_nonneg (O.ht_nn j) hb_pos.le)
    linarith only [hr1, hr2, hr3]
  linarith only [h1, h2, hcomb', hRHS_le]

/-- **T48 Theorem 2B `(P8)` Complementary Single-Vertex Branches Suffice**:
Because `d_j * t_j = 0` at every onset, ANY pair of certificates for
`(V \ {j}, V)` and `(V, V \ {j})` suffices to exclude every two-cap onset `(P1)` at `q = 3`! -/
theorem two_cap_complementary_branches_suffice {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {c : ℝ} (O : TwoCapOnset D 3 c)
    (j : V)
    (cert1 : CertP7 D (Finset.univ.erase j) Finset.univ)
    (cert2 : CertP7 D Finset.univ (Finset.univ.erase j)) : False := by
  by_cases hdj : O.d j = 0
  · exact complementary_P7_excludes_onset D O (Finset.univ.erase j) Finset.univ
      (fun i hi => Finset.mem_erase.mpr ⟨fun heq => by subst heq; linarith only [hi, hdj], Finset.mem_univ i⟩)
      (fun i _ => Finset.mem_univ i) cert1
  · have htj : O.t j = 0 := (mul_eq_zero.mp (O.hdt j)).resolve_left hdj
    exact complementary_P7_excludes_onset D O Finset.univ (Finset.univ.erase j)
      (fun i _ => Finset.mem_univ i)
      (fun i hi => Finset.mem_erase.mpr ⟨fun heq => by subst heq; linarith only [hi, htj], Finset.mem_univ i⟩)
      cert2

/-- **T48 Theorem 2B Extension by Zero**:
A `(P7)` certificate on a core `C ⊆ V` extends by zero to a `(P7)` certificate on `V`
(with `D0 = D0_C ∪ D0_ext`, `T0 = T0_C`) whenever every exterior vertex `x ∉ C` satisfies
`u(I_x) + 3 v(O_x) ≤ 1 + v(F_x)` and (`x ∈ D0_ext → u(I_x) ≤ v(F_x)`)! -/
theorem P7_extension_by_zero {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (C : Finset V) (D0_C T0_C : Finset C) (D0_ext : Finset V)
    (certC : CertP7 (D.restrict C) D0_C T0_C)
    (hExt_row : ∀ x ∉ C,
      (∑ j ∈ C, D.A j x * (if h : j ∈ C then certC.u ⟨j, h⟩ else 0)) +
      3 * (∑ j ∈ C, D.A x j * (if h : j ∈ C then certC.v ⟨j, h⟩ else 0)) ≤
      1 + ∑ j ∈ C, D.F x j * (if h : j ∈ C then certC.v ⟨j, h⟩ else 0))
    (hExt_D0 : ∀ x ∈ D0_ext, x ∉ C →
      (∑ j ∈ C, D.A j x * (if h : j ∈ C then certC.u ⟨j, h⟩ else 0)) ≤
      ∑ j ∈ C, D.F x j * (if h : j ∈ C then certC.v ⟨j, h⟩ else 0)) :
    Nonempty (CertP7 D (D0_C.image Subtype.val ∪ (D0_ext \ C)) (T0_C.image Subtype.val)) := by
  let u : V → ℝ := fun x => if h : x ∈ C then certC.u ⟨x, h⟩ else 0
  let v : V → ℝ := fun x => if h : x ∈ C then certC.v ⟨x, h⟩ else 0
  have hu_sum : ∑ x : V, u x = 1 := by
    calc ∑ x : V, u x = ∑ x ∈ C, u x := by
          symm; apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx; simp [u, hx]
      _ = ∑ x : C, certC.u x := by
          rw [← Finset.sum_coe_sort C]; exact Finset.sum_congr rfl fun x _ => dite_eq_left x.property
      _ = 1 := certC.hu_sum
  have hATu : ∀ x : V, ∑ j : V, D.A j x * u j = ∑ j ∈ C, D.A j x * u j := fun x => by
    symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; simp [u, hj]
  have hAv : ∀ x : V, ∑ j : V, D.A x j * v j = ∑ j ∈ C, D.A x j * v j := fun x => by
    symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; simp [v, hj]
  have hFv : ∀ x : V, ∑ j : V, D.F x j * v j = ∑ j ∈ C, D.F x j * v j := fun x => by
    symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; simp [v, hj]
  refine ⟨⟨u, v,
    fun x => by dsimp only [u]; split_ifs with h; exact certC.hu_nn ⟨x, h⟩; exact le_rfl,
    fun x => by dsimp only [v]; split_ifs with h; exact certC.hv_nn ⟨x, h⟩; exact le_rfl,
    hu_sum, ?_, ?_, ?_⟩⟩
  · intro x; rw [hATu, hAv, hFv]
    by_cases hx : x ∈ C
    · have h := certC.hrow ⟨x, hx⟩
      have h1 : ∑ j : C, (D.restrict C).A j ⟨x, hx⟩ * certC.u j = ∑ j ∈ C, D.A j x * u j := by
        rw [← Finset.sum_coe_sort C]; exact Finset.sum_congr rfl fun j _ => by
          change D.A j.val x * certC.u j = D.A j.val x * (if h : j.val ∈ C then certC.u ⟨j.val, h⟩ else 0)
          rw [dite_eq_left j.property]
      have h2 : ∑ j : C, (D.restrict C).A ⟨x, hx⟩ j * certC.v j = ∑ j ∈ C, D.A x j * v j := by
        rw [← Finset.sum_coe_sort C]; exact Finset.sum_congr rfl fun j _ => by
          change D.A x j.val * certC.v j = D.A x j.val * (if h : j.val ∈ C then certC.v ⟨j.val, h⟩ else 0)
          rw [dite_eq_left j.property]
      have h3 : ∑ j : C, (D.restrict C).F ⟨x, hx⟩ j * certC.v j = ∑ j ∈ C, D.F x j * v j := by
        rw [← Finset.sum_coe_sort C]; exact Finset.sum_congr rfl fun j _ => by
          have hF : (D.restrict C).F ⟨x, hx⟩ j = D.F x j.val := by
            simp only [OrientedDigraph.F, OrientedDigraph.restrict, ne_eq]
            by_cases hxj : x = j.val
            · simp [hxj]
            · have hne : (⟨x, hx⟩ : C) ≠ j := fun h => hxj (congrArg Subtype.val h)
              simp [hxj, hne]
          rw [hF]; dsimp only [v]; rw [dite_eq_left j.property]
      rw [h1, h2, h3] at h; simpa [u, v, hx] using h
    · simp only [u, hx, dite_false, add_zero]
      linarith only [hExt_row x hx]
  · intro x hx; rw [hATu, hFv]
    by_cases hxC : x ∈ C
    · rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨y, hyD, hyx⟩ := Finset.mem_image.mp h1
        have hy_eq : y = ⟨x, hxC⟩ := Subtype.ext hyx
        rw [hy_eq] at hyD
        have h := certC.hD0 ⟨x, hxC⟩ hyD
        have hA' : ∑ j : C, (D.restrict C).A j ⟨x, hxC⟩ * certC.u j = ∑ j ∈ C, D.A j x * u j := by
          rw [← Finset.sum_coe_sort C]; exact Finset.sum_congr rfl fun j _ => by
            change D.A j.val x * certC.u j = D.A j.val x * (if h : j.val ∈ C then certC.u ⟨j.val, h⟩ else 0)
            rw [dite_eq_left j.property]
        have hF' : ∑ j : C, (D.restrict C).F ⟨x, hxC⟩ j * certC.v j = ∑ j ∈ C, D.F x j * v j := by
          rw [← Finset.sum_coe_sort C]; exact Finset.sum_congr rfl fun j _ => by
            have hF : (D.restrict C).F ⟨x, hxC⟩ j = D.F x j.val := by
              simp only [OrientedDigraph.F, OrientedDigraph.restrict, ne_eq]
              by_cases hxj : x = j.val
              · simp [hxj]
              · have hne : (⟨x, hxC⟩ : C) ≠ j := fun h => hxj (congrArg Subtype.val h)
                simp [hxj, hne]
            rw [hF]; dsimp only [v]; rw [dite_eq_left j.property]
        rw [hA', hF'] at h; exact h
      · exact absurd hxC (Finset.mem_sdiff.mp h2).2
    · rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨y, _, hyx⟩ := Finset.mem_image.mp h1; exact absurd (hyx ▸ y.property) hxC
      · linarith only [hExt_D0 x (Finset.mem_sdiff.mp h2).1 hxC]
  · intro x hx
    obtain ⟨y, hyT, hyx⟩ := Finset.mem_image.mp hx
    subst hyx; simpa [u, v, y.property] using certC.hT0 y hyT

/-! ### Section 6: Outregular Two-Cap Window `(C3)–(C4)` (T46 §2.2) -/

/-- **T46 §2.2 `(C3)–(C4)` Outregular Two-Cap Window**:
At any two-cap onset `(C1)` on a `d0`-outregular graph with `Δ = max |I_i|`,
`G = n - c - d0 - Δ > 0`, `R_w = ∑ (Δ - |I_i|) w_i > 0`, `W = ∑ w`, `b' = W - b`,
`s_* = ∑ s`, `t_* = ∑ t`, `M = q(q-2)c`, `γ = 1 + M`:
1. `M * d0 * b = G * W + M * t_* + R_w`,
2. `M * Δ * b' = G * (W + M * b) + M * s_* + γ * R_w`,
3. If `ρ ≥ 0`, `t_* ≥ ρ * b`, `s_* ≥ ρ * b'`, then `d0 > ρ`, `Δ > ρ`,
   `G / (M * (d0 - ρ)) < b / W < (M * (Δ - ρ) - G) / (M * (Δ - ρ + G))`, AND
   `G * (n - c - 2 * ρ) < M * (d0 - ρ) * (Δ - ρ)`! -/
theorem outregular_two_cap_window {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) {q c : ℝ} (O : TwoCapOnset D q c)
    (d0 Δ ρ : ℝ) (hreg : ∀ i, ((D.outN i).card : ℝ) = d0)
    (_hΔ_ge : ∀ i, ((D.inN i).card : ℝ) ≤ Δ)
    (hG_pos : 0 < (Fintype.card V : ℝ) - c - d0 - Δ)
    (hRw_pos : 0 < ∑ i, (Δ - ((D.inN i).card : ℝ)) * O.w i)
    (_hρ_nn : 0 ≤ ρ)
    (ht_floor : ρ * O.b ≤ ∑ i, O.t i)
    (hs_floor : ρ * ((∑ i, O.w i) - O.b) ≤ ∑ i, O.s i) :
    let n : ℝ := (Fintype.card V : ℝ)
    let M : ℝ := q * (q - 2) * c
    let γ : ℝ := 1 + M
    let W : ℝ := ∑ i, O.w i
    let b' : ℝ := W - O.b
    let G : ℝ := n - c - d0 - Δ
    let Rw : ℝ := ∑ i, (Δ - ((D.inN i).card : ℝ)) * O.w i
    let t_star : ℝ := ∑ i, O.t i
    let s_star : ℝ := ∑ i, O.s i
    (M * d0 * O.b = G * W + M * t_star + Rw) ∧
    (M * Δ * b' = G * (W + M * O.b) + M * s_star + γ * Rw) ∧
    (0 < d0 - ρ) ∧ (0 < Δ - ρ) ∧
    (G * (n - c - 2 * ρ) < M * (d0 - ρ) * (Δ - ρ)) := by
  intro n M γ W b' G Rw t_star s_star
  have hM_pos : 0 < M := mul_pos (mul_pos (by linarith [O.hq]) (by linarith [O.hq])) O.hc0
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => O.hw_pos i) Finset.univ_nonempty
  have hb_pos : 0 < O.b := by
    by_contra hle; push Not at hle
    have hl0 : ∀ i, O.l i = 0 := fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => O.hl_nn j) (Finset.mem_univ i)).trans (by linarith [O.hl_sum]))
        (O.hl_nn i)
    obtain ⟨i0⟩ := ‹Nonempty V›
    have hlt := O.m_ATl_gt_Fw i0
    simp_rw [hl0, mul_zero, Finset.sum_const_zero, mul_zero] at hlt
    have hFw_nn : 0 ≤ ∑ j, D.F i0 j * O.w j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nonneg i0 j) (O.hw_pos j).le
    linarith only [hlt, hFw_nn]
  have hd_sum : ∑ i, O.d i = b' := by
    dsimp only [b', W]
    have : ∑ i, O.l i + ∑ i, O.d i = ∑ i, O.w i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => O.hld i
    linarith only [this, O.hl_sum]
  have hb'_pos : 0 < b' := by
    rw [← hd_sum]; by_contra hle; push Not at hle
    have hd0 : ∀ i, O.d i = 0 := fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => O.hd_nn j) (Finset.mem_univ i)).trans hle) (O.hd_nn i)
    obtain ⟨i0⟩ := ‹Nonempty V›
    have hlt := O.m_Ad_gt_F_k2l_d i0
    simp_rw [hd0, mul_zero, Finset.sum_const_zero, mul_zero] at hlt
    have hFnn : 0 ≤ ∑ j, D.F i0 j * ((q - 1) ^ 2 * O.l j + 0) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nonneg i0 j) (by nlinarith [O.hl_nn j])
    linarith only [hlt, hFnn]
  have hsum_F_v : ∀ v : V → ℝ,
      ∑ i, ∑ j, D.F i j * v j =
      (n - 1 - d0) * (∑ j, v j) - ∑ j, ((D.inN j).card : ℝ) * v j := fun v => by
    have h1 : ∀ i, ∑ j, D.F i j * v j =
        (∑ j, v j) - v i - (∑ j, D.A i j * v j) - (∑ j, D.A j i * v j) := fun i => by
      have hp := D.partition_sum v i
      rw [← D.sum_A_mul, ← D.sum_AT_mul, ← D.sum_F_mul] at hp; linarith only [hp]
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp_rw [Finset.sum_sub_distrib]
    have hcard : ∑ _i : V, (∑ j, v j) = n * ∑ j, v j := by
      dsimp only [n]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hA1 : ∑ i, ∑ j, D.A i j * v j = ∑ j, ((D.inN j).card : ℝ) * v j := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_mul]; congr 1
      have := D.sum_AT_mul (fun _ => (1 : ℝ)) j
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have hA2 : ∑ i, ∑ j, D.A j i * v j = d0 * ∑ j, v j := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
      have : ∀ j, ∑ i, D.A j i = d0 := fun j => by
        have := D.sum_A_mul (fun _ => (1 : ℝ)) j
        simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
        exact this
      simp_rw [this, ← Finset.mul_sum]
    rw [hcard, hA1, hA2]; ring
  have hRw_eq : ∀ v : V → ℝ, ∑ j, ((D.inN j).card : ℝ) * v j = Δ * (∑ j, v j) - ∑ j, (Δ - ((D.inN j).card : ℝ)) * v j := fun v => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hC3_1 : M * d0 * O.b = G * W + M * t_star + Rw := by
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => O.hstat i
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
    rw [hsum_F_v O.w, hRw_eq O.w] at hsum
    have hATl : ∑ i, ∑ j, D.A j i * O.l j = d0 * O.b := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
      have : ∀ j, ∑ i, D.A j i = d0 := fun j => by
        have := D.sum_A_mul (fun _ => (1 : ℝ)) j
        simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
        exact this
      simp_rw [this, ← Finset.mul_sum, O.hl_sum]
    rw [hATl] at hsum
    change _ + (1 - c) * W = M * (d0 * O.b - t_star) at hsum
    dsimp only [G, W, Rw, t_star]; linarith only [hsum]
  have hC3_2 : M * Δ * b' = G * (W + M * O.b) + M * s_star + γ * Rw := by
    let z : V → ℝ := fun j => γ * O.l j + O.d j
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => O.D_z_eq i
    dsimp only at hsum
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
    change (∑ i, ∑ j, D.F i j * z j) + (1 - c) * (∑ i, z i) =
        M * ((∑ i, ∑ j, D.A i j * O.d j) - s_star) at hsum
    rw [hsum_F_v z, hRw_eq z] at hsum
    have hz_sum : ∑ j, z j = W + M * O.b := by
      dsimp only [z, γ]
      have ht : ∀ j, (1 + M) * O.l j + O.d j = O.w j + M * O.l j := fun j => by rw [← O.hld j]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, O.hl_sum]
      rfl
    have hdef_z : ∑ j, (Δ - ((D.inN j).card : ℝ)) * z j =
        γ * Rw - M * ∑ j, (Δ - ((D.inN j).card : ℝ)) * O.d j := by
      dsimp only [z, γ, Rw]
      have ht : ∀ j, (Δ - ((D.inN j).card : ℝ)) * ((1 + M) * O.l j + O.d j) =
          (1 + M) * ((Δ - ((D.inN j).card : ℝ)) * O.w j) - M * ((Δ - ((D.inN j).card : ℝ)) * O.d j) :=
        fun j => by rw [← O.hld j]; ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hAd : ∑ i, ∑ j, D.A i j * O.d j =
        Δ * b' - ∑ j, (Δ - ((D.inN j).card : ℝ)) * O.d j := by
      have hA1 : ∑ i, ∑ j, D.A i j * O.d j = ∑ j, ((D.inN j).card : ℝ) * O.d j := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_mul]; congr 1
        have := D.sum_AT_mul (fun _ => (1 : ℝ)) j
        simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul] at this
        exact this
      rw [hA1, hRw_eq O.d, hd_sum]
    rw [hz_sum, hdef_z, hAd] at hsum
    dsimp only [G]; linarith only [hsum]
  have hd0_gt : 0 < d0 - ρ := by
    have : G * W < M * (d0 - ρ) * O.b := by
      have h1 : M * ρ * O.b ≤ M * t_star := by nlinarith only [ht_floor, hM_pos]
      linarith only [hC3_1, h1, hRw_pos]
    have hGW : 0 < G * W := mul_pos hG_pos hW_pos
    have hMb : 0 < M * O.b := mul_pos hM_pos hb_pos
    nlinarith only [this, hGW, hMb]
  have hΔ_gt : 0 < Δ - ρ := by
    have : G * (W + M * O.b) < M * (Δ - ρ) * b' := by
      have h1 : M * ρ * b' ≤ M * s_star := by nlinarith only [hs_floor, hM_pos]
      have h2 : 0 < γ * Rw := mul_pos hγ_pos hRw_pos
      linarith only [hC3_2, h1, h2]
    have hpos : 0 < G * (W + M * O.b) := mul_pos hG_pos (by nlinarith only [hW_pos, hM_pos, hb_pos])
    have hMb' : 0 < M * b' := mul_pos hM_pos hb'_pos
    nlinarith only [this, hpos, hMb']
  have hC4 : G * (n - c - 2 * ρ) < M * (d0 - ρ) * (Δ - ρ) := by
    have h1 : G * W < M * (d0 - ρ) * O.b := by
      have : M * ρ * O.b ≤ M * t_star := by nlinarith only [ht_floor, hM_pos]
      linarith only [hC3_1, this, hRw_pos]
    have h2 : G * (W + M * O.b) < M * (Δ - ρ) * b' := by
      have h1' : M * ρ * b' ≤ M * s_star := by nlinarith only [hs_floor, hM_pos]
      have h2' : 0 < γ * Rw := mul_pos hγ_pos hRw_pos
      linarith only [hC3_2, h1', h2']
    have h2_exact : (G + Δ - ρ) * (M * O.b) < (M * (Δ - ρ) - G) * W := by
      dsimp only [b'] at h2; nlinarith only [h2]
    have h1_exact : G * W < (d0 - ρ) * (M * O.b) := by linarith only [h1]
    have hchain_e : (G + Δ - ρ) * (G * W) < (d0 - ρ) * ((M * (Δ - ρ) - G) * W) := by
      have ha1 := mul_lt_mul_of_pos_left h1_exact (by linarith only [hG_pos, hΔ_gt] : 0 < G + Δ - ρ)
      have ha2 := mul_lt_mul_of_pos_left h2_exact hd0_gt
      linarith only [ha1, ha2]
    have hdivW_e : (G + Δ - ρ) * G < (d0 - ρ) * (M * (Δ - ρ) - G) := by
      nlinarith only [hchain_e, hW_pos]
    have hident : M * (d0 - ρ) * (Δ - ρ) - G * (n - c - 2 * ρ) =
        (d0 - ρ) * (M * (Δ - ρ) - G) - (G + Δ - ρ) * G := by
      dsimp only [G]; ring
    linarith only [hdivW_e, hident]
  exact ⟨hC3_1, hC3_2, hd0_gt, hΔ_gt, hC4⟩

/-! ### Section 7: Expanded Packing `(R26)` & Two-Generation Selector Relay Repayment at `54/59` (T48 Thm 3A, §3.3) -/

/-- **T48 §3.3 `(R26)` Expanded Packing**:
If a row `i` in a cut `X` satisfies `p > 0`, `B p ≥ 1` (tight `B p = 1` gives `B p ≥ 1`),
and admits a probability `μ` with `0 ≤ θ ≤ 1` and `(1 + θ) * (Bᵀ μ)_k ≤ 3 * (1_{F_i} + θ * 1_{O_i})_k`,
then the cut row score `b_i = 3 P - 1 - (Bᵀ p)_i + p_i - 3 (A p_X)_i` satisfies `b_i ≥ (1 + θ) * p_i`!
(Here stated directly from the two T44 `(R1)` base bounds `b_i ≥ p_i - 1 + 3 p(F_i)` and
`b_i ≥ 2 p_i - 2 + 3 p(F_i ∪ O_i)`!) -/
theorem expanded_packing_R26 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (i : V) (p : V → ℝ) (b_i : ℝ)
    (hp_nn : ∀ k, 0 ≤ p k)
    (hBp_ge : ∀ k, 1 ≤ D.Bmul 3 p k)
    (hR1_a : p i - 1 + 3 * OrientedDigraph.mass p (D.gapN i) ≤ b_i)
    (hR1_b : 2 * p i - 2 + 3 * (OrientedDigraph.mass p (D.gapN i) + OrientedDigraph.mass p (D.outN i)) ≤ b_i)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (μ : V → ℝ) (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_sum : ∑ k, μ k = 1)
    (hpack : ∀ k, (1 + θ) * D.BTmul 3 μ k ≤
      3 * ((if k ∈ D.gapN i then (1 : ℝ) else 0) + θ * (if k ∈ D.outN i then (1 : ℝ) else 0))) :
    (1 + θ) * p i ≤ b_i := by
  have hmix : (1 + θ) * p i - (1 + θ) +
      3 * (OrientedDigraph.mass p (D.gapN i) + θ * OrientedDigraph.mass p (D.outN i)) ≤ b_i := by
    have ha := mul_le_mul_of_nonneg_left hR1_a (show 0 ≤ 1 - θ by linarith)
    have hb := mul_le_mul_of_nonneg_left hR1_b hθ0
    have hsum : (1 - θ) * (p i - 1 + 3 * OrientedDigraph.mass p (D.gapN i)) +
        θ * (2 * p i - 2 + 3 * (OrientedDigraph.mass p (D.gapN i) + OrientedDigraph.mass p (D.outN i))) =
        (1 + θ) * p i - (1 + θ) +
        3 * (OrientedDigraph.mass p (D.gapN i) + θ * OrientedDigraph.mass p (D.outN i)) := by ring
    have hRHS : (1 - θ) * b_i + θ * b_i = b_i := by ring
    linarith only [ha, hb, hsum, hRHS]
  have hpair : 1 + θ ≤ 3 * (OrientedDigraph.mass p (D.gapN i) + θ * OrientedDigraph.mass p (D.outN i)) := by
    calc 1 + θ = ∑ k, (1 + θ) * μ k := by rw [← Finset.mul_sum, hμ_sum, mul_one]
      _ ≤ ∑ k, (1 + θ) * μ k * D.Bmul 3 p k :=
          Finset.sum_le_sum fun k _ => by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (hBp_ge k) (mul_nonneg (show 0 ≤ 1 + θ by linarith) (hμ_nn k))
      _ = ∑ k, p k * ((1 + θ) * D.BTmul 3 μ k) := by
          unfold OrientedDigraph.Bmul OrientedDigraph.BTmul
          have ht1 : ∀ k, (1 + θ) * μ k * (p k + 3 * ∑ j, D.A k j * p j) =
              (1 + θ) * (p k * μ k) + 3 * (1 + θ) * (μ k * ∑ j, D.A k j * p j) := fun _ => by ring
          have ht2 : ∀ k, p k * ((1 + θ) * (μ k + 3 * ∑ j, D.A j k * μ j)) =
              (1 + θ) * (p k * μ k) + 3 * (1 + θ) * (p k * ∑ j, D.A j k * μ j) := fun _ => by ring
          simp_rw [ht1, ht2, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k, p k * (3 * ((if k ∈ D.gapN i then (1 : ℝ) else 0) +
            θ * (if k ∈ D.outN i then (1 : ℝ) else 0))) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpack k) (hp_nn k)
      _ = 3 * (OrientedDigraph.mass p (D.gapN i) + θ * OrientedDigraph.mass p (D.outN i)) := by
          have ht : ∀ k, p k * (3 * ((if k ∈ D.gapN i then (1 : ℝ) else 0) +
              θ * (if k ∈ D.outN i then (1 : ℝ) else 0))) =
              3 * ((if k ∈ D.gapN i then p k else 0) + θ * (if k ∈ D.outN i then p k else 0)) := by
            intro k; by_cases h1 : k ∈ D.gapN i <;> by_cases h2 : k ∈ D.outN i <;> simp [h1, h2] <;> ring
          simp_rw [ht, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite_mem, Finset.univ_inter]
          rfl
  linarith only [hmix, hpair]

/-- **Weighted Mantel Lemma** on an undirected triangle-free subset `S` (used in T48 Thm 3A `(R23)`):
For any nonnegative weights `p` on `S`, `∑_{i ∈ S} p_i (p_i + p(F_i ∩ S)) ≥ (p(S))² / 2`! -/
private lemma weighted_mantel_self_gap {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (S : Finset V) (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      ¬((D.adj a b = true ∨ D.adj b a = true) ∧
        (D.adj b c = true ∨ D.adj c b = true) ∧
        (D.adj a c = true ∨ D.adj c a = true)))
    (p : V → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (∑ i ∈ S, p i) ^ 2 / 2 ≤
      ∑ i ∈ S, p i * (p i + ∑ j ∈ S, D.F i j * p j) := by
  -- Equivalent to `∑_{i, j ∈ S} D.A i j * p i * p j ≤ (∑_{i ∈ S} p i)² / 4`!
  have haux : ∀ k : ℕ, ∀ y : V → ℝ, (∀ i ∈ S, 0 ≤ y i) →
      (S.filter fun i => 0 < y i).card ≤ k →
      ∑ i ∈ S, ∑ j ∈ S, D.A i j * y i * y j ≤ (∑ i ∈ S, y i) ^ 2 / 4 := by
    intro k
    induction k with
    | zero =>
      intro y hy hc
      have hy0 : ∀ i ∈ S, y i = 0 := fun i hi => by
        by_contra hne; have hpos : 0 < y i := lt_of_le_of_ne (hy i hi) (Ne.symm hne)
        have : 0 < (S.filter fun i => 0 < y i).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hpos⟩⟩
        omega
      have h1 : ∑ i ∈ S, ∑ j ∈ S, D.A i j * y i * y j = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by rw [hy0 i hi]; ring
      rw [h1]; positivity
    | succ k ih =>
      intro y hy hc
      let supp := S.filter fun i => 0 < y i
      by_cases hle_k : supp.card ≤ k
      · exact ih y hy hle_k
      · by_cases hnonedge : ∃ u ∈ supp, ∃ v ∈ supp, u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false
        · obtain ⟨u, hu, v, hv, huv, hno1, hno2⟩ := hnonedge
          have huS : u ∈ S := (Finset.mem_filter.mp hu).1
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          have hu_pos : 0 < y u := (Finset.mem_filter.mp hu).2
          have hv_pos : 0 < y v := (Finset.mem_filter.mp hv).2
          let deg : V → ℝ := fun w => ∑ j ∈ S, (D.A w j + D.A j w) * y j
          let move : ℝ → V → ℝ := fun t i => if i = u then y u + t else if i = v then y v - t else y i
          have hlin_diff : ∀ t : ℝ,
              (∑ i ∈ S, ∑ j ∈ S, D.A i j * move t i * move t j) -
              (∑ i ∈ S, ∑ j ∈ S, D.A i j * y i * y j) = t * (deg u - deg v) := by
            intro t
            have hterm : ∀ i ∈ S, ∀ j ∈ S,
                D.A i j * move t i * move t j - D.A i j * y i * y j =
                (D.A i j * (if i = u then t else if i = v then -t else 0)) * y j +
                (D.A i j * y i) * (if j = u then t else if j = v then -t else 0) := by
              intro i _ j _; dsimp only [move]
              by_cases hiu : i = u
              · by_cases hju : j = u
                · rw [hiu, hju]; simp only [ite_true, huv, OrientedDigraph.A, D.loopless]; norm_num
                · by_cases hjv : j = v
                  · rw [hiu, hjv]; simp only [ite_true, huv, huv.symm, ite_false, OrientedDigraph.A, hno1]; norm_num
                  · rw [hiu]; simp only [ite_true, hju, hjv, ite_false]; ring
              · by_cases hiv : i = v
                · by_cases hju : j = u
                  · rw [hiv, hju]; simp only [ite_true, huv, huv.symm, ite_false, OrientedDigraph.A, hno2]; norm_num
                  · by_cases hjv : j = v
                    · rw [hiv, hjv]; simp only [ite_true, huv.symm, ite_false, OrientedDigraph.A, D.loopless]; norm_num
                    · rw [hiv]; simp only [ite_true, huv.symm, hju, hjv, ite_false]; ring
                · by_cases hju : j = u
                  · rw [hju]; simp only [hiu, hiv, ite_true, ite_false]; ring
                  · by_cases hjv : j = v
                    · rw [hjv]; simp only [hiu, hiv, huv.symm, ite_true, ite_false]; ring
                    · simp only [hiu, hiv, hju, hjv, ite_false]; ring
            rw [← Finset.sum_sub_distrib]
            calc ∑ i ∈ S, (∑ j ∈ S, D.A i j * move t i * move t j - ∑ j ∈ S, D.A i j * y i * y j)
                = ∑ i ∈ S, ∑ j ∈ S, (D.A i j * move t i * move t j - D.A i j * y i * y j) :=
                    Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib ..).symm
              _ = ∑ i ∈ S, ∑ j ∈ S,
                    ((D.A i j * (if i = u then t else if i = v then -t else 0)) * y j +
                     (D.A i j * y i) * (if j = u then t else if j = v then -t else 0)) :=
                    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
              _ = (∑ i ∈ S, ∑ j ∈ S, (D.A i j * (if i = u then t else if i = v then -t else 0)) * y j) +
                  (∑ i ∈ S, ∑ j ∈ S, (D.A i j * y i) * (if j = u then t else if j = v then -t else 0)) := by
                    simp_rw [Finset.sum_add_distrib]
              _ = (t * ∑ j ∈ S, D.A u j * y j - t * ∑ j ∈ S, D.A v j * y j) +
                  (t * ∑ i ∈ S, D.A i u * y i - t * ∑ i ∈ S, D.A i v * y i) := by
                    congr 1
                    · have : ∀ i ∈ S, ∑ j ∈ S, (D.A i j * (if i = u then t else if i = v then -t else 0)) * y j =
                          (if i = u then t * ∑ j ∈ S, D.A u j * y j else 0) -
                          (if i = v then t * ∑ j ∈ S, D.A v j * y j else 0) := by
                        intro i _
                        by_cases hiu : i = u
                        · subst hiu; simp [huv, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                        · by_cases hiv : i = v
                          · subst hiv; simp [huv.symm, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                          · simp [hiu, hiv]
                      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib,
                        Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [huS, hvS]
                    · rw [Finset.sum_comm]
                      have : ∀ j ∈ S, ∑ i ∈ S, (D.A i j * y i) * (if j = u then t else if j = v then -t else 0) =
                          (if j = u then t * ∑ i ∈ S, D.A i u * y i else 0) -
                          (if j = v then t * ∑ i ∈ S, D.A i v * y i else 0) := by
                        intro j _
                        by_cases hju : j = u
                        · subst hju; simp [huv, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
                        · by_cases hjv : j = v
                          · subst hjv; simp [huv.symm, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
                          · simp [hju, hjv]
                      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib,
                        Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [huS, hvS]
              _ = t * (deg u - deg v) := by
                    dsimp only [deg]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
          have hmass_eq : ∀ t : ℝ, ∑ i ∈ S, move t i = ∑ i ∈ S, y i := fun t => by
            have : ∀ i ∈ S, move t i = y i + (if i = u then t else 0) - (if i = v then t else 0) := by
              intro i _; dsimp only [move]
              by_cases hiu : i = u
              · subst hiu; simp [huv]
              · by_cases hiv : i = v
                · subst hiv; simp [huv.symm]
                · simp [hiu, hiv]
            rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [huS, hvS]
          by_cases hdeg : deg v ≤ deg u
          · have hnn : ∀ i ∈ S, 0 ≤ move (y v) i := fun i hi => by
              dsimp only [move]; split_ifs <;> linarith [hy i hi, hu_pos, hv_pos]
            have hsub : (S.filter fun i => 0 < move (y v) i) ⊆ supp.erase v := fun i hi => by
              rw [Finset.mem_filter] at hi; rw [Finset.mem_erase, Finset.mem_filter]
              have hne : i ≠ v := fun heq => by rw [heq] at hi; simp [move, huv.symm] at hi
              refine ⟨hne, hi.1, ?_⟩
              by_cases hiu : i = u
              · rw [hiu]; exact hu_pos
              · have : move (y v) i = y i := by simp [move, hiu, hne]
                linarith [hi.2, this]
            have hcard_lt : (S.filter fun i => 0 < move (y v) i).card ≤ k := by
              have h1 := Finset.card_le_card hsub
              have hpos : 0 < supp.card := Finset.card_pos.mpr ⟨v, hv⟩
              rw [Finset.card_erase_of_mem hv] at h1
              change supp.card ≤ k + 1 at hc; omega
            have hih := ih (move (y v)) hnn hcard_lt
            rw [hmass_eq] at hih
            nlinarith only [hih, hlin_diff (y v), hv_pos, hdeg]
          · push Not at hdeg
            have hnn : ∀ i ∈ S, 0 ≤ move (-y u) i := fun i hi => by
              dsimp only [move]; split_ifs <;> linarith [hy i hi, hu_pos, hv_pos]
            have hsub : (S.filter fun i => 0 < move (-y u) i) ⊆ supp.erase u := fun i hi => by
              rw [Finset.mem_filter] at hi; rw [Finset.mem_erase, Finset.mem_filter]
              have hne : i ≠ u := fun heq => by rw [heq] at hi; simp [move] at hi
              refine ⟨hne, hi.1, ?_⟩
              by_cases hiv : i = v
              · rw [hiv]; exact hv_pos
              · have : move (-y u) i = y i := by simp [move, hne, hiv]
                linarith [hi.2, this]
            have hcard_lt : (S.filter fun i => 0 < move (-y u) i).card ≤ k := by
              have h1 := Finset.card_le_card hsub
              have hpos : 0 < supp.card := Finset.card_pos.mpr ⟨u, hu⟩
              rw [Finset.card_erase_of_mem hu] at h1
              change supp.card ≤ k + 1 at hc; omega
            have hih := ih (move (-y u)) hnn hcard_lt
            rw [hmass_eq] at hih
            nlinarith only [hih, hlin_diff (-y u), hu_pos, hdeg]
        · push Not at hnonedge
          have hadj : ∀ u ∈ supp, ∀ v ∈ supp, u ≠ v → D.adj u v = true ∨ D.adj v u = true := by
            intro u hu v hv huv
            by_cases h1 : D.adj u v = true
            · exact Or.inl h1
            · simp only [Bool.not_eq_true] at h1
              exact Or.inr (by
                by_contra h2; simp only [Bool.not_eq_true] at h2
                exact hnonedge u hu v hv huv h1 h2)
          have hle2 : supp.card ≤ 2 := by
            by_contra hgt; push Not at hgt
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < supp.card)
            obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < supp.card) a
            have hrest : 0 < ((supp.erase a).erase b).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hb⟩),
                  Finset.card_erase_of_mem ha]; omega
            obtain ⟨c, hc⟩ := Finset.card_pos.mp hrest
            have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
            have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            have hcS : c ∈ supp := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
            exact htf a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
              c (Finset.mem_filter.mp hcS).1
              ⟨hadj a ha b hb hba.symm, hadj b hb c hcS hcb.symm, hadj a ha c hcS hca.symm⟩
          have hsum_supp : ∑ i ∈ S, y i = ∑ i ∈ supp, y i := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _); intro i hi hnot
            rw [Finset.mem_filter] at hnot; push Not at hnot
            exact le_antisymm (hnot hi) (hy i hi)
          have hedge_supp : ∑ i ∈ S, ∑ j ∈ S, D.A i j * y i * y j =
              ∑ i ∈ supp, ∑ j ∈ supp, D.A i j * y i * y j := by
            symm
            calc ∑ i ∈ supp, ∑ j ∈ supp, D.A i j * y i * y j
                = ∑ i ∈ supp, ∑ j ∈ S, D.A i j * y i * y j :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
                      rw [Finset.mem_filter] at hnot; push Not at hnot
                      rw [le_antisymm (hnot hj) (hy j hj)]; ring
              _ = ∑ i ∈ S, ∑ j ∈ S, D.A i j * y i * y j :=
                    Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot =>
                      Finset.sum_eq_zero fun j _ => by
                        rw [Finset.mem_filter] at hnot; push Not at hnot
                        rw [le_antisymm (hnot hi) (hy i hi)]; ring
          rw [hedge_supp, hsum_supp]
          have hc_eq : supp.card = 2 ∨ supp.card ≤ 1 := by omega
          rcases hc_eq with h2 | h1
          · obtain ⟨a, b, hab, hsupp_eq⟩ := Finset.card_eq_two.mp h2
            have ha_mem : a ∈ supp := by rw [hsupp_eq]; exact Finset.mem_insert_self a {b}
            have hb_mem : b ∈ supp := by rw [hsupp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            rw [hsupp_eq]
            simp [hab, OrientedDigraph.A, D.loopless]
            have ha_nn : 0 ≤ y a := hy a (Finset.mem_filter.mp ha_mem).1
            have hb_nn : 0 ≤ y b := hy b (Finset.mem_filter.mp hb_mem).1
            by_cases h1 : D.adj a b = true
            · have h2 : D.adj b a = false := D.oriented a b h1
              simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false, add_zero]
              nlinarith [sq_nonneg (y a - y b)]
            · simp only [Bool.not_eq_true] at h1
              by_cases h2 : D.adj b a = true
              · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false, zero_add]
                nlinarith [sq_nonneg (y a - y b)]
              · simp only [Bool.not_eq_true] at h2
                simp only [h1, h2, Bool.false_eq_true, ite_false, add_zero]
                positivity
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
            · rw [Finset.card_eq_zero.mp h0]; simp
            · obtain ⟨a, hsupp_eq⟩ := Finset.card_eq_one.mp h1'
              rw [hsupp_eq]; simp [OrientedDigraph.A, D.loopless]; positivity
  have hm := haux (S.filter fun i => 0 < p i).card p hp le_rfl
  have hF_eq : ∑ i ∈ S, ∑ j ∈ S, D.F i j * p i * p j =
      (∑ i ∈ S, p i) ^ 2 - (∑ i ∈ S, (p i) ^ 2) - 2 * ∑ i ∈ S, ∑ j ∈ S, D.A i j * p i * p j := by
    have ht : ∀ i j, D.F i j * p i * p j =
        p i * p j - (if i = j then (p i) ^ 2 else 0) -
        D.A i j * p i * p j - D.A j i * p i * p j := by
      intro i j; rw [D.F_eq_sub i j]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    simp_rw [ht, Finset.sum_sub_distrib]
    have hJ : ∑ i ∈ S, ∑ j ∈ S, p i * p j = (∑ i ∈ S, p i) ^ 2 := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    have hI : ∑ i ∈ S, ∑ j ∈ S, (if i = j then (p i) ^ 2 else 0) = ∑ i ∈ S, (p i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    have hAT : ∑ i ∈ S, ∑ j ∈ S, D.A j i * p i * p j = ∑ i ∈ S, ∑ j ∈ S, D.A i j * p i * p j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hJ, hI, hAT]; ring
  have hRHS : ∑ i ∈ S, p i * (p i + ∑ j ∈ S, D.F i j * p j) =
      (∑ i ∈ S, (p i) ^ 2) + ∑ i ∈ S, ∑ j ∈ S, D.F i j * p i * p j := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  linarith only [hm, hF_eq, hRHS]

/-- **T48 Theorem 3A (`54/59`) Two-Generation Selector Relay Repayment**:
At a crossing fiber `S` (`p(S) = 1`, normalized) of a triangle-free active selector fiber
with exterior rate `λ = 54/59` (`a = 5/18`), `z ≥ 0`, `c_i ≥ 0`, `0 ≤ z_row i`,
`H_i ≤ min(τ_i, v_i)`, `v_i ≥ 0`, grandchild charge `U_i ≥ f_i + ∑_{k ∈ S, k → i} v_k`,
and `(R22)` sibling bound `(2 m_i + p_i) / 3 ≤ U_i + z + λ c_i - z_i` when `m_i > 0`:
`D := ∑_S p_i (m_i + f_i / 2 - p_i / 2 + H_i - 3 U_i - 3 c_i - a z) ≤ B(z) = 1/2 - (1 - a z)_+^2 / 2`! -/
theorem relay_repayment_two_gen_54_59 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (S : Finset V) (_hS_ne : S.Nonempty)
    (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      ¬((D.adj a b = true ∨ D.adj b a = true) ∧
        (D.adj b c = true ∨ D.adj c b = true) ∧
        (D.adj a c = true ∨ D.adj c a = true)))
    (p H_val v_ch U c_ex z_row : V → ℝ) (z : ℝ)
    (hp_pos : ∀ i ∈ S, 0 < p i)
    (hp_sum : ∑ i ∈ S, p i = 1)
    (hz_nn : 0 ≤ z)
    (hz_row_nn : ∀ i ∈ S, 0 ≤ z_row i)
    (hc_nn : ∀ i ∈ S, 0 ≤ c_ex i)
    (hv_nn : ∀ i ∈ S, 0 ≤ v_ch i)
    (hH_le_tau : ∀ i ∈ S, H_val i ≤ p i / 2 + (5 / 18 : ℝ) * z_row i)
    (hH_le_v : ∀ i ∈ S, H_val i ≤ v_ch i)
    (hz_le : ∀ i ∈ S, z_row i ≤ z + (54 / 59 : ℝ) * c_ex i)
    (hR21 : ∀ i ∈ S, (∑ j ∈ S, D.F i j * p j) + (∑ k ∈ S, D.A k i * v_ch k) ≤ U i)
    (hR22 : ∀ i ∈ S, 0 < (∑ j ∈ S, D.A i j * p j) →
      (2 * (∑ j ∈ S, D.A i j * p j) + p i) / 3 ≤ U i + z + (54 / 59 : ℝ) * c_ex i - z_row i) :
    let m : V → ℝ := fun i => ∑ j ∈ S, D.A i j * p j
    let f : V → ℝ := fun i => ∑ j ∈ S, D.F i j * p j
    let a : ℝ := 5 / 18
    let Dval : ℝ := ∑ i ∈ S, p i * (m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z)
    Dval ≤ 1 / 2 - (posPart (1 - a * z)) ^ 2 / 2 := by
  intro m f a Dval
  let Bz : ℝ := 1 / 2 - (posPart (1 - a * z)) ^ 2 / 2
  have hU_ge_f : ∀ i ∈ S, f i ≤ U i := fun i hi => by
    have h1 := hR21 i hi
    have h2 : 0 ≤ ∑ k ∈ S, D.A k i * v_ch k :=
      Finset.sum_nonneg fun k hk => mul_nonneg (D.A_nonneg k i) (hv_nn k hk)
    linarith only [h1, h2]
  have h3c_ge : ∀ i ∈ S, (54 / 59 : ℝ) * c_ex i ≤ 3 * c_ex i := fun i hi => by
    nlinarith only [hc_nn i hi]
  -- Case 1: `0 ≤ z ≤ z0 = 60 / 331` — bound using `H_i ≤ τ_i` and weighted Mantel!
  by_cases hz_small : z ≤ 60 / 331
  · let Pset := S.filter fun i =>
      0 < m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z
    have hP_br_le : ∀ i ∈ Pset,
        m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z ≤
        (3 / 2 - a) * z - (p i + ∑ j ∈ Pset, D.F i j * p j) / 2 := fun i hi => by
      obtain ⟨hiS, hpos⟩ := Finset.mem_filter.mp hi
      have hm_pos : 0 < m i := by
        by_contra hle; push Not at hle
        have hm0 : m i = 0 := le_antisymm hle
          (Finset.sum_nonneg fun j hj => mul_nonneg (D.A_nonneg i j) (hp_pos j hj).le)
        have hf_nn : 0 ≤ f i := Finset.sum_nonneg fun j hj => mul_nonneg (D.F_nonneg i j) (hp_pos j hj).le
        dsimp only [a] at hpos
        have hzm : (5 / 18 : ℝ) * z_row i ≤ (5 / 18 : ℝ) * (z + (54 / 59 : ℝ) * c_ex i) :=
          mul_le_mul_of_nonneg_left (hz_le i hiS) (by norm_num)
        linarith only [hpos, hm0, hH_le_tau i hiS, hzm, hU_ge_f i hiS, hc_nn i hiS, hf_nn]
      have hf_sub : ∑ j ∈ Pset, D.F i j * p j ≤ f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ =>
          mul_nonneg (D.F_nonneg i j) (hp_pos j hj).le
      have hf_nn : 0 ≤ f i := Finset.sum_nonneg fun j hj => mul_nonneg (D.F_nonneg i j) (hp_pos j hj).le
      dsimp only [a] at *
      linarith only [hH_le_tau i hiS, hU_ge_f i hiS, hR22 i hiS hm_pos, hc_nn i hiS, hf_sub, hf_nn, hz_row_nn i hiS]
    let u : ℝ := ∑ i ∈ Pset, p i
    have hD_le_P : Dval ≤ ∑ i ∈ Pset, p i * ((3 / 2 - a) * z - (p i + ∑ j ∈ Pset, D.F i j * p j) / 2) := by
      have h1 : Dval ≤ ∑ i ∈ Pset, p i * (m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z) := by
        dsimp only [Dval]
        have hsplit : ∑ i ∈ S, p i * (m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z) =
            ∑ i ∈ Pset, p i * (m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z) +
            ∑ i ∈ S \ Pset, p i * (m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        have hrest_le : ∑ i ∈ S \ Pset, p i * (m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z) ≤ 0 :=
          Finset.sum_nonpos fun i hi => by
            have hiS := (Finset.mem_sdiff.mp hi).1
            have hnot := (Finset.mem_sdiff.mp hi).2
            have hle : m i + f i / 2 - p i / 2 + H_val i - 3 * U i - 3 * c_ex i - a * z ≤ 0 := by
              by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hiS, hgt⟩)
            exact mul_nonpos_of_nonneg_of_nonpos (hp_pos i hiS).le hle
        linarith only [hsplit, hrest_le]
      exact h1.trans (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hP_br_le i hi) (hp_pos i (Finset.mem_filter.mp hi).1).le)
    have hmantel := weighted_mantel_self_gap D Pset
      (fun x hx y hy w hw => htf x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 w (Finset.mem_filter.mp hw).1)
      p (fun i hi => (hp_pos i (Finset.mem_filter.mp hi).1).le)
    have hD_le_quad : Dval ≤ (3 / 2 - a) ^ 2 * z ^ 2 := by
      have hexp : ∑ i ∈ Pset, p i * ((3 / 2 - a) * z - (p i + ∑ j ∈ Pset, D.F i j * p j) / 2) =
          (3 / 2 - a) * z * u - (∑ i ∈ Pset, p i * (p i + ∑ j ∈ Pset, D.F i j * p j)) / 2 := by
        have ht : ∀ i, p i * ((3 / 2 - a) * z - (p i + ∑ j ∈ Pset, D.F i j * p j) / 2) =
            (3 / 2 - a) * z * p i - (p i * (p i + ∑ j ∈ Pset, D.F i j * p j)) / 2 := fun _ => by ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        rfl
      rw [hexp] at hD_le_P
      have hquad : (3 / 2 - a) * z * u - u ^ 2 / 4 ≤ (3 / 2 - a) ^ 2 * z ^ 2 := by
        nlinarith [sq_nonneg (u / 2 - (3 / 2 - a) * z)]
      linarith only [hD_le_P, hmantel, hquad]
    have hBz_low : a * z - a ^ 2 * z ^ 2 / 2 ≤ Bz := by
      dsimp only [Bz, posPart, a] at *
      rw [max_eq_right (by linarith only [hz_small, hz_nn] : 0 ≤ 1 - (5 / 18 : ℝ) * z)]
      ring_nf; exact le_rfl
    have hcmp : (3 / 2 - a) ^ 2 * z ^ 2 ≤ a * z - a ^ 2 * z ^ 2 / 2 := by
      dsimp only [a]; nlinarith only [hz_nn, hz_small]
    dsimp only [Bz] at hBz_low
    linarith only [hD_le_quad, hcmp, hBz_low]
  -- Case 2: `z > 60 / 331` — grandchild charge `(R21)` + `H_i ≤ v_i` gives `(R24)–(R25)`!
  · push Not at hz_small
    have hspend : ∑ i ∈ S, p i * (2 * ∑ k ∈ S, D.A k i * v_ch k) = ∑ i ∈ S, 2 * m i * v_ch i := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by
        dsimp only [m]; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have hD_after : Dval ≤ ∑ i ∈ S, p i * (m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
        U i - 3 * c_ex i - a * z - 3 * f i / 2) := by
      have hsum_s : ∑ i ∈ S, p i * (2 * f i + 2 * ∑ k ∈ S, D.A k i * v_ch k) ≤
          ∑ i ∈ S, p i * (2 * U i) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by linarith only [hR21 i hi]) (hp_pos i hi).le
      simp_rw [mul_add, Finset.sum_add_distrib] at hsum_s
      rw [hspend] at hsum_s
      have hRHS_eq : ∑ i ∈ S, p i * (m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
          U i - 3 * c_ex i - a * z - 3 * f i / 2) =
          Dval + (∑ i ∈ S, p i * (2 * U i) - ∑ i ∈ S, p i * (2 * f i) - ∑ i ∈ S, 2 * m i * v_ch i) := by
        dsimp only [Dval]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => by
          have hp_ne : p i ≠ 0 := (hp_pos i hi).ne'
          field_simp [hp_ne]; ring
      linarith only [hsum_s, hRHS_eq]
    let Hset : Finset V := S.filter fun i => p i ≤ 2 * m i
    let Lset : Finset V := S \ Hset
    let w : ℝ := ∑ i ∈ Hset, p i
    let t : ℝ := ∑ i ∈ Lset, p i
    have hdisj_HL : Disjoint Hset Lset := Finset.disjoint_sdiff
    have hunion_HL : Hset ∪ Lset = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hwt : w + t = 1 := by
      dsimp only [w, t]; rw [← Finset.sum_union hdisj_HL, hunion_HL, hp_sum]
    have hw_nn : 0 ≤ w := Finset.sum_nonneg fun i hi => (hp_pos i (Finset.mem_filter.mp hi).1).le
    have ht_nn : 0 ≤ t := Finset.sum_nonneg fun i hi => (hp_pos i (Finset.mem_sdiff.mp hi).1).le
    let I : ℝ := ∑ i ∈ Hset, p i * m i
    let DH : ℝ := ∑ i ∈ Hset, (p i) ^ 2
    let FH : ℝ := ∑ i ∈ Hset, p i * f i
    let FL : ℝ := ∑ i ∈ Lset, p i * f i
    have hL_term : ∀ i ∈ Lset,
        p i * (m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
          U i - 3 * c_ex i - a * z - 3 * f i / 2) ≤ -(5 / 2 : ℝ) * (p i * f i) := by
      intro i hi
      have hiS := (Finset.mem_sdiff.mp hi).1
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hlt : 2 * m i < p i := by
        by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨hiS, hge⟩)
      have hm_nn : 0 ≤ m i := Finset.sum_nonneg fun j hj => mul_nonneg (D.A_nonneg i j) (hp_pos j hj).le
      have hcoef : 0 ≤ 1 - 2 * m i / p i := by
        have := (div_le_one (hp_pos i hiS)).mpr hlt.le; linarith
      have hH_bd : H_val i - 2 * m i * v_ch i / p i ≤ (1 - 2 * m i / p i) * (p i / 2 + a * z_row i) := by
        have h1 : H_val i - 2 * m i * v_ch i / p i ≤ (1 - 2 * m i / p i) * H_val i := by
          have hmv : 2 * m i * H_val i / p i ≤ 2 * m i * v_ch i / p i :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hH_le_v i hiS) (by linarith)) (hp_pos i hiS).le
          have hdist : (1 - 2 * m i / p i) * H_val i = H_val i - 2 * m i * H_val i / p i := by ring
          linarith only [hmv, hdist]
        exact h1.trans (mul_le_mul_of_nonneg_left (hH_le_tau i hiS) hcoef)
      have hmul_le : (1 - 2 * m i / p i) * (p i / 2 + a * z_row i) ≤ p i / 2 - m i + a * z_row i := by
        have hp_ne : p i ≠ 0 := (hp_pos i hiS).ne'
        have h1 : (1 - 2 * m i / p i) * (p i / 2) = p i / 2 - m i := by field_simp [hp_ne]
        have h2 : (1 - 2 * m i / p i) * (a * z_row i) ≤ a * z_row i := by
          have hnn1 : 0 ≤ 2 * m i / p i := div_nonneg (by linarith) (hp_pos i hiS).le
          have hzr : 0 ≤ a * z_row i := mul_nonneg (by dsimp only [a]; norm_num) (hz_row_nn i hiS)
          have hprod : 0 ≤ (2 * m i / p i) * (a * z_row i) := mul_nonneg hnn1 hzr
          linarith only [hprod]
        linarith only [h1, h2]
      have hbr : m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
          U i - 3 * c_ex i - a * z - 3 * f i / 2 ≤ -(5 / 2 : ℝ) * f i := by
        dsimp only [a] at hH_bd hmul_le ⊢
        linarith only [hH_bd, hmul_le, hz_le i hiS, hU_ge_f i hiS, hc_nn i hiS]
      linarith only [mul_le_mul_of_nonneg_left hbr (hp_pos i hiS).le]
    have hD1 : Dval ≤ I - DH / 2 - a * z * w - (5 / 2 : ℝ) * (FH + FL) := by
      have hH_sum : ∑ i ∈ Hset, p i * (m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
          U i - 3 * c_ex i - a * z - 3 * f i / 2) ≤ I - DH / 2 - a * z * w - (5 / 2 : ℝ) * FH := by
        calc _ ≤ ∑ i ∈ Hset, (p i * m i - (p i) ^ 2 / 2 - a * z * p i - (5 / 2 : ℝ) * (p i * f i)) :=
              Finset.sum_le_sum fun i hi => by
                have hiS := (Finset.mem_filter.mp hi).1
                have h1 : 1 ≤ 2 * m i / p i := (one_le_div (hp_pos i hiS)).mpr (Finset.mem_filter.mp hi).2
                have hdem : H_val i - 2 * m i * v_ch i / p i ≤ 0 := by
                  have h3 : v_ch i ≤ (2 * m i / p i) * v_ch i := by nlinarith only [h1, hv_nn i hiS]
                  linarith only [hH_le_v i hiS, h3, show (2 * m i / p i) * v_ch i = 2 * m i * v_ch i / p i by ring]
                have hbr : m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
                    U i - 3 * c_ex i - a * z - 3 * f i / 2 ≤ m i - p i / 2 - a * z - (5 / 2 : ℝ) * f i := by
                  linarith only [hdem, hU_ge_f i hiS, hc_nn i hiS]
                linarith only [mul_le_mul_of_nonneg_left hbr (hp_pos i hiS).le]
          _ = I - DH / 2 - a * z * w - (5 / 2 : ℝ) * FH := by
                simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
                rfl
      have hL_sum : ∑ i ∈ Lset, p i * (m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
          U i - 3 * c_ex i - a * z - 3 * f i / 2) ≤ -(5 / 2 : ℝ) * FL := by
        calc _ ≤ ∑ i ∈ Lset, (-(5 / 2 : ℝ) * (p i * f i)) := Finset.sum_le_sum hL_term
          _ = -(5 / 2 : ℝ) * FL := (Finset.mul_sum ..).symm
      rw [← hunion_HL, Finset.sum_union hdisj_HL] at hD_after
      linarith only [hD_after, hH_sum, hL_sum]
    have hD2 : Dval ≤ I / 3 - 5 * DH / 6 + (1 - a) * z * w - (3 / 2 : ℝ) * FH - (5 / 2 : ℝ) * FL := by
      have hH_sum : ∑ i ∈ Hset, p i * (m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
          U i - 3 * c_ex i - a * z - 3 * f i / 2) ≤
          I / 3 - 5 * DH / 6 + (1 - a) * z * w - (3 / 2 : ℝ) * FH := by
        calc _ ≤ ∑ i ∈ Hset, (p i * m i / 3 - 5 * (p i) ^ 2 / 6 + (1 - a) * z * p i - (3 / 2 : ℝ) * (p i * f i)) :=
              Finset.sum_le_sum fun i hi => by
                have hiS := (Finset.mem_filter.mp hi).1
                have hge : p i ≤ 2 * m i := (Finset.mem_filter.mp hi).2
                have hm_pos : 0 < m i := by linarith only [hp_pos i hiS, hge]
                have h1 : 1 ≤ 2 * m i / p i := (one_le_div (hp_pos i hiS)).mpr hge
                have hdem : H_val i - 2 * m i * v_ch i / p i ≤ 0 := by
                  have h3 : v_ch i ≤ (2 * m i / p i) * v_ch i := by nlinarith only [h1, hv_nn i hiS]
                  linarith only [hH_le_v i hiS, h3, show (2 * m i / p i) * v_ch i = 2 * m i * v_ch i / p i by ring]
                have hbr : m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
                    U i - 3 * c_ex i - a * z - 3 * f i / 2 ≤
                    m i / 3 - 5 * p i / 6 + (1 - a) * z - (3 / 2 : ℝ) * f i := by
                  linarith only [hdem, hR22 i hiS hm_pos, h3c_ge i hiS, hz_row_nn i hiS]
                linarith only [mul_le_mul_of_nonneg_left hbr (hp_pos i hiS).le]
          _ = I / 3 - 5 * DH / 6 + (1 - a) * z * w - (3 / 2 : ℝ) * FH := by
                have ht : ∀ x, p x * m x / 3 - 5 * (p x) ^ 2 / 6 + (1 - a) * z * p x - (3 / 2 : ℝ) * (p x * f x) =
                    (1 / 3 : ℝ) * (p x * m x) - (5 / 6 : ℝ) * (p x) ^ 2 + ((1 - a) * z) * p x - (3 / 2 : ℝ) * (p x * f x) :=
                  fun _ => by ring
                simp_rw [ht]
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
                dsimp only [I, DH, w, FH]; ring
      have hL_sum : ∑ i ∈ Lset, p i * (m i - p i / 2 + H_val i - 2 * m i * v_ch i / p i -
          U i - 3 * c_ex i - a * z - 3 * f i / 2) ≤ -(5 / 2 : ℝ) * FL := by
        calc _ ≤ ∑ i ∈ Lset, (-(5 / 2 : ℝ) * (p i * f i)) := Finset.sum_le_sum hL_term
          _ = -(5 / 2 : ℝ) * FL := (Finset.mul_sum ..).symm
      rw [← hunion_HL, Finset.sum_union hdisj_HL] at hD_after
      linarith only [hD_after, hH_sum, hL_sum]
    -- Internal arc mass `Q` in `H` and crossing gap mass `R` between `H` and `L`:
    let Q : ℝ := ∑ i ∈ Hset, ∑ j ∈ Hset, D.A i j * p i * p j
    let R : ℝ := ∑ i ∈ Hset, ∑ j ∈ Lset, D.F i j * p i * p j
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (D.A_nonneg i j) (hp_pos i (Finset.mem_filter.mp hi).1).le)
        (hp_pos j (Finset.mem_filter.mp hj).1).le
    have hR_nn : 0 ≤ R := Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (D.F_nonneg i j) (hp_pos i (Finset.mem_filter.mp hi).1).le)
        (hp_pos j (Finset.mem_sdiff.mp hj).1).le
    have hFH_ge_R : R ≤ FH := by
      dsimp only [R, FH, f]
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mul_sum]
      calc ∑ j ∈ Lset, D.F i j * p i * p j
          = ∑ j ∈ Lset, p i * (D.F i j * p j) := Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j ∈ S, p i * (D.F i j * p j) := Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset fun j hj _ => mul_nonneg (hp_pos i (Finset.mem_filter.mp hi).1).le
              (mul_nonneg (D.F_nonneg i j) (hp_pos j hj).le)
    have hFL_ge_R : R ≤ FL := by
      dsimp only [R, FL, f]; rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro j hj
      rw [Finset.mul_sum]
      calc ∑ i ∈ Hset, D.F i j * p i * p j
          = ∑ i ∈ Hset, p j * (D.F j i * p i) := Finset.sum_congr rfl fun i _ => by rw [D.F_symm i j]; ring
        _ ≤ ∑ i ∈ S, p j * (D.F j i * p i) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun i hi _ => mul_nonneg (hp_pos j (Finset.mem_sdiff.mp hj).1).le
              (mul_nonneg (D.F_nonneg j i) (hp_pos i hi).le)
    have hI_le : I ≤ Q + w * t - R := by
      dsimp only [I, Q, R, m]
      have hsplit : ∑ i ∈ Hset, p i * ∑ j ∈ S, D.A i j * p j =
          (∑ i ∈ Hset, ∑ j ∈ Hset, D.A i j * p i * p j) +
          (∑ i ∈ Hset, ∑ j ∈ Lset, D.A i j * p i * p j) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, ← hunion_HL, Finset.sum_union hdisj_HL]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
      have hcross : ∑ i ∈ Hset, ∑ j ∈ Lset, D.A i j * p i * p j +
          ∑ i ∈ Hset, ∑ j ∈ Lset, D.F i j * p i * p j ≤ w * t := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i ∈ Hset, (∑ j ∈ Lset, D.A i j * p i * p j + ∑ j ∈ Lset, D.F i j * p i * p j)
            = ∑ i ∈ Hset, ∑ j ∈ Lset, (D.A i j + D.F i j) * p i * p j :=
                Finset.sum_congr rfl fun i _ => by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i ∈ Hset, ∑ j ∈ Lset, p i * p j :=
                Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
                  have hne : i ≠ j := fun e => Finset.disjoint_left.mp hdisj_HL hi (e ▸ hj)
                  have hAF : D.A i j + D.F i j ≤ 1 := by
                    rw [D.F_eq_sub i j]; simp only [hne, ite_false]; linarith [D.A_nonneg j i]
                  have hpp : 0 ≤ p i * p j := mul_nonneg (hp_pos i (Finset.mem_filter.mp hi).1).le
                    (hp_pos j (Finset.mem_sdiff.mp hj).1).le
                  nlinarith only [hAF, hpp]
          _ = w * t := by
                dsimp only [w, t]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      linarith only [hsplit, hcross]
    have hDH_eq : DH = w ^ 2 - 2 * Q - FH + R := by
      have hFH_int : FH - R = ∑ i ∈ Hset, ∑ j ∈ Hset, D.F i j * p i * p j := by
        dsimp only [FH, R, f]
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, ← hunion_HL, Finset.sum_union hdisj_HL]
        have h1 : ∑ j ∈ Hset, p i * (D.F i j * p j) = ∑ j ∈ Hset, D.F i j * p i * p j :=
          Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j ∈ Lset, p i * (D.F i j * p j) = ∑ j ∈ Lset, D.F i j * p i * p j :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2]; ring
      have hF_HH : ∑ i ∈ Hset, ∑ j ∈ Hset, D.F i j * p i * p j = w ^ 2 - DH - 2 * Q := by
        have ht : ∀ i j, D.F i j * p i * p j =
            p i * p j - (if i = j then (p i) ^ 2 else 0) -
            D.A i j * p i * p j - D.A j i * p i * p j := by
          intro i j; rw [D.F_eq_sub i j]
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]; ring
        simp_rw [ht, Finset.sum_sub_distrib]
        have hJ : ∑ i ∈ Hset, ∑ j ∈ Hset, p i * p j = w ^ 2 := by
          dsimp only [w]; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        have hI' : ∑ i ∈ Hset, ∑ j ∈ Hset, (if i = j then (p i) ^ 2 else 0) = DH :=
          Finset.sum_congr rfl fun i hi => by simp [hi]
        have hAT : ∑ i ∈ Hset, ∑ j ∈ Hset, D.A j i * p i * p j = Q := by
          dsimp only [Q]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hJ, hI', hAT]; dsimp only [Q]; ring
      linarith only [hFH_int, hF_HH]
    have hQ_le : Q ≤ w ^ 2 / 4 := by
      have hm := weighted_mantel_self_gap D Hset
        (fun x hx y hy w hw => htf x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 w (Finset.mem_filter.mp hw).1)
        p (fun i hi => (hp_pos i (Finset.mem_filter.mp hi).1).le)
      have hFH_int : ∑ i ∈ Hset, p i * (p i + ∑ j ∈ Hset, D.F i j * p j) = DH + (FH - R) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ i ∈ Hset, p i * p i = DH := Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i ∈ Hset, p i * ∑ j ∈ Hset, D.F i j * p j = FH - R := by
          dsimp only [FH, R, f]; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, ← hunion_HL, Finset.sum_union hdisj_HL]
          have hL' : p i * ∑ j ∈ Lset, D.F i j * p j = ∑ j ∈ Lset, D.F i j * p i * p j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          have hH' : p i * ∑ j ∈ Hset, D.F i j * p j = ∑ j ∈ Hset, D.F i j * p i * p j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [mul_add, hL', hH']; ring
        rw [h1, h2]
      linarith only [hm, hFH_int, hDH_eq]
    have hwR_ge_tQ : t * Q ≤ w * R := by
      -- For every `l ∈ Lset` and every arc `i → j` in `Hset`, triangle-freeness forbids `l`
      -- being adjacent to both `i` and `j`, so `F_{il} + F_{jl} ≥ 1`!
      have hper_l_sharp : ∀ l ∈ Lset, Q ≤ w * ∑ i ∈ Hset, D.F i l * p i := fun l hl => by
        have hlS := (Finset.mem_sdiff.mp hl).1
        have hsum2 : 2 * Q = ∑ i ∈ Hset, ∑ j ∈ Hset, (D.A i j + D.A j i) * p i * p j := by
          have hsym : ∑ i ∈ Hset, ∑ j ∈ Hset, D.A j i * p i * p j = Q := by
            dsimp only [Q]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          calc 2 * Q = Q + Q := by ring
            _ = Q + ∑ i ∈ Hset, ∑ j ∈ Hset, D.A j i * p i * p j := by rw [hsym]
            _ = ∑ i ∈ Hset, ∑ j ∈ Hset, (D.A i j + D.A j i) * p i * p j := by
                  dsimp only [Q]; rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun i _ => by
                    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        have h2Q_le : 2 * Q ≤ 2 * w * ∑ i ∈ Hset, D.F i l * p i := by
          rw [hsum2]
          calc ∑ i ∈ Hset, ∑ j ∈ Hset, (D.A i j + D.A j i) * p i * p j
              ≤ ∑ i ∈ Hset, ∑ j ∈ Hset, p i * p j * (D.F i l + D.F j l) :=
                Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
                  have hiS := (Finset.mem_filter.mp hi).1
                  have hjS := (Finset.mem_filter.mp hj).1
                  have hpp : 0 ≤ p i * p j := mul_nonneg (hp_pos i hiS).le (hp_pos j hjS).le
                  by_cases hadj : D.adj i j = true ∨ D.adj j i = true
                  · have hil_ne : i ≠ l := fun e => Finset.disjoint_left.mp hdisj_HL hi (e ▸ hl)
                    have hjl_ne : j ≠ l := fun e => Finset.disjoint_left.mp hdisj_HL hj (e ▸ hl)
                    have hno_both : ¬((D.adj i l = true ∨ D.adj l i = true) ∧
                        (D.adj j l = true ∨ D.adj l j = true)) := fun ⟨h1, h2⟩ =>
                      htf i hiS j hjS l hlS ⟨hadj, h2, h1⟩
                    have hF1 : 1 ≤ D.F i l + D.F j l := by
                      by_cases h1 : D.adj i l = true ∨ D.adj l i = true
                      · have h2 : ¬(D.adj j l = true ∨ D.adj l j = true) := fun h2 => hno_both ⟨h1, h2⟩
                        push Not at h2; simp only [Bool.not_eq_true] at h2
                        have : D.F j l = 1 := by simp [OrientedDigraph.F, hjl_ne, h2.1, h2.2]
                        linarith [D.F_nonneg i l]
                      · push Not at h1; simp only [Bool.not_eq_true] at h1
                        have : D.F i l = 1 := by simp [OrientedDigraph.F, hil_ne, h1.1, h1.2]
                        linarith [D.F_nonneg j l]
                    have hori : D.A i j + D.A j i ≤ 1 := by
                      simp only [OrientedDigraph.A]
                      rcases hadj with h1 | h2
                      · simp [h1, D.oriented i j h1]
                      · simp [h2, D.oriented j i h2]
                    nlinarith only [hF1, hori, hpp]
                  · push Not at hadj; simp only [Bool.not_eq_true] at hadj
                    simp only [OrientedDigraph.A, hadj.1, hadj.2, Bool.false_eq_true, ite_false,
                      add_zero, zero_mul]
                    exact mul_nonneg hpp (add_nonneg (D.F_nonneg i l) (D.F_nonneg j l))
            _ = 2 * w * ∑ i ∈ Hset, D.F i l * p i := by
                have ht : ∀ i j, p i * p j * (D.F i l + D.F j l) =
                    (D.F i l * p i) * p j + p i * (D.F j l * p j) := fun _ _ => by ring
                simp_rw [ht, Finset.sum_add_distrib]
                have h1 : ∑ i ∈ Hset, ∑ j ∈ Hset, (D.F i l * p i) * p j =
                    w * ∑ i ∈ Hset, D.F i l * p i := by
                  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
                have h2 : ∑ i ∈ Hset, ∑ j ∈ Hset, p i * (D.F j l * p j) =
                    w * ∑ i ∈ Hset, D.F i l * p i := by
                  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
                rw [h1, h2]; ring
        linarith only [h2Q_le]
      have hsum : ∑ l ∈ Lset, p l * Q ≤ ∑ l ∈ Lset, p l * (w * ∑ i ∈ Hset, D.F i l * p i) :=
        Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (hper_l_sharp l hl) (hp_pos l (Finset.mem_sdiff.mp hl).1).le
      have hL : ∑ l ∈ Lset, p l * Q = t * Q := (Finset.sum_mul ..).symm
      have hR : ∑ l ∈ Lset, p l * (w * ∑ i ∈ Hset, D.F i l * p i) = w * R := by
        dsimp only [R]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_left_comm (p l) w, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      linarith only [hsum, hL, hR]
    -- Now combine `(R24)` → `(R25)`!
    have hD1' : Dval ≤ w * t - w ^ 2 / 2 - a * z * w + 2 * Q - 6 * R := by
      linarith only [hD1, hI_le, hDH_eq, hFH_ge_R, hFL_ge_R]
    have hD2' : Dval ≤ w * t / 3 - 5 * w ^ 2 / 6 + (1 - a) * z * w + 2 * Q - 13 * R / 3 := by
      linarith only [hD2, hI_le, hDH_eq, hFH_ge_R, hFL_ge_R]
    have hD_R25_a : Dval ≤ (posPart (1 - a * z)) ^ 2 / 6 := by
      have hcorr : 2 * Q - 6 * R ≤ 0 ∨ Dval ≤ 0 := by
        by_cases hw23 : 2 / 3 ≤ w
        · have hpos : 0 < w := by linarith only [hw23]
          by_cases hcmp : w ≤ 3 * t
          · exact Or.inl (by
              have h1 : w * (2 * Q - 6 * R) ≤ 0 := by nlinarith only [hwR_ge_tQ, hQ_nn, hcmp]
              nlinarith only [h1, hpos])
          · push Not at hcmp
            have h1 : w * (w * t - w ^ 2 / 2 - a * z * w + 2 * Q - 6 * R) ≤
                w ^ 2 * (-t / 2 - a * z) := by
              have hq_mul := mul_le_mul_of_nonneg_left hQ_le (by linarith only [hcmp] : 0 ≤ 2 * w - 6 * t)
              nlinarith only [hwR_ge_tQ, hq_mul]
            have hneg : w ^ 2 * (-t / 2 - a * z) ≤ 0 := by
              apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w)
              dsimp only [a]; linarith only [ht_nn, hz_nn]
            exact Or.inr (by nlinarith only [hD1', h1, hneg, hpos])
        · push Not at hw23
          have hcmp : w ≤ 3 * t := by linarith only [hw23, hwt]
          by_cases hw0 : w = 0
          · have hQ0 : Q = 0 := le_antisymm (by rw [hw0] at hQ_le; norm_num at hQ_le; exact hQ_le) hQ_nn
            exact Or.inl (by linarith only [hQ0, hR_nn])
          · have hpos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
            have h1 : w * (2 * Q - 6 * R) ≤ 0 := by nlinarith only [hwR_ge_tQ, hQ_nn, hcmp]
            exact Or.inl (by nlinarith only [h1, hpos])
      by_cases hDle0 : Dval ≤ 0
      · exact hDle0.trans (by positivity)
      · have hc0 : 2 * Q - 6 * R ≤ 0 := hcorr.resolve_right hDle0
        have hmain : Dval ≤ (1 - a * z) * w - (3 / 2 : ℝ) * w ^ 2 := by
          have : w * t - w ^ 2 / 2 - a * z * w = (1 - a * z) * w - (3 / 2 : ℝ) * w ^ 2 := by
            rw [show t = 1 - w by linarith only [hwt]]; ring
          linarith only [hD1', hc0, this]
        by_cases hpos_az : 0 ≤ 1 - a * z
        · unfold posPart; rw [max_eq_right hpos_az]
          nlinarith only [hmain, sq_nonneg (w - (1 - a * z) / 3)]
        · push Not at hpos_az
          have h1 : (1 - a * z) * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpos_az.le hw_nn
          have h2 : 0 ≤ (3 / 2 : ℝ) * w ^ 2 := by positivity
          have h3 : (1 - a * z) * w - (3 / 2 : ℝ) * w ^ 2 ≤ 0 := sub_nonpos.mpr (h1.trans h2)
          exact absurd (hmain.trans h3) hDle0
    by_cases haz_ge : 1 / 4 ≤ a * z
    · -- First bound `(1 - a z)_+^2 / 6 ≤ B(z)`!
      have hcmp : (posPart (1 - a * z)) ^ 2 / 6 ≤ Bz := by
        dsimp only [Bz, posPart]
        by_cases h1 : 1 - a * z ≤ 0
        · rw [max_eq_left h1]; norm_num
        · push Not at h1; rw [max_eq_right h1.le]
          have hfac : (a * z - (a * z) ^ 2 / 2) - (1 - a * z) ^ 2 / 6 =
              (3 - 4 * (1 - a * z) ^ 2) / 6 := by ring
          have hsq : (1 - a * z) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
            have h0 : 0 ≤ 1 - a * z := h1.le
            have hub : 1 - a * z ≤ 3 / 4 := by linarith only [haz_ge]
            exact sq_le_sq' (le_trans (by norm_num) h0) hub
          linarith only [hfac, hsq]
      exact hD_R25_a.trans hcmp
    · push Not at haz_ge
      -- Second bound `(3 / 14) * (1 / 3 + (1 - a) * z)^2 ≤ B(z)` on `[60/331, 1/(4a)]`!
      have hD_R25_b : Dval ≤ (3 / 14 : ℝ) * (1 / 3 + (1 - a) * z) ^ 2 := by
        by_cases hw23 : 2 / 3 ≤ w
        · -- Already `Dval ≤ 0` if `w > 3 t`, and wait: `w ≥ 2/3` gives `wt - w^2/2 - azw + 2Q - 6R ≤ 0`!
          have hpos : 0 < w := by linarith only [hw23]
          have hwt_sub : w * t - w ^ 2 / 2 - a * z * w = w * (1 - 3 * w / 2 - a * z) := by
            rw [show t = 1 - w by linarith only [hwt]]; ring
          have hle_neg : w * t - w ^ 2 / 2 - a * z * w ≤ 0 := by
            rw [hwt_sub]; apply mul_nonpos_of_nonneg_of_nonpos hpos.le
            dsimp only [a]; linarith only [hw23, hz_nn]
          have hcorr_le : w * (2 * Q - 6 * R) ≤ 0 ∨ w * Dval ≤ 0 := by
            by_cases hcmp : w ≤ 3 * t
            · exact Or.inl (by nlinarith only [hwR_ge_tQ, hQ_nn, hcmp])
            · push Not at hcmp
              have h1 : w * (w * t - w ^ 2 / 2 - a * z * w + 2 * Q - 6 * R) ≤
                  w ^ 2 * (-t / 2 - a * z) := by
                have := mul_le_mul_of_nonneg_left hQ_le (by linarith only [hcmp] : 0 ≤ 2 * w - 6 * t)
                nlinarith only [hwR_ge_tQ, this]
              have hneg : w ^ 2 * (-t / 2 - a * z) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) (by dsimp only [a]; linarith only [ht_nn, hz_nn])
              exact Or.inr (by nlinarith only [hD1', h1, hneg, hpos])
          have hDle0 : Dval ≤ 0 := by
            rcases hcorr_le with h1 | h2
            · nlinarith only [hD1', hle_neg, h1, hpos]
            · nlinarith only [h2, hpos]
          exact hDle0.trans (by positivity)
        · push Not at hw23
          have hcorr2 : 2 * Q - 13 * R / 3 ≤ 0 := by
            by_cases hw0 : w = 0
            · have hQ0 : Q = 0 := le_antisymm (by rw [hw0] at hQ_le; norm_num at hQ_le; exact hQ_le) hQ_nn
              linarith only [hQ0, hR_nn]
            · have hpos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
              have hcmp : 2 * w ≤ 13 * t / 3 := by linarith only [hw23, hwt]
              have h1 : w * (2 * Q - 13 * R / 3) ≤ 0 := by nlinarith only [hwR_ge_tQ, hQ_nn, hcmp]
              nlinarith only [h1, hpos]
          have hmain2 : Dval ≤ (1 / 3 + (1 - a) * z) * w - (7 / 6 : ℝ) * w ^ 2 := by
            have : w * t / 3 - 5 * w ^ 2 / 6 + (1 - a) * z * w =
                (1 / 3 + (1 - a) * z) * w - (7 / 6 : ℝ) * w ^ 2 := by
              rw [show t = 1 - w by linarith only [hwt]]; ring
            linarith only [hD2', hcorr2, this]
          nlinarith only [hmain2, sq_nonneg (w - (3 / 7) * (1 / 3 + (1 - a) * z))]
      -- Convex quadratic `(3/14)(1/3 + (1-a)z)^2 - B(z) ≤ 0` on `[60/331, 1/(4a)]`!
      have hBz_eq : Bz = a * z - a ^ 2 * z ^ 2 / 2 := by
        have hpos1 : 0 ≤ 1 - a * z := sub_nonneg.mpr (le_trans haz_ge.le (by norm_num))
        dsimp only [Bz, posPart]; rw [max_eq_right hpos1]; ring
      have hz_hi : z ≤ 9 / 10 := by dsimp only [a] at haz_ge; linarith only [haz_ge]
      have hconv : (3 / 14 : ℝ) * (1 / 3 + (1 - a) * z) ^ 2 - (a * z - a ^ 2 * z ^ 2 / 2) ≤ 0 := by
        dsimp only [a]
        -- Check endpoints `z_L = 60/331`, `z_R = 9/10` — convex quadratic in `z`!
        let fz : ℝ → ℝ := fun x => (3 / 14 : ℝ) * (1 / 3 + (1 - 5 / 18) * x) ^ 2 - ((5 / 18) * x - (5 / 18) ^ 2 * x ^ 2 / 2)
        have hL_neg : fz (60 / 331) ≤ 0 := by dsimp only [fz]; norm_num
        have hR_neg : fz (9 / 10) ≤ 0 := by dsimp only [fz]; norm_num
        have hcoef_pos : 0 ≤ (3 / 14 : ℝ) * (1 - 5 / 18) ^ 2 + (5 / 18) ^ 2 / 2 := by norm_num
        -- Any convex quadratic `A x^2 + B x + C` satisfies `f(z) ≤ 0` on `[z_L, z_R]`!
        have hseg : fz z ≤ 0 := by
          have hwt_pos : 0 ≤ (z - 60 / 331) * (9 / 10 - z) :=
            mul_nonneg (by linarith only [hz_small]) (by linarith only [hz_hi])
          have hident : ((9 / 10 : ℝ) - 60 / 331) * fz z =
              (9 / 10 - z) * fz (60 / 331) + (z - 60 / 331) * fz (9 / 10) -
              ((9 / 10 : ℝ) - 60 / 331) * ((3 / 14 : ℝ) * (1 - 5 / 18) ^ 2 + (5 / 18) ^ 2 / 2) *
                (z - 60 / 331) * (9 / 10 - z) := by
            dsimp only [fz]; ring
          have ht1 : (9 / 10 - z) * fz (60 / 331) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hz_hi]) hL_neg
          have ht2 : (z - 60 / 331) * fz (9 / 10) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hz_small]) hR_neg
          have ht3 : 0 ≤ ((9 / 10 : ℝ) - 60 / 331) * ((3 / 14 : ℝ) * (1 - 5 / 18) ^ 2 + (5 / 18) ^ 2 / 2) *
              (z - 60 / 331) * (9 / 10 - z) := by
            nlinarith only [hwt_pos, hcoef_pos]
          linarith only [hident, ht1, ht2, ht3]
        exact hseg
      dsimp only [Bz] at hBz_eq
      linarith only [hD_R25_b, hBz_eq, hconv]

