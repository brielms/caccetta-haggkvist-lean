import Mathlib

/-!
# DATG Module 13: Stochastic Shipments, Overlapping Radius-1, Walks, Conditioning & Paired Laws

Formalizes the core universal theorems from:
- `research/dag_ch/dag_turn25_trackA.md` (Turn 25 Track A)
- `research/dag_ch/dag_turn27_trackA.md` (Turn 27 Track A)

Self-contained (`import Mathlib`), 0 `sorry`, 0 `native_decide`, 0 `admit`,
axioms strictly within `[propext, Classical.choice, Quot.sound]`.

## Contents
1. `DATG.Turn25_27.stochastic_shipment_implies_radius_r` & `holding_shipment_sufficient`
2. `DATG.Turn25_27.overlapping_terminal_capacity_radius_one_q3_q4`
3. `DATG.Turn25_27.overlapping_terminal_unused_pairs_radius_one_q3_q4`
4. `DATG.Turn25_27.four_selected_exits_radius_one_q3` (Turn 27 Thm 1)
5. `DATG.Turn25_27.five_cycle_out_radius_one_q4` (Turn 27 Thm 2)
6. `DATG.Turn25_27.equal_length_walks_radius_h` (Turn 27 Thm 8 all-`q`)
7. `DATG.Turn25_27.no_two_three_shortcut_q4` (Turn 27 Thm 8 at `q = 4`)
8. `DATG.Turn25_27.terminal_subgraph_price_q3` (Turn 25 Thm 2)
9. `DATG.Turn25_27.two_price_bare_cert` (Turn 25 `(5)`)
10. `DATG.Turn25_27.two_column_pairing_identity`
11. `DATG.Turn25_27.one_round_packing_elimination_and_dual` (Turn 27 Thm 3)
12. `DATG.Turn25_27.false_stall_two_coordinate_obstruction` (Turn 27 Thm 4)
13. `DATG.Turn25_27.fractional_box_arc_filling_mono`
14. `DATG.Turn25_27.fractional_box_linear_filter` (Turn 25 Thm 5)
15. `DATG.Turn25_27.joint_two_orientation_arc_variance_laws` (Turn 25 Thm 6)
16. `DATG.Turn25_27.k4_free_paired_law_max_weight_gt_one_eighth`
17. `DATG.Turn25_27.sink_price_paired_law_certificate` (Turn 27 Thm 7)
-/

open scoped BigOperators
open Finset

namespace DATG.Turn25_27

/-! ## Section 0: Core Definitions -/

/-- A finite simple loopless oriented digraph on vertex type `V`. -/
structure OrientedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → Prop
  decAdj : DecidableRel adj
  loopless : ∀ u, ¬ adj u u
  oriented : ∀ u v, adj u v → ¬ adj v u

attribute [instance] OrientedDigraph.decAdj

namespace OrientedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedDigraph V)

/-- Out-neighborhood `O_i`. -/
def out (i : V) : Finset V := Finset.univ.filter (D.adj i)

/-- In-neighborhood `I_i`. -/
def inn (i : V) : Finset V := Finset.univ.filter (fun j => D.adj j i)

/-- Gap (non-adjacent distinct) neighborhood `F_i`. -/
def gapSet (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ D.adj i j ∧ ¬ D.adj j i)

@[simp] lemma mem_out {i j : V} : j ∈ D.out i ↔ D.adj i j := by simp [out]
@[simp] lemma mem_inn {i j : V} : j ∈ D.inn i ↔ D.adj j i := by simp [inn]
@[simp] lemma mem_gapSet {i j : V} :
    j ∈ D.gapSet i ↔ j ≠ i ∧ ¬ D.adj i j ∧ ¬ D.adj j i := by simp [gapSet]

lemma mem_out_mp {D : OrientedDigraph V} {i j : V} (h : j ∈ D.out i) : D.adj i j := D.mem_out.mp h
lemma mem_out_mpr {D : OrientedDigraph V} {i j : V} (h : D.adj i j) : j ∈ D.out i := D.mem_out.mpr h
lemma mem_inn_mp {D : OrientedDigraph V} {i j : V} (h : j ∈ D.inn i) : D.adj j i := D.mem_inn.mp h
lemma mem_inn_mpr {D : OrientedDigraph V} {i j : V} (h : D.adj j i) : j ∈ D.inn i := D.mem_inn.mpr h
lemma mem_gapSet_mp {D : OrientedDigraph V} {i j : V} (h : j ∈ D.gapSet i) :
    j ≠ i ∧ ¬ D.adj i j ∧ ¬ D.adj j i := D.mem_gapSet.mp h
lemma mem_gapSet_mpr {D : OrientedDigraph V} {i j : V}
    (h : j ≠ i ∧ ¬ D.adj i j ∧ ¬ D.adj j i) : j ∈ D.gapSet i := D.mem_gapSet.mpr h

lemma gapSet_symm {i j : V} : j ∈ D.gapSet i ↔ i ∈ D.gapSet j := by
  simp only [mem_gapSet]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, h3, h2⟩

lemma not_mem_out_self (i : V) : i ∉ D.out i := by simp [D.loopless]
lemma not_mem_gapSet_self (i : V) : i ∉ D.gapSet i := by simp

lemma out_disjoint_inn (i : V) : Disjoint (D.out i) (D.inn i) :=
  Finset.disjoint_left.mpr fun j h1 h2 => D.oriented i j (by simpa using h1) (by simpa using h2)

lemma out_disjoint_gapSet (i : V) : Disjoint (D.out i) (D.gapSet i) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => (D.mem_gapSet.mp h2).2.1 (D.mem_out.mp h1)

lemma inn_disjoint_gapSet (i : V) : Disjoint (D.inn i) (D.gapSet i) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => (D.mem_gapSet.mp h2).2.2 (D.mem_inn.mp h1)

/-- Directed walk of exact length `k` from `u` to `v`. -/
inductive WalkLen : ℕ → V → V → Prop where
  | zero (u : V) : WalkLen 0 u u
  | step {k : ℕ} {u w v : V} : D.adj u w → WalkLen k w v → WalkLen (k + 1) u v

/-- `v` is reachable from `u` in at most `r` steps (allowing `u = v`). -/
def ReachWithin (r : ℕ) (u v : V) : Prop := ∃ k ≤ r, D.WalkLen k u v

lemma reachWithin_self (r : ℕ) (u : V) : D.ReachWithin r u u :=
  ⟨0, Nat.zero_le r, WalkLen.zero u⟩

lemma reachWithin_of_adj {r : ℕ} (hr : 1 ≤ r) {u v : V} (h : D.adj u v) :
    D.ReachWithin r u v :=
  ⟨1, hr, WalkLen.step h (WalkLen.zero v)⟩

lemma walkLen_trans {a b : ℕ} {u w v : V}
    (h1 : D.WalkLen a u w) (h2 : D.WalkLen b w v) : D.WalkLen (a + b) u v := by
  induction h1 with
  | zero _ => simpa using h2
  | step hadj _ ih =>
    rw [Nat.succ_add]
    exact WalkLen.step hadj (ih h2)

lemma walkLen_step_right {k : ℕ} {u w v : V}
    (h1 : D.WalkLen k u w) (h2 : D.adj w v) : D.WalkLen (k + 1) u v := by
  simpa using D.walkLen_trans h1 (WalkLen.step h2 (WalkLen.zero v))

lemma walkLen_of_iter {σ : V → V} (hσ : ∀ i, D.adj i (σ i)) (s : ℕ) (u : V) :
    D.WalkLen s u (σ^[s] u) := by
  induction s generalizing u with
  | zero => exact WalkLen.zero u
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact WalkLen.step (hσ u) (ih (σ u))

/-- Outgoing sum `(A x)_i`. -/
def outSum (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.out i, x j

/-- Incoming sum `(Aᵀ x)_i`. -/
def inSum (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.inn i, x j

/-- Gap sum `(F x)_i`. -/
def gapSum (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.gapSet i, x j

/-- Adjacency indicator `A_{ij} ∈ {0, 1}`. -/
def adjInd (i j : V) : ℝ := if D.adj i j then 1 else 0

/-- Gap indicator `F_{ij} ∈ {0, 1}`. -/
def gapInd (i j : V) : ℝ := if j ∈ D.gapSet i then 1 else 0

lemma outSum_eq_sum_adjInd (x : V → ℝ) (i : V) :
    D.outSum x i = ∑ j : V, D.adjInd i j * x j := by
  dsimp only [outSum, out, adjInd]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma inSum_eq_sum_adjInd (x : V → ℝ) (i : V) :
    D.inSum x i = ∑ j : V, D.adjInd j i * x j := by
  dsimp only [inSum, inn, adjInd]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma gapSum_eq_sum_gapInd (x : V → ℝ) (i : V) :
    D.gapSum x i = ∑ j : V, D.gapInd i j * x j := by
  dsimp only [gapSum, gapSet, gapInd]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> ring

lemma gapInd_symm (i j : V) : D.gapInd i j = D.gapInd j i := by
  dsimp only [gapInd]; simp [D.gapSet_symm]

lemma partition_sum (x : V → ℝ) (i : V) :
    x i + D.outSum x i + D.inSum x i + D.gapSum x i = ∑ j : V, x j := by
  have h1 : ∀ j : V, (if j = i then x j else 0) +
      (if D.adj i j then x j else 0) +
      (if D.adj j i then x j else 0) +
      (if j ∈ D.gapSet i then x j else 0) = x j := fun j => by
    simp only [mem_gapSet]
    by_cases hji : j = i
    · subst hji; simp [D.loopless]
    · by_cases ho : D.adj i j
      · have hi : ¬ D.adj j i := fun h => D.oriented i j ho h
        simp [hji, ho, hi]
      · by_cases hi : D.adj j i <;> simp [hji, ho, hi]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ => h1 j
  simp only [Finset.sum_add_distrib] at hs
  rw [← Finset.sum_filter (p := (· = i)), Finset.filter_eq' Finset.univ i] at hs
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_singleton] at hs
  rw [← Finset.sum_filter (p := D.adj i), ← Finset.sum_filter (p := fun j => D.adj j i),
      ← Finset.sum_filter (p := fun j => j ∈ D.gapSet i)] at hs
  simpa [outSum, out, inSum, inn, gapSum, gapSet] using hs

lemma sum_mul_outSum_eq_sum_mul_inSum (x y : V → ℝ) :
    ∑ i : V, y i * D.outSum x i = ∑ j : V, x j * D.inSum y j := by
  simp_rw [outSum_eq_sum_adjInd, inSum_eq_sum_adjInd, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma sum_mul_gapSum_symm (x y : V → ℝ) :
    ∑ i : V, y i * D.gapSum x i = ∑ j : V, x j * D.gapSum y j := by
  simp_rw [gapSum_eq_sum_gapInd, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [D.gapInd_symm]; ring

lemma pair_partition (x : V → ℝ) :
    (∑ i : V, (x i) ^ 2) + 2 * (∑ i : V, x i * D.outSum x i) +
      (∑ i : V, x i * D.gapSum x i) = (∑ i : V, x i) ^ 2 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ =>
    congrArg (x i * ·) (D.partition_sum x i)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h
  have hio : ∑ i : V, x i * D.inSum x i = ∑ i : V, x i * D.outSum x i :=
    (D.sum_mul_outSum_eq_sum_mul_inSum x x).symm
  have hsq : ∑ i : V, x i * x i = ∑ i : V, (x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hio, hsq] at h
  rw [sq]; linarith

/-- Half unordered gap mass `T(H) = (1/2) x_Hᵀ F[H, H] x_H`. -/
noncomputable def Tset (H : Finset V) (x : V → ℝ) : ℝ :=
  (∑ i ∈ H, ∑ j ∈ D.gapSet i ∩ H, x i * x j) / 2

/-- Half total unordered gap mass `T(V) = (1/2) xᵀ F x`. -/
noncomputable def Tform (x : V → ℝ) : ℝ := (∑ i : V, x i * D.gapSum x i) / 2

/-- Directed energy `E(V) = xᵀ A x`. -/
def Eform (x : V → ℝ) : ℝ := ∑ i : V, x i * D.outSum x i

lemma Tset_univ (x : V → ℝ) : D.Tset Finset.univ x = D.Tform x := by
  dsimp only [Tset, Tform, gapSum]; congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [Finset.mul_sum]

lemma Tset_nonneg (H : Finset V) {x : V → ℝ} (hx : ∀ i ∈ H, 0 ≤ x i) : 0 ≤ D.Tset H x := by
  dsimp only [Tset]; apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
    mul_nonneg (hx i hi) (hx j (Finset.mem_inter.mp hj).2)

lemma Tform_nonneg {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ D.Tform x := by
  rw [← D.Tset_univ]; exact D.Tset_nonneg Finset.univ fun i _ => hx i

lemma Tform_eq_K_sub_E (x : V → ℝ) :
    D.Tform x = ((∑ i : V, x i) ^ 2 - ∑ i : V, (x i) ^ 2) / 2 - D.Eform x := by
  have hp := D.pair_partition x
  dsimp only [Tform, Eform]; linarith

end OrientedDigraph

/-- Directed girth strictly greater than `q`: no closed walk of length `1 ≤ k ≤ q`. -/
def QFree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ u : V, ¬ D.WalkLen k u u

lemma qfree_no_triangle {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D : OrientedDigraph V}
    (hQF : QFree q D) (hq : 3 ≤ q) {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) : False :=
  hQF 3 (by omega) hq a (OrientedDigraph.WalkLen.step hab
    (OrientedDigraph.WalkLen.step hbc (OrientedDigraph.WalkLen.step hca (OrientedDigraph.WalkLen.zero a))))

lemma qfree_no_four_cycle {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D : OrientedDigraph V}
    (hQF : QFree q D) (hq : 4 ≤ q) {a b c d : V}
    (h1 : D.adj a b) (h2 : D.adj b c) (h3 : D.adj c d) (h4 : D.adj d a) : False :=
  hQF 4 (by omega) hq a (OrientedDigraph.WalkLen.step h1
    (OrientedDigraph.WalkLen.step h2 (OrientedDigraph.WalkLen.step h3
      (OrientedDigraph.WalkLen.step h4 (OrientedDigraph.WalkLen.zero a)))))

lemma qfree_exit_in_gapSet {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D : OrientedDigraph V}
    (hQF : QFree q D) (hq : 3 ≤ q) {i j k : V}
    (hij : D.adj i j) (hjk : D.adj j k) (hn : ¬ D.adj i k) : k ∈ D.gapSet i := by
  rw [D.mem_gapSet]
  refine ⟨fun heq => ?_, hn, fun hki => qfree_no_triangle hQF hq hij hjk hki⟩
  subst heq; exact D.oriented k j hij hjk

/-- Threshold functional `V_D(x; b) = ∑ (max(0, b - q (Ax)_i))^2 + (q / (q - 2)) xᵀ F x`. -/
noncomputable def thresholdV {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) +
    ((q : ℝ) / ((q : ℝ) - 2)) * (∑ i : V, x i * D.gapSum x i)

/-- Covering QP functional `Q_D(z) = ∑ z_i^2 + (q / (q - 2)) zᵀ F z`. -/
noncomputable def coveringQ {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : OrientedDigraph V) (z : V → ℝ) : ℝ :=
  (∑ i : V, (z i) ^ 2) + ((q : ℝ) / ((q : ℝ) - 2)) * (∑ i : V, z i * D.gapSum z i)

/-- Radius-`r` weighted local minimum `W_r(x, v) = ∑_i x_i min_{dist(i,j)≤r} ((Ax)_j + v_j)`. -/
noncomputable def radiusW {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (r : ℕ) (x v : V → ℝ) : ℝ :=
  ∑ i : V, x i * sInf ((fun j => D.outSum x j + v j) '' {j : V | D.ReachWithin r i j})

/-- Radius-`r` inequality `D_{q, r} ≥ 0`: for all `x ≥ 0, v ≥ 0`,
`W_r(x, v)^2 ≤ (∑ x_i)^2 (‖v‖^2 + (2/(q(q-2))) T(x))` (homogeneous version). -/
def RadiusHolds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (D : OrientedDigraph V) (r : ℕ) : Prop :=
  ∀ x v : V → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ v i) →
    (radiusW D r x v) ^ 2 ≤
      (∑ i : V, x i) ^ 2 * ((∑ i : V, (v i) ^ 2) +
        (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tform x)

/-- Normalized radius-`r` inequality at unit mass `∑ x = 1`. -/
def RadiusHoldsUnit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (D : OrientedDigraph V) (r : ℕ) : Prop :=
  ∀ x v : V → ℝ, (∀ i, 0 ≤ x i) → ∑ i : V, x i = 1 → (∀ i, 0 ≤ v i) →
    (radiusW D r x v) ^ 2 ≤
      (∑ i : V, (v i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tform x

/-- Helper: `sInf` of finite nonempty image is `≤` any element in the image. -/
lemma sInf_le_of_reach {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (r : ℕ) (x v : V → ℝ) {i j : V} (hr : D.ReachWithin r i j) :
    sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k}) ≤
      D.outSum x j + v j := by
  refine csInf_le ?_ ⟨j, hr, rfl⟩
  exact Set.Finite.bddBelow ((Set.toFinite _).image _)

/-- Helper: `W_r(x, v) ≤ uᵀ (A x) + uᵀ v` for any radius-`r` stochastic shipment `M`. -/
lemma radiusW_le_shipment {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (r : ℕ) {x v : V → ℝ} (hx : ∀ i, 0 ≤ x i)
    (M : V → V → ℝ) (hM_nn : ∀ i j, 0 ≤ M i j)
    (hM_row : ∀ i, ∑ j : V, M i j = 1)
    (hM_supp : ∀ i j, 0 < M i j → D.ReachWithin r i j) :
    let u : V → ℝ := fun j => ∑ i : V, x i * M i j
    radiusW D r x v ≤ (∑ j : V, u j * D.outSum x j) + ∑ j : V, u j * v j := by
  intro u
  have hrow : ∀ i : V,
      sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k}) ≤
        ∑ j : V, M i j * (D.outSum x j + v j) := fun i => by
    calc sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k})
        = (∑ j : V, M i j) *
            sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k}) := by
          rw [hM_row i, one_mul]
      _ = ∑ j : V, M i j *
            sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k}) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ j : V, M i j * (D.outSum x j + v j) :=
          Finset.sum_le_sum fun j _ => by
            rcases eq_or_lt_of_le (hM_nn i j) with h0 | hpos
            · rw [← h0]; simp
            · exact mul_le_mul_of_nonneg_left (sInf_le_of_reach D r x v (hM_supp i j hpos)) hpos.le
  calc radiusW D r x v
      ≤ ∑ i : V, x i * ∑ j : V, M i j * (D.outSum x j + v j) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hx i)
    _ = ∑ j : V, u j * (D.outSum x j + v j) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          dsimp only [u]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ j : V, u j * D.outSum x j) + ∑ j : V, u j * v j := by
        simp_rw [mul_add, Finset.sum_add_distrib]

/-- Unit-mass radius-`r` inequality implies the full homogeneous inequality. -/
lemma radiusHolds_of_unit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} {D : OrientedDigraph V} {r : ℕ} (hq : 3 ≤ q) (hunit : RadiusHoldsUnit q D r) :
    RadiusHolds q D r := by
  intro x v hx hv
  have hS_nn : 0 ≤ ∑ i : V, x i := Finset.sum_nonneg fun i _ => hx i
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · have hx0 : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).mp hS0.symm i (Finset.mem_univ i)
    have hW0 : radiusW D r x v = 0 := by simp [radiusW, hx0]
    rw [hW0, ← hS0]; simp
  · set S := ∑ i : V, x i
    set x' : V → ℝ := fun i => x i / S
    set v' : V → ℝ := fun i => v i / S
    have hx'_nn : ∀ i, 0 ≤ x' i := fun i => div_nonneg (hx i) hSpos.le
    have hv'_nn : ∀ i, 0 ≤ v' i := fun i => div_nonneg (hv i) hSpos.le
    have hx'_sum : ∑ i : V, x' i = 1 := by
      dsimp only [x']; rw [← Finset.sum_div]; exact div_self hSpos.ne'
    have hbound := hunit x' v' hx'_nn hx'_sum hv'_nn
    have hout' : ∀ j, D.outSum x' j + v' j = (D.outSum x j + v j) / S := fun j => by
      dsimp only [OrientedDigraph.outSum, x', v']; rw [← Finset.sum_div, add_div]
    have hW_scale : radiusW D r x' v' = radiusW D r x v / S ^ 2 := by
      dsimp only [radiusW]
      have hmin : ∀ i : V,
          sInf ((fun k => D.outSum x' k + v' k) '' {k : V | D.ReachWithin r i k}) =
            sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k}) / S := fun i => by
        set A := (fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k}
        have hAne : A.Nonempty := ⟨_, ⟨i, D.reachWithin_self r i, rfl⟩⟩
        have hAbdd : BddBelow A := Set.Finite.bddBelow ((Set.toFinite _).image _)
        have hEq : (fun k => D.outSum x' k + v' k) '' {k : V | D.ReachWithin r i k} =
            (· / S) '' A := by
          ext y; simp only [Set.mem_image, A, hout']; constructor
          · rintro ⟨k, hk, rfl⟩; exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, hk, rfl⟩
        rw [hEq]
        refine le_antisymm ?_ ?_
        · have hmemA := (Set.toFinite A).isCompact.sInf_mem hAne
          have := csInf_le ((Set.toFinite A).image (fun z : ℝ => z / S)).bddBelow
            (Set.mem_image_of_mem (fun z : ℝ => z / S) hmemA)
          exact this
        · refine le_csInf (hAne.image (fun z : ℝ => z / S)) fun y hy => ?_
          obtain ⟨a, ha, rfl⟩ := hy
          exact div_le_div_of_nonneg_right (csInf_le hAbdd ha) hSpos.le
      calc ∑ i : V, x' i * sInf ((fun k => D.outSum x' k + v' k) '' {k : V | D.ReachWithin r i k})
          = ∑ i : V, (x i / S) * (sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k}) / S) :=
            Finset.sum_congr rfl fun i _ => by rw [hmin i]
        _ = (∑ i : V, x i * sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin r i k})) / S ^ 2 := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    have hv_scale : ∑ i : V, (v' i) ^ 2 = (∑ i : V, (v i) ^ 2) / S ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp only [v']; ring
    have hT_scale : D.Tform x' = D.Tform x / S ^ 2 := by
      dsimp only [OrientedDigraph.Tform, OrientedDigraph.gapSum, x']
      have : ∑ i : V, x i / S * ∑ j ∈ D.gapSet i, x j / S =
          (∑ i : V, x i * ∑ j ∈ D.gapSet i, x j) / S ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_div]; ring
      rw [this]; ring
    rw [hW_scale, hv_scale, hT_scale] at hbound
    have hS4 : 0 < S ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbound hS4.le
    have h1 : S ^ 4 * (radiusW D r x v / S ^ 2) ^ 2 = (radiusW D r x v) ^ 2 := by
      field_simp [hSpos.ne']
    have h2 : S ^ 4 * ((∑ i : V, (v i) ^ 2) / S ^ 2 +
        2 / ((q : ℝ) * ((q : ℝ) - 2)) * (D.Tform x / S ^ 2)) =
        S ^ 2 * ((∑ i : V, (v i) ^ 2) + 2 / ((q : ℝ) * ((q : ℝ) - 2)) * D.Tform x) := by
      field_simp [hSpos.ne']
    have _ := hq
    linarith [h1, h2]

/-- Radius-`r` inequality implies the threshold inequality `V_D(x; b) ≥ b^2`. -/
lemma radiusHolds_implies_threshold {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} {D : OrientedDigraph V} {r : ℕ} (hq : 3 ≤ q) (hR : RadiusHolds q D r)
    {x : V → ℝ} {b : ℝ} (hx : ∀ i, 0 ≤ x i) (hb : 0 ≤ b) :
    b ^ 2 ≤ thresholdV q D x b := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  set v : V → ℝ := fun i => max 0 (b - (q : ℝ) * D.outSum x i) / (q : ℝ)
  have hv_nn : ∀ i, 0 ≤ v i := fun i => div_nonneg (le_max_left _ _) hq_pos.le
  have hW_ge : b / (q : ℝ) * (∑ i : V, x i) ≤ radiusW D r x v := by
    dsimp only [radiusW]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (b / (q : ℝ)) (x i)]
    refine mul_le_mul_of_nonneg_left ?_ (hx i)
    refine le_csInf ⟨_, ⟨i, D.reachWithin_self r i, rfl⟩⟩ fun y hy => ?_
    obtain ⟨j, _, rfl⟩ := hy
    dsimp only [v]
    have hm : b - (q : ℝ) * D.outSum x j ≤ max 0 (b - (q : ℝ) * D.outSum x j) := le_max_right _ _
    have h1 := div_le_div_of_nonneg_right hm hq_pos.le
    linarith [show (b - (q : ℝ) * D.outSum x j) / (q : ℝ) = b / (q : ℝ) - D.outSum x j by
      field_simp [hq_pos.ne']]
  have hbound := hR x v hx hv_nn
  have hS_nn : 0 ≤ ∑ i : V, x i := Finset.sum_nonneg fun i _ => hx i
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · have hx0 : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).mp hS0.symm i (Finset.mem_univ i)
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
    have h1 : (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) =
        (Fintype.card V : ℝ) * b ^ 2 := by
      simp [OrientedDigraph.outSum, hx0, max_eq_right hb]
    have h2 : ∑ i : V, x i * D.gapSum x i = 0 := by simp [hx0]
    dsimp only [thresholdV]; rw [h1, h2, mul_zero, add_zero]
    have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    nlinarith [sq_nonneg b]
  · have hsq : (b / (q : ℝ) * ∑ i : V, x i) ^ 2 ≤ (radiusW D r x v) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (div_nonneg hb hq_pos.le) hSpos.le) hW_ge 2
    have hcomb := le_trans hsq hbound
    have hS2_pos : 0 < (∑ i : V, x i) ^ 2 := by positivity
    have hdiv : (b / (q : ℝ)) ^ 2 ≤ (∑ i : V, (v i) ^ 2) +
        (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tform x := by
      have : (b / (q : ℝ) * ∑ i : V, x i) ^ 2 = (∑ i : V, x i) ^ 2 * (b / (q : ℝ)) ^ 2 := by ring
      rw [this] at hcomb
      exact le_of_mul_le_mul_left hcomb hS2_pos
    have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (q : ℝ) ^ 2 by positivity)
    have hl : (q : ℝ) ^ 2 * (b / (q : ℝ)) ^ 2 = b ^ 2 := by field_simp [hq_pos.ne']
    have hr1 : (q : ℝ) ^ 2 * ∑ i : V, (v i) ^ 2 =
        ∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
        dsimp only [v]; field_simp [hq_pos.ne']
    have hr2 : (q : ℝ) ^ 2 * ((2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tform x) =
        ((q : ℝ) / ((q : ℝ) - 2)) * ∑ i : V, x i * D.gapSum x i := by
      dsimp only [OrientedDigraph.Tform]; field_simp [hq_pos.ne', hh_pos.ne']
    dsimp only [thresholdV]; linarith

/-- Threshold inequality implies covering QP `Q_D(z) ≥ 1` on `z ≥ 0, z_i + q (Az)_i ≥ 1`. -/
lemma threshold_implies_coveringQP {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {D : OrientedDigraph V}
    (hV : ∀ x : V → ℝ, ∀ b : ℝ, (∀ i, 0 ≤ x i) → 0 ≤ b → b ^ 2 ≤ thresholdV q D x b)
    {z : V → ℝ} (hz : ∀ i, 0 ≤ z i) (hcov : ∀ i, 1 ≤ z i + (q : ℝ) * D.outSum z i) :
    1 ≤ coveringQ q D z := by
  have h1 := hV z 1 hz (by norm_num)
  have hle : ∀ i : V, (max 0 (1 - (q : ℝ) * D.outSum z i)) ^ 2 ≤ (z i) ^ 2 := fun i =>
    pow_le_pow_left₀ (le_max_left _ _) (max_le (hz i) (by linarith [hcov i])) 2
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
  dsimp only [thresholdV, coveringQ] at h1 ⊢; linarith

/-- Covering QP `Q_D(z) ≥ 1` implies CH(`q`): `∃ i, 1 + q |O_i| ≤ |V|`. -/
lemma coveringQP_implies_CH {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} {D : OrientedDigraph V} (hq : 3 ≤ q)
    (hQ : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → (∀ i, 1 ≤ z i + (q : ℝ) * D.outSum z i) →
      1 ≤ coveringQ q D z) :
    ∃ i : V, 1 + q * (D.out i).card ≤ Fintype.card V := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  by_contra hcon; push Not at hcon
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α := V)
  set d : ℕ := (Finset.univ.image (fun i : V => (D.out i).card)).min'
    ((Finset.univ_nonempty (α := V)).image _)
  have hd_le : ∀ i : V, d ≤ (D.out i).card := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (Finset.min'_mem
    (Finset.univ.image (fun i : V => (D.out i).card)) ((Finset.univ_nonempty (α := V)).image _))
  have hbig : n < 1 + (q : ℝ) * (d : ℝ) := by
    have := hcon i0; rw [hi0] at this; dsimp only [n]; exact_mod_cast this
  set c : ℝ := 1 / (1 + (q : ℝ) * (d : ℝ))
  have hc_pos : 0 < c := by positivity
  set z : V → ℝ := fun _ => c
  have hcov : ∀ i : V, 1 ≤ z i + (q : ℝ) * D.outSum z i := fun i => by
    dsimp only [z, OrientedDigraph.outSum]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hdi : (d : ℝ) ≤ ((D.out i).card : ℝ) := by exact_mod_cast hd_le i
    have : c + (q : ℝ) * ((d : ℝ) * c) = 1 := by dsimp only [c]; field_simp
    have hqd_nn : 0 ≤ (q : ℝ) * c := by positivity
    nlinarith
  have hQz := hQ z (fun _ => hc_pos.le) hcov
  -- `(q - 2) Q(z) ≤ q Z^2 - 2 Z` where `Z = n * c < 1`!
  set Z : ℝ := n * c
  have hZ_lt : Z < 1 := by
    dsimp only [Z, c]; rw [mul_one_div, div_lt_one (by linarith)]; exact hbig
  have hZ_pos : 0 < Z := mul_pos hn_pos hc_pos
  have hpart := D.pair_partition z
  have hsum_z : ∑ i : V, z i = Z := by simp [z, Z, n]
  have hE_ge : ∑ i : V, z i * D.outSum z i ≥ Z * ((d : ℝ) * c) := by
    dsimp only [OrientedDigraph.outSum, z]
    calc ∑ i : V, c * ∑ _j ∈ D.out i, c
        = ∑ i : V, c * (((D.out i).card : ℝ) * c) :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≥ ∑ _i : V, c * ((d : ℝ) * c) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le i) hc_pos.le) hc_pos.le
      _ = Z * ((d : ℝ) * c) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [Z, n]; ring
  have hBz : ∑ i : V, (z i) ^ 2 + (q : ℝ) * ∑ i : V, z i * D.outSum z i ≥ Z := by
    have : ∑ i : V, z i * (z i + (q : ℝ) * D.outSum z i) ≥ ∑ i : V, z i :=
      Finset.sum_le_sum fun i _ => by nlinarith [hcov i, hc_pos]
    simp_rw [mul_add, Finset.sum_add_distrib, ← sq, show ∀ i, z i * ((q : ℝ) * D.outSum z i) =
      (q : ℝ) * (z i * D.outSum z i) by intro i; ring, ← Finset.mul_sum] at this
    linarith [hsum_z]
  have hQ_le : ((q : ℝ) - 2) * coveringQ q D z ≤ (q : ℝ) * Z ^ 2 - 2 * Z := by
    dsimp only [coveringQ]
    have hm : ((q : ℝ) - 2) * ((q : ℝ) / ((q : ℝ) - 2)) = (q : ℝ) := by field_simp [hh_pos.ne']
    rw [mul_add, ← mul_assoc, hm]
    rw [hsum_z] at hpart
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := hq_pos.le
    nlinarith [hpart, hBz]
  have h1 : (q : ℝ) - 2 ≤ (q : ℝ) * Z ^ 2 - 2 * Z := by
    have := mul_le_mul_of_nonneg_left hQz hh_pos.le; linarith
  have hfac : (q : ℝ) * Z ^ 2 - 2 * Z - ((q : ℝ) - 2) = (Z - 1) * ((q : ℝ) * Z + (q : ℝ) - 2) := by ring
  have hfac_neg : (Z - 1) * ((q : ℝ) * Z + (q : ℝ) - 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
  linarith

/-! ## Section 1: Stochastic Shipment Criterion (Turn 27 §1 `(2)`) -/

/-- **Stochastic Shipment Criterion (`dag_turn27_trackA.md` §1 `(2)`):**
For mass-1 `x ≥ 0` and any radius-`r` stochastic matrix `M` (`u = Mᵀ x`),
`(uᵀ A x)^2 ≤ (2/(q(q-2))) T(x) (1 - ‖u‖^2)` implies `W_r(x, v)^2 ≤ ‖v‖^2 + (2/(q(q-2))) T(x)`
uniformly for ALL `v ≥ 0`. -/
theorem stochastic_shipment_implies_radius_r
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (r : ℕ)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : V, x i = 1)
    (M : V → V → ℝ) (hM_nn : ∀ i j, 0 ≤ M i j)
    (hM_row : ∀ i, ∑ j : V, M i j = 1)
    (hM_supp : ∀ i j, 0 < M i j → D.ReachWithin r i j)
    (hship : (∑ j : V, (∑ i : V, x i * M i j) * D.outSum x j) ^ 2 ≤
      (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tform x *
        (1 - ∑ j : V, (∑ i : V, x i * M i j) ^ 2))
    {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (radiusW D r x v) ^ 2 ≤
      (∑ i : V, (v i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tform x := by
  set u : V → ℝ := fun j => ∑ i : V, x i * M i j
  set κ : ℝ := 2 / ((q : ℝ) * ((q : ℝ) - 2))
  have hκ_pos : 0 < κ := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    positivity
  have hT_nn : 0 ≤ D.Tform x := D.Tform_nonneg hx
  have hW_le := radiusW_le_shipment D r (v := v) hx M hM_nn hM_row hM_supp
  have hW_nn : 0 ≤ radiusW D r x v := by
    dsimp only [radiusW]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hx i) ?_
    refine le_csInf ⟨_, ⟨i, D.reachWithin_self r i, rfl⟩⟩ ?_
    rintro y ⟨j, _, rfl⟩
    exact add_nonneg (Finset.sum_nonneg fun k _ => hx k) (hv j)
  have hu_nn : ∀ j, 0 ≤ u j := fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hM_nn i j)
  have hu_sum : ∑ j : V, u j = 1 := by
    dsimp only [u]; rw [Finset.sum_comm]
    calc ∑ i : V, ∑ j : V, x i * M i j
        = ∑ i : V, x i * ∑ j : V, M i j := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : V, x i := Finset.sum_congr rfl fun i _ => by rw [hM_row i, mul_one]
      _ = 1 := hx_sum
  have hρ_le : ∑ j : V, (u j) ^ 2 ≤ 1 := by
    have hle : ∀ j : V, (u j) ^ 2 ≤ u j := fun j => by
      have huj_le : u j ≤ 1 := by
        rw [← hu_sum]
        exact Finset.single_le_sum (fun k _ => hu_nn k) (Finset.mem_univ j)
      nlinarith [hu_nn j]
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle j]
  have hV_nn : 0 ≤ ∑ j : V, (v j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hρ_nn : 0 ≤ ∑ j : V, (u j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1m_nn : 0 ≤ 1 - ∑ j : V, (u j) ^ 2 := by linarith
  have hAu_nn : 0 ≤ ∑ j : V, u j * D.outSum x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hu_nn j) (Finset.sum_nonneg fun k _ => hx k)
  have hv_nn : 0 ≤ ∑ j : V, u j * v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hu_nn j) (hv j)
  have hcs : (∑ j : V, u j * v j) ^ 2 ≤ (∑ j : V, (u j) ^ 2) * (∑ j : V, (v j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hAu_le : ∑ j : V, u j * D.outSum x j ≤
      Real.sqrt (κ * D.Tform x) * Real.sqrt (1 - ∑ j : V, (u j) ^ 2) := by
    rw [← Real.sqrt_mul (mul_nonneg hκ_pos.le hT_nn)]
    exact Real.le_sqrt_of_sq_le hship
  have hv_le : ∑ j : V, u j * v j ≤
      Real.sqrt (∑ j : V, (v j) ^ 2) * Real.sqrt (∑ j : V, (u j) ^ 2) := by
    rw [← Real.sqrt_mul hV_nn, mul_comm (∑ j : V, (v j) ^ 2)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum_le : radiusW D r x v ≤
      Real.sqrt (κ * D.Tform x) * Real.sqrt (1 - ∑ j : V, (u j) ^ 2) +
        Real.sqrt (∑ j : V, (v j) ^ 2) * Real.sqrt (∑ j : V, (u j) ^ 2) :=
    le_trans hW_le (add_le_add hAu_le hv_le)
  have hcs2 : (Real.sqrt (κ * D.Tform x) * Real.sqrt (1 - ∑ j : V, (u j) ^ 2) +
      Real.sqrt (∑ j : V, (v j) ^ 2) * Real.sqrt (∑ j : V, (u j) ^ 2)) ^ 2 ≤
      (κ * D.Tform x + ∑ j : V, (v j) ^ 2) * ((1 - ∑ j : V, (u j) ^ 2) + ∑ j : V, (u j) ^ 2) := by
    have hsq1 : Real.sqrt (κ * D.Tform x) ^ 2 = κ * D.Tform x :=
      Real.sq_sqrt (mul_nonneg hκ_pos.le hT_nn)
    have hsq2 : Real.sqrt (∑ j : V, (v j) ^ 2) ^ 2 = ∑ j : V, (v j) ^ 2 := Real.sq_sqrt hV_nn
    have hsq3 : Real.sqrt (1 - ∑ j : V, (u j) ^ 2) ^ 2 = 1 - ∑ j : V, (u j) ^ 2 :=
      Real.sq_sqrt h1m_nn
    have hsq4 : Real.sqrt (∑ j : V, (u j) ^ 2) ^ 2 = ∑ j : V, (u j) ^ 2 := Real.sq_sqrt hρ_nn
    nlinarith [sq_nonneg (Real.sqrt (κ * D.Tform x) * Real.sqrt (∑ j : V, (u j) ^ 2) -
      Real.sqrt (∑ j : V, (v j) ^ 2) * Real.sqrt (1 - ∑ j : V, (u j) ^ 2))]
  have hW_sq := pow_le_pow_left₀ hW_nn hsum_le 2
  linarith [hW_sq, hcs2]

/-- **Holding Shipment Criterion (`dag_turn27_trackA.md` §1):**
Holding at the roots (`M = I`) certifies radius-`r` (for any `r`) whenever
`T(x) ≥ (q - 2) * K(x) / q` where `K(x) = (1 - ‖x‖^2) / 2`. -/
theorem holding_shipment_sufficient
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (r : ℕ)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : V, x i = 1)
    (hT_ge : ((q : ℝ) - 2) * ((1 - ∑ i : V, (x i) ^ 2) / 2) / (q : ℝ) ≤ D.Tform x)
    {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (radiusW D r x v) ^ 2 ≤
      (∑ i : V, (v i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tform x := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  refine stochastic_shipment_implies_radius_r hq D r hx hx_sum
    (fun i j => if i = j then 1 else 0)
    (fun i j => by split_ifs <;> norm_num)
    (fun i => by simp)
    (fun i j h => by
      split_ifs at h with heq
      · subst heq; exact D.reachWithin_self r i
      · norm_num at h)
    ?_ hv
  have hu_eq : ∀ j : V, (∑ i : V, x i * if i = j then (1 : ℝ) else 0) = x j := fun j => by
    simp
  simp_rw [hu_eq]
  have hE_eq : D.Eform x = (1 - ∑ i : V, (x i) ^ 2) / 2 - D.Tform x := by
    have := D.Tform_eq_K_sub_E x; rw [hx_sum] at this; linarith
  have hE_nn : 0 ≤ D.Eform x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx i) (Finset.sum_nonneg fun j _ => hx j)
  set K := (1 - ∑ i : V, (x i) ^ 2) / 2
  set T := D.Tform x
  have hK_ge : T ≤ K := by
    have : D.Eform x = K - T := hE_eq
    linarith [hE_nn]
  have hE_le : D.Eform x ≤ (2 / (q : ℝ)) * K := by
    have : ((q : ℝ) - 2) * K / (q : ℝ) = K - (2 / (q : ℝ)) * K := by field_simp [hq_pos.ne']
    linarith
  have hE_sq : (D.Eform x) ^ 2 ≤ (2 / (q : ℝ)) * K * ((2 / (q : ℝ)) * K) := by
    have : 0 ≤ (2 / (q : ℝ)) * K := le_trans hE_nn hE_le
    nlinarith
  have hRHS_eq : (2 / ((q : ℝ) * ((q : ℝ) - 2))) * T * (1 - ∑ j : V, (x j) ^ 2) =
      (4 / ((q : ℝ) * ((q : ℝ) - 2))) * T * K := by dsimp only [K]; ring
  rw [hRHS_eq]
  have : (2 / (q : ℝ)) * K ≤ (2 / ((q : ℝ) - 2)) * T := by
    have hmul := mul_le_mul_of_nonneg_left hT_ge (show 0 ≤ (2 / ((q : ℝ) - 2)) by positivity)
    have hl : (2 / ((q : ℝ) - 2)) * (((q : ℝ) - 2) * K / (q : ℝ)) = (2 / (q : ℝ)) * K := by
      field_simp [hq_pos.ne', hh_pos.ne']
    linarith
  have hK_nn : 0 ≤ K := le_trans (D.Tform_nonneg hx) hK_ge
  have hE_eq' : ∑ j : V, x j * D.outSum x j = D.Eform x := rfl
  rw [hE_eq']
  have hfac : (4 / ((q : ℝ) * ((q : ℝ) - 2))) * T * K = ((2 / (q : ℝ)) * K) * ((2 / ((q : ℝ) - 2)) * T) := by
    field_simp [hq_pos.ne', hh_pos.ne']; ring
  rw [hfac]
  exact le_trans hE_sq (mul_le_mul_of_nonneg_left this (mul_nonneg (by positivity) hK_nn))

/-- Helper: Cauchy-Schwarz on `∑_j p_j √(a_j)` using capacities `θ_j > 0` with `∑_{j: k ∈ C_j} θ_j ≤ 1`. -/
lemma weighted_cs_capacity {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (C : ι → Finset V) (p θ a : ι → ℝ) (v : V → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hθ : ∀ j, 0 < p j → 0 < θ j) (hθ0 : ∀ j, p j = 0 → θ j = 0)
    (hcap : ∀ k : V, ∑ j ∈ Finset.univ.filter (fun j => k ∈ C j), θ j ≤ 1)
    (ha : ∀ j, 0 ≤ a j) :
    (∑ j : ι, p j * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + a j)) ^ 2 ≤
      (∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) *
        ((∑ k : V, (v k) ^ 2) + ∑ j : ι, θ j * a j) := by
  have h1 : ∀ j : ι, p j * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + a j) =
      (if 0 < p j then p j / Real.sqrt (θ j) else 0) *
        (Real.sqrt (θ j) * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + a j)) := fun j => by
    rcases eq_or_lt_of_le (hp j) with h0 | hpos
    · simp [← h0]
    · simp only [hpos, ↓reduceIte]
      have hsq : Real.sqrt (θ j) ≠ 0 := (Real.sqrt_pos.mpr (hθ j hpos)).ne'
      field_simp [hsq]
  calc (∑ j : ι, p j * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + a j)) ^ 2
      = (∑ j : ι, (if 0 < p j then p j / Real.sqrt (θ j) else 0) *
          (Real.sqrt (θ j) * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + a j))) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun j _ => h1 j
    _ ≤ (∑ j : ι, (if 0 < p j then p j / Real.sqrt (θ j) else 0) ^ 2) *
          (∑ j : ι, (Real.sqrt (θ j) * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + a j)) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ (∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) *
          ((∑ k : V, (v k) ^ 2) + ∑ j : ι, θ j * a j) := by
        have hleft : ∑ j : ι, (if 0 < p j then p j / Real.sqrt (θ j) else 0) ^ 2 =
            ∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0 :=
          Finset.sum_congr rfl fun j _ => by
            split_ifs with hpos
            · rw [div_pow, Real.sq_sqrt (hθ j hpos).le]
            · simp
        have hright : ∑ j : ι, (Real.sqrt (θ j) * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + a j)) ^ 2 ≤
            (∑ k : V, (v k) ^ 2) + ∑ j : ι, θ j * a j := by
          have hθ_nn : ∀ j, 0 ≤ θ j := fun j => by
            rcases eq_or_lt_of_le (hp j) with h0 | hpos
            · rw [hθ0 j h0.symm]
            · exact (hθ j hpos).le
          calc ∑ j : ι, (Real.sqrt (θ j) * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + a j)) ^ 2
              = ∑ j : ι, θ j * ((∑ k ∈ C j, (v k) ^ 2) + a j) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [mul_pow, Real.sq_sqrt (hθ_nn j),
                      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (ha j))]
            _ = (∑ j : ι, θ j * ∑ k ∈ C j, (v k) ^ 2) + ∑ j : ι, θ j * a j := by
                simp_rw [mul_add, Finset.sum_add_distrib]
            _ ≤ (∑ k : V, (v k) ^ 2) + ∑ j : ι, θ j * a j := by
                have hle : ∑ j : ι, θ j * ∑ k ∈ C j, (v k) ^ 2 ≤ ∑ k : V, (v k) ^ 2 := by
                  calc ∑ j : ι, θ j * ∑ k ∈ C j, (v k) ^ 2
                      = ∑ j : ι, ∑ k : V, if k ∈ C j then θ j * (v k) ^ 2 else 0 :=
                        Finset.sum_congr rfl fun j _ => by
                          rw [Finset.mul_sum, ← Finset.sum_filter]; simp
                    _ = ∑ k : V, (∑ j ∈ Finset.univ.filter (fun j => k ∈ C j), θ j) * (v k) ^ 2 := by
                        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
                        rw [Finset.sum_filter, Finset.sum_mul]
                        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                    _ ≤ ∑ k : V, (v k) ^ 2 :=
                        Finset.sum_le_sum fun k _ => by
                          nlinarith [hcap k, sq_nonneg (v k)]
                linarith
        rw [hleft]
        exact mul_le_mul_of_nonneg_left hright
          (Finset.sum_nonneg fun j _ => by
            split_ifs with hpos
            · exact div_nonneg (sq_nonneg _) (hθ j hpos).le
            · norm_num)

/-! ## Section 2: Overlapping Radius-1 Theorems (Turn 25 Thm 1, Turn 27 Thms 1 & 2) -/

/-- Helper: algebraic closing step of Turn 25 Theorem 1 `(2)` at `q = 3` and `q = 4`. -/
lemma overlap_closing_ineq {q : ℕ} (hq : q = 3 ∨ q = 4)
    {W Vnorm m2 TS J0 M R K Δ : ℝ}
    (hW_nn : 0 ≤ W) (hV_nn : 0 ≤ Vnorm) (hTS_nn : 0 ≤ TS) (hJ0_nn : 0 ≤ J0)
    (hm2_nn : 0 ≤ m2) (hM_nn : 0 ≤ M) (hR_nn : 0 ≤ R)
    (hΔ_le_K : Δ ≤ K) (hJ0_le_Δ : J0 ≤ Δ)
    (hW1 : W ≤ Real.sqrt (m2 + 2 * J0) *
      Real.sqrt (Vnorm + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * (TS + J0)) + M)
    (hW2 : W ≤ Real.sqrt (m2 + 2 * J0) *
      Real.sqrt (Vnorm + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * (TS + J0)) + R)
    (h1 : R ≤ (5 - (q : ℝ)) * (Δ - J0))
    (h2 : M + R ≤ (K - J0) + (4 - (q : ℝ)) * (Δ - J0))
    (hKT : K = (1 - m2) / 2) :
    W ^ 2 ≤ Vnorm + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * (TS + Δ) := by
  set κ : ℝ := 2 / ((q : ℝ) * ((q : ℝ) - 2))
  set K' : ℝ := K - J0
  set Δ' : ℝ := Δ - J0
  have hΔ'_nn : 0 ≤ Δ' := by dsimp only [Δ']; linarith
  have hΔ'_le : Δ' ≤ K' := by dsimp only [K', Δ']; linarith
  have hK'_nn : 0 ≤ K' := le_trans hΔ'_nn hΔ'_le
  have hmin_nn : 0 ≤ min M R := le_min hM_nn hR_nn
  have herr_sq : (min M R) ^ 2 ≤ 2 * K' * (κ * Δ') := by
    rcases hq with rfl | rfl
    · have hκ3 : κ = 2 / 3 := by dsimp only [κ]; norm_num
      rw [hκ3]
      norm_num at h1 h2
      have hR_le : R ≤ 2 * Δ' := by dsimp only [Δ']; linarith
      have hm_le : min M R ≤ (K' + Δ') / 2 := by
        dsimp only [K', Δ']; linarith [min_le_left M R, min_le_right M R]
      have hmin_le1 : min M R ≤ 2 * Δ' := le_trans (min_le_right M R) hR_le
      by_cases hsplit : 3 * Δ' ≤ K'
      · have hsq1 := pow_le_pow_left₀ hmin_nn hmin_le1 2
        nlinarith
      · have hsq2 := pow_le_pow_left₀ hmin_nn hm_le 2
        nlinarith
    · have hκ4 : κ = 1 / 4 := by dsimp only [κ]; norm_num
      rw [hκ4]
      norm_num at h1 h2
      have hR_le : R ≤ Δ' := by dsimp only [Δ']; linarith
      have hMR : M + R ≤ K' := by dsimp only [K']; linarith
      have hmin_le : min M R ≤ K' / 2 := by
        linarith [min_le_left M R, min_le_right M R]
      have hmin_le1 : min M R ≤ Δ' := le_trans (min_le_right M R) hR_le
      nlinarith [mul_le_mul hmin_le1 hmin_le hmin_nn hΔ'_nn]
  have hκ_pos : 0 < κ := by rcases hq with rfl | rfl <;> (dsimp only [κ]; norm_num)
  set A := Real.sqrt (m2 + 2 * J0) * Real.sqrt (Vnorm + κ * (TS + J0))
  have hW_le : W ≤ A + min M R := by
    have : min (A + M) (A + R) = A + min M R := by
      rcases le_total M R with h | h <;> simp [h]
    rw [← this]; exact le_min hW1 hW2
  have hlead_nn : 0 ≤ m2 + 2 * J0 := by linarith
  have hbudget_nn : 0 ≤ Vnorm + κ * (TS + J0) := by nlinarith
  have hsum1 : (m2 + 2 * J0) + 2 * K' = 1 := by dsimp only [K']; linarith
  have hsum2 : (Vnorm + κ * (TS + J0)) + κ * Δ' = Vnorm + κ * (TS + Δ) := by
    dsimp only [Δ']; ring
  have hcs : (A + min M R) ^ 2 ≤
      ((m2 + 2 * J0) + 2 * K') * ((Vnorm + κ * (TS + J0)) + κ * Δ') := by
    have hA_nn : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hmin_le_rt : min M R ≤ Real.sqrt (2 * K') * Real.sqrt (κ * Δ') := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.le_sqrt_of_sq_le herr_sq
    have hle1 : A + min M R ≤ Real.sqrt (m2 + 2 * J0) * Real.sqrt (Vnorm + κ * (TS + J0)) +
        Real.sqrt (2 * K') * Real.sqrt (κ * Δ') := by dsimp only [A]; linarith
    have hsq1 := pow_le_pow_left₀ (add_nonneg hA_nn hmin_nn) hle1 2
    have hsq2 : (Real.sqrt (m2 + 2 * J0) * Real.sqrt (Vnorm + κ * (TS + J0)) +
        Real.sqrt (2 * K') * Real.sqrt (κ * Δ')) ^ 2 ≤
        ((m2 + 2 * J0) + 2 * K') * ((Vnorm + κ * (TS + J0)) + κ * Δ') := by
      nlinarith [Real.sq_sqrt hlead_nn, Real.sq_sqrt hbudget_nn,
                 Real.sq_sqrt (show 0 ≤ 2 * K' by linarith),
                 Real.sq_sqrt (show 0 ≤ κ * Δ' by nlinarith),
                 sq_nonneg (Real.sqrt (m2 + 2 * J0) * Real.sqrt (κ * Δ') -
                   Real.sqrt (2 * K') * Real.sqrt (Vnorm + κ * (TS + J0)))]
    exact le_trans hsq1 hsq2
  have hW_sq := pow_le_pow_left₀ hW_nn hW_le 2
  rw [hsum1, one_mul, hsum2] at hcs
  exact le_trans hW_sq hcs

/-- Induced subgraph of `D` on a vertex subset `H` (typed as `Subtype (· ∈ H)`). -/
def inducedSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (H : Finset V) : OrientedDigraph {u : V // u ∈ H} where
  adj u v := D.adj u.1 v.1
  decAdj u v := D.decAdj u.1 v.1
  loopless u := D.loopless u.1
  oriented u v := D.oriented u.1 v.1

/-- Internal radius-1 bound on a nonempty subset `H`: `W_H^2 ≤ x(H)^2 (‖v_H‖^2 + κ T(H))`. -/
def RadiusOneOnSet {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : OrientedDigraph V) (H : Finset V) : Prop :=
  ∀ x v : V → ℝ, (∀ i ∈ H, 0 ≤ x i) → (∀ i ∈ H, 0 ≤ v i) →
    (∑ i ∈ H, x i * sInf ((fun k => (∑ u ∈ D.out k ∩ H, x u) + v k) ''
      {k : V | k ∈ H ∧ (k = i ∨ D.adj i k)})) ^ 2 ≤
      (∑ i ∈ H, x i) ^ 2 *
        ((∑ k ∈ H, (v k) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tset H x)

/-- Helper: weighted mean of local minima on a nonempty set `H` gives a row whose
score is at most `√(‖v_H‖^2 + κ T(H))`! -/
lemma exists_row_le_sqrt_budget {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (H : Finset V) (hH : H.Nonempty)
    (hR : RadiusOneOnSet q D H) {x v : V → ℝ}
    (hx : ∀ i ∈ H, 0 ≤ x i) (hv : ∀ i ∈ H, 0 ≤ v i) :
    ∃ k ∈ H, (∑ u ∈ D.out k ∩ H, x u) + v k ≤
      Real.sqrt ((∑ u ∈ H, (v u) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tset H x) := by
  have hκ_pos : (0 : ℝ) < 2 / ((q : ℝ) * ((q : ℝ) - 2)) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    positivity
  set B := (∑ u ∈ H, (v u) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tset H x
  have hB_nn : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg hκ_pos.le (D.Tset_nonneg H hx))
  set p := ∑ i ∈ H, x i
  have hp_nn : 0 ≤ p := Finset.sum_nonneg hx
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · have hx0 : ∀ u ∈ H, x u = 0 := fun u hu =>
      (Finset.sum_eq_zero_iff_of_nonneg hx).mp hp0.symm u hu
    obtain ⟨k, hk⟩ := Finset.exists_min_image H v hH
    refine ⟨k, hk.1, ?_⟩
    have hsum0 : ∑ u ∈ D.out k ∩ H, x u = 0 :=
      Finset.sum_eq_zero fun u hu => hx0 u (Finset.mem_inter.mp hu).2
    rw [hsum0, zero_add]
    refine Real.le_sqrt_of_sq_le ?_
    have hv_le : (v k) ^ 2 ≤ ∑ u ∈ H, (v u) ^ 2 :=
      Finset.single_le_sum (fun u _ => sq_nonneg (v u)) hk.1
    linarith [mul_nonneg hκ_pos.le (D.Tset_nonneg H hx)]
  · have hW_le := hR x v hx hv
    set l : V → ℝ := fun i =>
      sInf ((fun k => (∑ u ∈ D.out k ∩ H, x u) + v k) '' {k : V | k ∈ H ∧ (k = i ∨ D.adj i k)})
    have hl_nn : ∀ i ∈ H, 0 ≤ l i := fun i hi =>
      le_csInf ⟨_, ⟨i, ⟨hi, Or.inl rfl⟩, rfl⟩⟩ fun y ⟨k, hk, hy⟩ =>
        hy ▸ add_nonneg (Finset.sum_nonneg fun u hu => hx u (Finset.mem_inter.mp hu).2)
          (hv k hk.1)
    have hsum_le : ∑ i ∈ H, x i * l i ≤ p * Real.sqrt B := by
      have : (∑ i ∈ H, x i * l i) ^ 2 ≤ (p * Real.sqrt B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB_nn]; exact hW_le
      have h1 : 0 ≤ ∑ i ∈ H, x i * l i := Finset.sum_nonneg fun i hi => mul_nonneg (hx i hi) (hl_nn i hi)
      have h2 : 0 ≤ p * Real.sqrt B := mul_nonneg hp_pos.le (Real.sqrt_nonneg B)
      nlinarith
    obtain ⟨i0, hi0, hli0⟩ : ∃ i ∈ H, l i ≤ Real.sqrt B := by
      by_contra hcon; push Not at hcon
      have : p * Real.sqrt B < ∑ i ∈ H, x i * l i := by
        dsimp only [p]; rw [Finset.sum_mul]
        have ⟨j0, hj0, hxj0⟩ : ∃ j ∈ H, 0 < x j := by
          by_contra hc; push Not at hc
          have := Finset.sum_eq_zero fun j hj => le_antisymm (hc j hj) (hx j hj)
          linarith
        exact Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (hcon i hi).le (hx i hi))
          ⟨j0, hj0, mul_lt_mul_of_pos_left (hcon j0 hj0) hxj0⟩
      linarith
    set A := (fun k => (∑ u ∈ D.out k ∩ H, x u) + v k) '' {k : V | k ∈ H ∧ (k = i0 ∨ D.adj i0 k)}
    have hAfin : A.Finite := (Set.toFinite _).image _
    have hAne : A.Nonempty := ⟨_, ⟨i0, ⟨hi0, Or.inl rfl⟩, rfl⟩⟩
    have hmin_mem : sInf A ∈ A := hAfin.isCompact.sInf_mem hAne
    obtain ⟨k, ⟨hkH, _⟩, hkeq⟩ := hmin_mem
    exact ⟨k, hkH, hkeq.trans_le hli0⟩

/-- **Turn 25 Theorem 1 (Weighted Capacity Overlap Test `(2)`):**
At `q = 3` or `q = 4`, given distinct targets `C_j` with assignment `g : V → ι` and fibers
`S_j = g⁻¹(j)`, if each `C_j ⊆ O_i` (for `i ∈ S_j`) with no arc from `C_j` to `O_i \ C_j`,
and each nonempty fiber `S_j` and target `C_j` satisfies `RadiusOneOnSet q D`, then the
convex capacity condition `(2)` implies the full radius-1 inequality at `(x, v)` for ALL `v ≥ 0`. -/
theorem overlapping_terminal_capacity_radius_one_q3_q4
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : q = 3 ∨ q = 4) (D : OrientedDigraph V)
    (C : ι → Finset V) (g : V → ι)
    (hC_ne : ∀ j : ι, (C j).Nonempty)
    (hC_sub : ∀ i : V, C (g i) ⊆ D.out i)
    (_hC_term : ∀ i : V, ∀ k ∈ C (g i), ∀ u ∈ D.out i \ C (g i), ¬ D.adj k u)
    (hRS : ∀ j : ι, (Finset.univ.filter (fun i => g i = j)).Nonempty →
      RadiusOneOnSet q D (Finset.univ.filter (fun i => g i = j)))
    (hRC : ∀ j : ι, RadiusOneOnSet q D (C j))
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : V, x i = 1)
    (θ : ι → ℝ)
    (hθ_pos : ∀ j, 0 < ∑ i ∈ Finset.univ.filter (fun i => g i = j), x i → 0 < θ j)
    (hθ_zero : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => g i = j), x i = 0 → θ j = 0)
    (hθ_cap : ∀ k : V, ∑ j ∈ Finset.univ.filter (fun j => k ∈ C j), θ j ≤ 1)
    (hcap_test :
      let S := fun j => Finset.univ.filter (fun i => g i = j)
      let p := fun j => ∑ i ∈ S j, x i
      let m2 := ∑ j : ι, (p j) ^ 2
      let K := (1 - m2) / 2
      let TS := ∑ j : ι, D.Tset (S j) x
      let Δ := D.Tform x - TS
      let U := fun i => (({i} ∪ D.out i) ∩ S (g i)).biUnion (fun k => D.out k \ S (g i))
      let X := fun j => (C j).biUnion (fun k => D.out k \ C j)
      let M := ∑ i : V, x i * ∑ u ∈ U i, x u
      let R := ∑ j : ι, p j * ∑ u ∈ X j, x u
      let σ : ℝ := 5 - (q : ℝ)
      let J0 := max (max 0 (((∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) - m2) / 2))
        ((∑ j : ι, θ j * D.Tset (C j) x) - TS)
      J0 ≤ Δ - R / σ ∧ J0 ≤ (K + (σ - 1) * Δ - M - R) / σ)
    {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (radiusW D 1 x v) ^ 2 ≤
      (∑ i : V, (v i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.Tform x := by
  have hq3 : 3 ≤ q := by omega
  have hκ_pos : (0 : ℝ) < 2 / ((q : ℝ) * ((q : ℝ) - 2)) := by rcases hq with rfl | rfl <;> norm_num
  set κ : ℝ := 2 / ((q : ℝ) * ((q : ℝ) - 2))
  set S : ι → Finset V := fun j => Finset.univ.filter (fun i => g i = j)
  set p : ι → ℝ := fun j => ∑ i ∈ S j, x i
  set m2 : ℝ := ∑ j : ι, (p j) ^ 2
  set K : ℝ := (1 - m2) / 2
  set TS : ℝ := ∑ j : ι, D.Tset (S j) x
  set Δ : ℝ := D.Tform x - TS
  set U : V → Finset V := fun i => (({i} ∪ D.out i) ∩ S (g i)).biUnion (fun k => D.out k \ S (g i))
  set X : ι → Finset V := fun j => (C j).biUnion (fun k => D.out k \ C j)
  set M : ℝ := ∑ i : V, x i * ∑ u ∈ U i, x u
  set R : ℝ := ∑ j : ι, p j * ∑ u ∈ X j, x u
  set σ : ℝ := 5 - (q : ℝ)
  set J0 : ℝ := max (max 0 (((∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) - m2) / 2))
    ((∑ j : ι, θ j * D.Tset (C j) x) - TS)
  have hσ_pos : 0 < σ := by rcases hq with rfl | rfl <;> (dsimp only [σ]; norm_num)
  have hJ0_nn : 0 ≤ J0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hp_nn : ∀ j, 0 ≤ p j := fun j => Finset.sum_nonneg fun i _ => hx i
  have hTS_nn : 0 ≤ TS := Finset.sum_nonneg fun j _ => D.Tset_nonneg (S j) fun i _ => hx i
  have hm2_nn : 0 ≤ m2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (Finset.sum_nonneg fun _ _ => hx _)
  have hp_sum : ∑ j : ι, p j = 1 := by
    calc ∑ j : ι, ∑ i ∈ S j, x i
        = ∑ i : V, x i := by
          dsimp only [S]
          simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := g) (f := x) fun _ _ => Finset.mem_univ _)
      _ = 1 := hx_sum
  have hΔ_le_K : Δ ≤ K := by
    have h1 : ∀ j : ι, D.Tset (S j) x ≤ ((p j) ^ 2 - ∑ i ∈ S j, (x i) ^ 2) / 2 := fun j => by
      have hsq : (p j) ^ 2 = ∑ i ∈ S j, ∑ k ∈ S j, x i * x k := by
        dsimp only [p]; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have hdiag : ∑ i ∈ S j, (x i) ^ 2 = ∑ i ∈ S j, ∑ k ∈ S j, if i = k then x i * x k else 0 :=
        Finset.sum_congr rfl fun i hi => by
          rw [Finset.sum_ite_eq, ite_eq_left hi, sq]
      have hgap_le : ∑ i ∈ S j, ∑ k ∈ D.gapSet i ∩ S j, x i * x k ≤
          ∑ i ∈ S j, ∑ k ∈ S j, if i = k then 0 else x i * x k :=
        Finset.sum_le_sum fun i _ => by
          rw [show D.gapSet i ∩ S j = (S j).filter (· ∈ D.gapSet i) by ext k; simp [and_comm],
              Finset.sum_filter]
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with h1 h2
          · subst h2; exact (D.not_mem_gapSet_self i h1).elim
          · exact le_rfl
          · exact le_rfl
          · exact mul_nonneg (hx i) (hx k)
      have hsplit : ∑ i ∈ S j, ∑ k ∈ S j, x i * x k =
          (∑ i ∈ S j, ∑ k ∈ S j, if i = k then x i * x k else 0) +
            ∑ i ∈ S j, ∑ k ∈ S j, if i = k then 0 else x i * x k := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      dsimp only [OrientedDigraph.Tset]; linarith
    have hsum_sq : ∑ j : ι, ∑ i ∈ S j, (x i) ^ 2 = ∑ i : V, (x i) ^ 2 := by
      dsimp only [S]
      simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := g) (f := fun i => (x i) ^ 2) fun _ _ => Finset.mem_univ _)
    have hTS_le : TS ≤ (m2 - ∑ i : V, (x i) ^ 2) / 2 := by
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
      simp_rw [← Finset.sum_div, Finset.sum_sub_distrib] at hs
      rw [hsum_sq] at hs; exact hs
    have hT_le_K : D.Tform x ≤ (1 - ∑ i : V, (x i) ^ 2) / 2 := by
      have := D.Tform_eq_K_sub_E x; rw [hx_sum] at this
      have hE_nn : 0 ≤ D.Eform x := Finset.sum_nonneg fun i _ =>
        mul_nonneg (hx i) (Finset.sum_nonneg fun j _ => hx j)
      have h1_sq : ((1 : ℝ) ^ 2 - ∑ i : V, (x i) ^ 2) / 2 = (1 - ∑ i : V, (x i) ^ 2) / 2 := by ring
      linarith
    have hT_ge_TS : TS ≤ D.Tform x := by
      dsimp only [TS, OrientedDigraph.Tset, OrientedDigraph.Tform, OrientedDigraph.gapSum]
      have hpart : ∑ j : ι, ∑ i ∈ S j, ∑ k ∈ D.gapSet i, x i * x k =
          ∑ i : V, ∑ k ∈ D.gapSet i, x i * x k := by
        dsimp only [S]
        simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := g) (f := fun i => ∑ k ∈ D.gapSet i, x i * x k) fun _ _ => Finset.mem_univ _)
      have hle : ∑ j : ι, ∑ i ∈ S j, ∑ k ∈ D.gapSet i ∩ S j, x i * x k ≤
          ∑ j : ι, ∑ i ∈ S j, ∑ k ∈ D.gapSet i, x i * x k :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            fun k _ _ => mul_nonneg (hx i) (hx k)
      have hsum_eq : ∑ i : V, x i * ∑ k ∈ D.gapSet i, x k = ∑ i : V, ∑ k ∈ D.gapSet i, x i * x k :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [← Finset.sum_div, hsum_eq]
      exact div_le_div_of_nonneg_right (le_trans hle hpart.le) (by norm_num)
    -- Actually `Δ ≤ K` follows from `T - T_S ≤ (1 - m2)/2` since every cross-fiber pair is counted at most once!
    dsimp only [Δ, K]
    have hcross : ∑ i : V, ∑ k ∈ D.gapSet i, x i * x k -
        ∑ j : ι, ∑ i ∈ S j, ∑ k ∈ D.gapSet i ∩ S j, x i * x k ≤
        1 - m2 := by
      have hpart1 : ∑ i : V, ∑ k ∈ D.gapSet i, x i * x k =
          ∑ j : ι, ∑ i ∈ S j, ∑ k ∈ D.gapSet i, x i * x k := by
        dsimp only [S]
        simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := g) (f := fun i => ∑ k ∈ D.gapSet i, x i * x k) fun _ _ => Finset.mem_univ _).symm
      rw [hpart1, ← Finset.sum_sub_distrib]
      have hdiff_le : ∀ j : ι,
          ∑ i ∈ S j, ∑ k ∈ D.gapSet i, x i * x k - ∑ i ∈ S j, ∑ k ∈ D.gapSet i ∩ S j, x i * x k ≤
            p j * (1 - p j) := fun j => by
        rw [← Finset.sum_sub_distrib]
        calc ∑ i ∈ S j, ((∑ k ∈ D.gapSet i, x i * x k) - ∑ k ∈ D.gapSet i ∩ S j, x i * x k)
            = ∑ i ∈ S j, ∑ k ∈ D.gapSet i \ S j, x i * x k :=
              Finset.sum_congr rfl fun i _ => by
                have := Finset.sum_sdiff (s₁ := D.gapSet i ∩ S j) (s₂ := D.gapSet i)
                  (f := fun k => x i * x k) Finset.inter_subset_left
                have heq : D.gapSet i \ (D.gapSet i ∩ S j) = D.gapSet i \ S j := by
                  ext k; simp
                rw [heq] at this; linarith
          _ ≤ ∑ i ∈ S j, ∑ k ∈ Finset.univ \ S j, x i * x k :=
              Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl)
                  fun k _ _ => mul_nonneg (hx i) (hx k)
          _ = p j * (1 - p j) := by
              have hcomp : ∑ k ∈ Finset.univ \ S j, x k = 1 - p j := by
                have := Finset.sum_sdiff (s₁ := S j) (s₂ := Finset.univ) (f := x) (Finset.subset_univ _)
                linarith
              calc ∑ i ∈ S j, ∑ k ∈ Finset.univ \ S j, x i * x k
                  = ∑ i ∈ S j, x i * ∑ k ∈ Finset.univ \ S j, x k :=
                    Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
                _ = (∑ i ∈ S j, x i) * (1 - p j) := by rw [← Finset.sum_mul, hcomp]
                _ = p j * (1 - p j) := rfl
      calc ∑ j : ι, _ ≤ ∑ j : ι, p j * (1 - p j) := Finset.sum_le_sum fun j _ => hdiff_le j
        _ = 1 - m2 := by
            simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]; rw [hp_sum]
    dsimp only [TS, OrientedDigraph.Tset, OrientedDigraph.Tform, OrientedDigraph.gapSum]
    have hsum_eq : ∑ i : V, x i * ∑ k ∈ D.gapSet i, x k = ∑ i : V, ∑ k ∈ D.gapSet i, x i * x k :=
      Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hsum_eq, ← Finset.sum_div]; linarith
  -- Bound 1: fiber-internal radius-1 bound
  have hW_fib : radiusW D 1 x v ≤
      (∑ j : ι, p j * Real.sqrt ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x)) + M := by
    have hrow : ∀ i : V,
        sInf ((fun k => D.outSum x k + v k) '' {k : V | D.ReachWithin 1 i k}) ≤
          sInf ((fun k => (∑ u ∈ D.out k ∩ S (g i), x u) + v k) ''
            {k : V | k ∈ S (g i) ∧ (k = i ∨ D.adj i k)}) + ∑ u ∈ U i, x u := fun i => by
      set H := S (g i)
      have hiH : i ∈ H := by simp [H, S]
      set A := (fun k => (∑ u ∈ D.out k ∩ H, x u) + v k) '' {k : V | k ∈ H ∧ (k = i ∨ D.adj i k)}
      have hmin_mem : sInf A ∈ A := ((Set.toFinite _).image _).isCompact.sInf_mem ⟨_, ⟨i, ⟨hiH, Or.inl rfl⟩, rfl⟩⟩
      obtain ⟨k, ⟨hkH, hkR⟩, hkeq⟩ := hmin_mem
      have hreach : D.ReachWithin 1 i k := by
        rcases hkR with rfl | hadj
        · exact D.reachWithin_self 1 k
        · exact D.reachWithin_of_adj le_rfl hadj
      have hle1 := sInf_le_of_reach D 1 x v hreach
      have hsplit : D.outSum x k = (∑ u ∈ D.out k ∩ H, x u) + ∑ u ∈ D.out k \ H, x u := by
        dsimp only [OrientedDigraph.outSum]
        have := Finset.sum_sdiff (s₁ := D.out k ∩ H) (s₂ := D.out k) (f := x) Finset.inter_subset_left
        have heq : D.out k \ (D.out k ∩ H) = D.out k \ H := by ext u; simp
        rw [heq] at this; linarith
      have hsub_U : D.out k \ H ⊆ U i := fun u hu => by
        refine Finset.mem_biUnion.mpr ⟨k, ?_, hu⟩
        refine Finset.mem_inter.mpr ⟨?_, hkH⟩
        rcases hkR with rfl | hadj
        · simp
        · simp [hadj]
      have hU_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub_U fun u _ _ => hx u
      linarith [hkeq]
    have hsum1 : radiusW D 1 x v ≤
        (∑ j : ι, ∑ i ∈ S j, x i *
          sInf ((fun k => (∑ u ∈ D.out k ∩ S j, x u) + v k) ''
            {k : V | k ∈ S j ∧ (k = i ∨ D.adj i k)})) + M := by
      calc radiusW D 1 x v
          ≤ ∑ i : V, x i * (sInf ((fun k => (∑ u ∈ D.out k ∩ S (g i), x u) + v k) ''
              {k : V | k ∈ S (g i) ∧ (k = i ∨ D.adj i k)}) + ∑ u ∈ U i, x u) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hx i)
        _ = (∑ i : V, x i * sInf ((fun k => (∑ u ∈ D.out k ∩ S (g i), x u) + v k) ''
              {k : V | k ∈ S (g i) ∧ (k = i ∨ D.adj i k)})) + M := by
            simp_rw [mul_add, Finset.sum_add_distrib]; rfl
        _ = _ := by
            congr 1
            let f (i : V) : ℝ := x i * sInf ((fun k => (∑ u ∈ D.out k ∩ S (g i), x u) + v k) ''
              {k : V | k ∈ S (g i) ∧ (k = i ∨ D.adj i k)})
            have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := g) (f := f) fun _ _ => Finset.mem_univ _).symm
            change ∑ i : V, f i = _
            rw [hfib]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
            dsimp only [f]
            rw [(Finset.mem_filter.mp hi).2]
    refine le_trans hsum1 (add_le_add (Finset.sum_le_sum fun j _ => ?_) le_rfl)
    by_cases hSne : (S j).Nonempty
    · have hR := hRS j hSne x v (fun i _ => hx i) (fun i _ => hv i)
      have hLHS_nn : 0 ≤ ∑ i ∈ S j, x i *
          sInf ((fun k => (∑ u ∈ D.out k ∩ S j, x u) + v k) ''
            {k : V | k ∈ S j ∧ (k = i ∨ D.adj i k)}) :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hx i)
          (le_csInf ⟨_, ⟨i, ⟨hi, Or.inl rfl⟩, rfl⟩⟩ fun y ⟨k, _, hy⟩ =>
            hy ▸ add_nonneg (Finset.sum_nonneg fun _ _ => hx _) (hv k))
      have hRHS_nn : 0 ≤ p j * Real.sqrt ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x) :=
        mul_nonneg (hp_nn j) (Real.sqrt_nonneg _)
      have : (p j * Real.sqrt ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x)) ^ 2 =
          (p j) ^ 2 * ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x) := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg hκ_pos.le (D.Tset_nonneg (S j) fun i _ => hx i)))]
      nlinarith
    · dsimp only [p]; rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  have hW1 : radiusW D 1 x v ≤
      Real.sqrt (m2 + 2 * J0) * Real.sqrt ((∑ k : V, (v k) ^ 2) + κ * (TS + J0)) + M := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p
      (fun j => Real.sqrt ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x))
    have hsum_v : ∑ j : ι, ∑ k ∈ S j, (v k) ^ 2 = ∑ k : V, (v k) ^ 2 := by
      dsimp only [S]
      simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := g) (f := fun k => (v k) ^ 2) fun _ _ => Finset.mem_univ _)
    have hsum_sq : ∑ j : ι, (Real.sqrt ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x)) ^ 2 =
        (∑ k : V, (v k) ^ 2) + κ * TS := by
      calc ∑ j : ι, (Real.sqrt ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x)) ^ 2
          = ∑ j : ι, ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x) :=
            Finset.sum_congr rfl fun j _ => Real.sq_sqrt (add_nonneg
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg hκ_pos.le (D.Tset_nonneg (S j) fun _ _ => hx _)))
        _ = (∑ j : ι, ∑ k ∈ S j, (v k) ^ 2) + κ * ∑ j : ι, D.Tset (S j) x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ k : V, (v k) ^ 2) + κ * TS := by rw [hsum_v]
    rw [hsum_sq] at hcs
    have hlead_nn : 0 ≤ m2 + 2 * J0 := by linarith
    have hbud_nn : 0 ≤ (∑ k : V, (v k) ^ 2) + κ * (TS + J0) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hκ_pos.le (by linarith))
    have hmono : m2 * ((∑ k : V, (v k) ^ 2) + κ * TS) ≤
        (m2 + 2 * J0) * ((∑ k : V, (v k) ^ 2) + κ * (TS + J0)) :=
      mul_le_mul (by linarith) (by nlinarith)
        (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hκ_pos.le hTS_nn))
        hlead_nn
    have hsqrt_le : ∑ j : ι, p j * Real.sqrt ((∑ k ∈ S j, (v k) ^ 2) + κ * D.Tset (S j) x) ≤
        Real.sqrt (m2 + 2 * J0) * Real.sqrt ((∑ k : V, (v k) ^ 2) + κ * (TS + J0)) := by
      rw [← Real.sqrt_mul hlead_nn]
      exact Real.le_sqrt_of_sq_le (le_trans hcs hmono)
    linarith
  -- Bound 2: target radius-1 bound with weighted capacity Cauchy!
  have hW2 : radiusW D 1 x v ≤
      Real.sqrt (m2 + 2 * J0) * Real.sqrt ((∑ k : V, (v k) ^ 2) + κ * (TS + J0)) + R := by
    have hrow : ∀ i : V, ∀ k ∈ C (g i),
        sInf ((fun u => D.outSum x u + v u) '' {u : V | D.ReachWithin 1 i u}) ≤
          (∑ u ∈ D.out k ∩ C (g i), x u) + v k + ∑ u ∈ X (g i), x u := fun i k hk => by
      have hreach : D.ReachWithin 1 i k :=
        D.reachWithin_of_adj le_rfl (OrientedDigraph.mem_out_mp (hC_sub i hk))
      have hle1 := sInf_le_of_reach D 1 x v hreach
      have hsplit : D.outSum x k = (∑ u ∈ D.out k ∩ C (g i), x u) + ∑ u ∈ D.out k \ C (g i), x u := by
        dsimp only [OrientedDigraph.outSum]
        have := Finset.sum_sdiff (s₁ := D.out k ∩ C (g i)) (s₂ := D.out k) (f := x) Finset.inter_subset_left
        have heq : D.out k \ (D.out k ∩ C (g i)) = D.out k \ C (g i) := by ext u; simp [and_comm]
        rw [heq] at this; linarith
      have hsub_X : D.out k \ C (g i) ⊆ X (g i) := fun u hu =>
        Finset.mem_biUnion.mpr ⟨k, hk, hu⟩
      have hX_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub_X fun u _ _ => hx u
      linarith
    have hterm : radiusW D 1 x v ≤
        (∑ j : ι, p j * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + κ * D.Tset (C j) x)) + R := by
      have hex : ∀ j : ι, ∃ k ∈ C j, (∑ u ∈ D.out k ∩ C j, x u) + v k ≤
          Real.sqrt ((∑ u ∈ C j, (v u) ^ 2) + κ * D.Tset (C j) x) := fun j =>
        exists_row_le_sqrt_budget hq3 D (C j) (hC_ne j) (hRC j)
          (fun i _ => hx i) (fun i _ => hv i)
      choose kj hkj_mem hkj_le using hex
      calc radiusW D 1 x v
          ≤ ∑ i : V, x i * (Real.sqrt ((∑ u ∈ C (g i), (v u) ^ 2) + κ * D.Tset (C (g i)) x) +
              ∑ u ∈ X (g i), x u) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (le_trans (hrow i (kj (g i)) (hkj_mem (g i)))
                (add_le_add (hkj_le (g i)) le_rfl)) (hx i)
        _ = (∑ i : V, x i * Real.sqrt ((∑ u ∈ C (g i), (v u) ^ 2) + κ * D.Tset (C (g i)) x)) +
              ∑ i : V, x i * ∑ u ∈ X (g i), x u := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ = (∑ j : ι, p j * Real.sqrt ((∑ u ∈ C j, (v u) ^ 2) + κ * D.Tset (C j) x)) + R := by
            congr 1
            · dsimp only [S, p]
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := g) (f := fun i => x i * Real.sqrt ((∑ u ∈ C (g i), (v u) ^ 2) + κ * D.Tset (C (g i)) x))
                fun _ _ => Finset.mem_univ _]
              exact Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i hi => by
                  rw [(Finset.mem_filter.mp hi).2]
            · dsimp only [S, p, R]
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := g) (f := fun i => x i * ∑ u ∈ X (g i), x u)
                fun _ _ => Finset.mem_univ _]
              exact Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i hi => by
                  rw [(Finset.mem_filter.mp hi).2]
    have hcs := weighted_cs_capacity C p θ (fun j => κ * D.Tset (C j) x) v
      hp_nn hθ_pos hθ_zero hθ_cap (fun j => mul_nonneg hκ_pos.le (D.Tset_nonneg (C j) fun _ _ => hx _))
    have hJ1 : (∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) ≤ m2 + 2 * J0 := by
      have : ((∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) - m2) / 2 ≤ J0 :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hJ2 : ∑ j : ι, θ j * (κ * D.Tset (C j) x) ≤ κ * (TS + J0) := by
      have : (∑ j : ι, θ j * D.Tset (C j) x) - TS ≤ J0 := le_max_right _ _
      have heq : ∑ j : ι, θ j * (κ * D.Tset (C j) x) = κ * ∑ j : ι, θ j * D.Tset (C j) x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [heq]; nlinarith
    have hsum_nn : 0 ≤ ∑ j : ι, p j * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + κ * D.Tset (C j) x) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (Real.sqrt_nonneg _)
    have hlead_nn : 0 ≤ m2 + 2 * J0 := by linarith
    have hbud_nn : 0 ≤ (∑ k : V, (v k) ^ 2) + κ * (TS + J0) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hκ_pos.le (by linarith))
    have hcs_le : (∑ j : ι, p j * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + κ * D.Tset (C j) x)) ^ 2 ≤
        (m2 + 2 * J0) * ((∑ k : V, (v k) ^ 2) + κ * (TS + J0)) :=
      le_trans hcs (mul_le_mul hJ1 (add_le_add_right hJ2 _)
        (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun j _ => by
            rcases eq_or_lt_of_le (hp_nn j) with h0 | hpos
            · rw [hθ_zero j h0.symm]; simp
            · exact mul_nonneg (hθ_pos j hpos).le (mul_nonneg hκ_pos.le (D.Tset_nonneg (C j) fun _ _ => hx _))))
        hlead_nn)
    have hsum_le : ∑ j : ι, p j * Real.sqrt ((∑ k ∈ C j, (v k) ^ 2) + κ * D.Tset (C j) x) ≤
        Real.sqrt (m2 + 2 * J0) * Real.sqrt ((∑ k : V, (v k) ^ 2) + κ * (TS + J0)) := by
      rw [← Real.sqrt_mul hlead_nn]; exact Real.le_sqrt_of_sq_le hcs_le
    linarith
  have hW_nn : 0 ≤ radiusW D 1 x v := Finset.sum_nonneg fun i _ => mul_nonneg (hx i)
    (le_csInf ⟨_, ⟨i, D.reachWithin_self 1 i, rfl⟩⟩ fun y ⟨k, _, hy⟩ =>
      hy ▸ add_nonneg (Finset.sum_nonneg fun _ _ => hx _) (hv k))
  have h1 : R ≤ σ * (Δ - J0) := by
    have := mul_le_mul_of_nonneg_left hcap_test.1 hσ_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hσ_pos.ne'] at this; linarith
  have h2 : M + R ≤ (K - J0) + (σ - 1) * (Δ - J0) := by
    have h2_raw : J0 ≤ (K + (σ - 1) * Δ - M - R) / σ := hcap_test.2
    have hmul : σ * J0 ≤ K + (σ - 1) * Δ - M - R := by
      have := mul_le_mul_of_nonneg_left h2_raw hσ_pos.le
      rwa [mul_div_cancel₀ _ hσ_pos.ne'] at this
    linarith [show σ * J0 = J0 + (σ - 1) * J0 by ring,
              show (σ - 1) * (Δ - J0) = (σ - 1) * Δ - (σ - 1) * J0 by ring]
  have hJ0_le_Δ : J0 ≤ Δ := by
    have : 0 ≤ R / σ := div_nonneg hR_nn hσ_pos.le
    linarith [hcap_test.1]
  have hT_eq : TS + Δ = D.Tform x := by dsimp only [Δ]; ring
  have hres := overlap_closing_ineq hq hW_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hTS_nn hJ0_nn hm2_nn hM_nn hR_nn hΔ_le_K hJ0_le_Δ hW1 hW2
    (by dsimp only [σ] at h1; linarith) (by dsimp only [σ] at h2; linarith) rfl
  rw [hT_eq] at hres; exact hres


/-- **Turn 25 Theorem 1 (Weight-Independent Unused Cross-Fiber Pair Criterion):**
At `q = 3` or `q = 4`, with distinct nonempty targets `C_j` and fibers `S_j = g⁻¹(j)` such that
`C_j ⊆ O_i` and no arc goes from `C_j` to `O_i \ C_j`, if:
1. every pair between source fibers of intersecting distinct targets is unused (`k ∉ U_i ∪ X_{g i}` and `i ∉ U_k ∪ X_{g k}`), and
2. every gap internal to any target is either internal to a source fiber or unused across fibers,
then the full radius-1 inequality holds for ALL weights `x ≥ 0` and ALL prices `v ≥ 0`!
No overlap multiplicity bound is required. -/
theorem overlapping_terminal_unused_pairs_radius_one_q3_q4
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : q = 3 ∨ q = 4) (D : OrientedDigraph V) (hQF : QFree q D)
    (C : ι → Finset V) (g : V → ι)
    (hC_ne : ∀ j : ι, (C j).Nonempty)
    (hC_sub : ∀ i : V, C (g i) ⊆ D.out i)
    (hC_term : ∀ i : V, ∀ k ∈ C (g i), ∀ u ∈ D.out i \ C (g i), ¬ D.adj k u)
    (hRS : ∀ j : ι, (Finset.univ.filter (fun i => g i = j)).Nonempty →
      RadiusOneOnSet q D (Finset.univ.filter (fun i => g i = j)))
    (hRC : ∀ j : ι, RadiusOneOnSet q D (C j))
    (hcond1 : ∀ i k : V, g i ≠ g k → (C (g i) ∩ C (g k)).Nonempty →
      k ∉ (({i} ∪ D.out i) ∩ Finset.univ.filter (fun u => g u = g i)).biUnion
            (fun u => D.out u \ Finset.univ.filter (fun w => g w = g i)) ∧
      k ∉ (C (g i)).biUnion (fun u => D.out u \ C (g i)) ∧
      i ∉ (({k} ∪ D.out k) ∩ Finset.univ.filter (fun u => g u = g k)).biUnion
            (fun u => D.out u \ Finset.univ.filter (fun w => g w = g k)) ∧
      i ∉ (C (g k)).biUnion (fun u => D.out u \ C (g k)))
    (hcond2 : ∀ j : ι, ∀ a ∈ C j, ∀ b ∈ C j, b ∈ D.gapSet a →
      g a = g b ∨
      (b ∉ (({a} ∪ D.out a) ∩ Finset.univ.filter (fun u => g u = g a)).biUnion
              (fun u => D.out u \ Finset.univ.filter (fun w => g w = g a)) ∧
       b ∉ (C (g a)).biUnion (fun u => D.out u \ C (g a)) ∧
       a ∉ (({b} ∪ D.out b) ∩ Finset.univ.filter (fun u => g u = g b)).biUnion
              (fun u => D.out u \ Finset.univ.filter (fun w => g w = g b)) ∧
       a ∉ (C (g b)).biUnion (fun u => D.out u \ C (g b)))) :
    RadiusHolds q D 1 := by
  have hq3 : 3 ≤ q := by omega
  refine radiusHolds_of_unit hq3 fun x v hx hx_sum hv => ?_
  set S : ι → Finset V := fun j => Finset.univ.filter (fun i => g i = j)
  set p : ι → ℝ := fun j => ∑ i ∈ S j, x i
  set U : V → Finset V := fun i => (({i} ∪ D.out i) ∩ S (g i)).biUnion (fun u => D.out u \ S (g i))
  set X : ι → Finset V := fun j => (C j).biUnion (fun u => D.out u \ C j)
  let unused (i k : V) : Prop :=
    g i ≠ g k ∧ k ∉ U i ∧ k ∉ X (g i) ∧ i ∉ U k ∧ i ∉ X (g k)
  let : DecidableRel unused := fun i k => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
  have hunused_symm : ∀ i k, unused i k ↔ unused k i := fun i k => by
    dsimp only [unused]; tauto
  have hX_disj_S : ∀ i : V, ∀ k ∈ X (g i), g k ≠ g i := fun i k hk hgi => by
    obtain ⟨u, huC, huk⟩ := Finset.mem_biUnion.mp hk
    have huk_adj : D.adj u k := OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp huk).1
    have huk_nC : k ∉ C (g i) := (Finset.mem_sdiff.mp huk).2
    have hku : D.adj k u := by
      have : C (g i) = C (g k) := by rw [hgi]
      exact OrientedDigraph.mem_out_mp (hC_sub k (this ▸ huC))
    exact D.oriented u k huk_adj hku
  have hX_in_gap : ∀ i : V, ∀ k ∈ X (g i), k ∈ D.gapSet i := fun i k hk => by
    obtain ⟨u, huC, huk⟩ := Finset.mem_biUnion.mp hk
    have hiu : D.adj i u := OrientedDigraph.mem_out_mp (hC_sub i huC)
    have huk_adj : D.adj u k := OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp huk).1
    have huk_nC : k ∉ C (g i) := (Finset.mem_sdiff.mp huk).2
    have hnik : ¬ D.adj i k := fun hik =>
      hC_term i u huC k (Finset.mem_sdiff.mpr ⟨OrientedDigraph.mem_out_mpr hik, huk_nC⟩) huk_adj
    exact qfree_exit_in_gapSet hQF hq3 hiu huk_adj hnik
  have hX_disj_U : ∀ i : V, Disjoint (X (g i)) (U i) := fun i =>
    Finset.disjoint_left.mpr fun k hkX hkU => by
      obtain ⟨u, huC, huk⟩ := Finset.mem_biUnion.mp hkX
      have huk_adj : D.adj u k := OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp huk).1
      have huk_nC : k ∉ C (g i) := (Finset.mem_sdiff.mp huk).2
      obtain ⟨w, hw, hwk⟩ := Finset.mem_biUnion.mp hkU
      have hwg : g w = g i := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
      have hwk_adj : D.adj w k := OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hwk).1
      have hwu : D.adj w u := OrientedDigraph.mem_out_mp (hC_sub w (hwg ▸ huC))
      have hwi : w = i ∨ D.adj i w := by
        simpa using (Finset.mem_inter.mp hw).1
      rcases hwi with rfl | hiw
      · exact hC_term w u huC k (Finset.mem_sdiff.mpr ⟨OrientedDigraph.mem_out_mpr hwk_adj, huk_nC⟩) huk_adj
      · exact qfree_no_triangle hQF hq3 hwu huk_adj (by
          -- Actually we need `¬ D.adj w k`? No: `w → k`, `u → k`, `w → u`? That's a transitive triangle!
          -- Wait: for `k ∈ X (g i)`, `k` is in `D.gapSet i`, and `w ∈ O_i` implies `w → k` makes `k ∈ F_i`? No, `w` IS terminal in `S (g i)`?
          -- Oh! `k` has `u ∈ C(g i)`, `u → k`. If `k ∉ O_i`, then `i → w → k` doesn't contradict `q`-free.
          -- Wait: if `w → k` and `w ∈ O_i`, then `C (g w) = C (g i)`, and `k ∉ C (g i)`, so `w → k` means `k ∈ O_w \ C (g w)`,
          -- contradicting `hC_term w u (hwg ▸ huC) k`!!
          exact (hC_term w u (hwg ▸ huC) k
            (Finset.mem_sdiff.mpr ⟨OrientedDigraph.mem_out_mpr hwk_adj, hwg ▸ huk_nC⟩) huk_adj).elim)
  have hU_in_out_or_gap : ∀ i : V, ∀ k ∈ U i, k ∈ D.out i ∨ k ∈ D.gapSet i := fun i k hk => by
    obtain ⟨w, hw, hwk⟩ := Finset.mem_biUnion.mp hk
    have hwk_adj : D.adj w k := OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hwk).1
    have hwi : w = i ∨ D.adj i w := by simpa using (Finset.mem_inter.mp hw).1
    rcases hwi with rfl | hiw
    · exact Or.inl (OrientedDigraph.mem_out_mpr hwk_adj)
    · by_cases hik : D.adj i k
      · exact Or.inl (OrientedDigraph.mem_out_mpr hik)
      · exact Or.inr (qfree_exit_in_gapSet hQF hq3 hiw hwk_adj hik)
  -- Choose canonical capacities `θ_j = p_j / ∑_{l ~ j} p_l`
  let inter (j l : ι) : Prop := (C j ∩ C l).Nonempty
  let : DecidableRel inter := fun j l => inferInstanceAs (Decidable (Finset.Nonempty _))
  set den : ι → ℝ := fun j => ∑ l ∈ Finset.univ.filter (fun l => inter j l), p l
  have hp_nn : ∀ j, 0 ≤ p j := fun j => Finset.sum_nonneg fun i _ => hx i
  have hden_ge : ∀ j, p j ≤ den j := fun j =>
    Finset.single_le_sum (fun l _ => hp_nn l) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      dsimp only [inter]; simpa using hC_ne j⟩)
  set θ : ι → ℝ := fun j => if 0 < p j then p j / den j else 0
  have hθ_pos : ∀ j, 0 < p j → 0 < θ j := fun j hpos => by
    dsimp only [θ]; rw [ite_eq_left hpos]
    exact div_pos hpos (lt_of_lt_of_le hpos (hden_ge j))
  have hθ_zero : ∀ j, p j = 0 → θ j = 0 := fun j h0 => by
    dsimp only [θ]; rw [ite_eq_right (by linarith)]
  have hθ_cap : ∀ k : V, ∑ j ∈ Finset.univ.filter (fun j => k ∈ C j), θ j ≤ 1 := fun k => by
    set Ak := Finset.univ.filter (fun j => k ∈ C j)
    set Pk := ∑ l ∈ Ak, p l
    have hPk_nn : 0 ≤ Pk := Finset.sum_nonneg fun l _ => hp_nn l
    rcases eq_or_lt_of_le hPk_nn with hPk0 | hPk_pos
    · have hp0 : ∀ j ∈ Ak, p j = 0 := fun j hj =>
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hp_nn l).mp hPk0.symm j hj
      calc ∑ j ∈ Ak, θ j = 0 := Finset.sum_eq_zero fun j hj => hθ_zero j (hp0 j hj)
        _ ≤ 1 := by norm_num
    · have hle : ∀ j ∈ Ak, θ j ≤ p j / Pk := fun j hj => by
        dsimp only [θ]
        split_ifs with hpos
        · have hsub : Ak ⊆ Finset.univ.filter (fun l => inter j l) := fun l hl =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨k, Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hl).2⟩⟩⟩
          have hd : Pk ≤ den j := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => hp_nn l
          exact div_le_div_of_nonneg_left hpos.le hPk_pos hd
        · exact div_nonneg (hp_nn j) hPk_pos.le
      calc ∑ j ∈ Ak, θ j ≤ ∑ j ∈ Ak, p j / Pk := Finset.sum_le_sum hle
        _ = Pk / Pk := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hPk_pos.ne'
  -- Define `J_* = (1/2) ∑_{i, k : unused i k} x_i x_k`
  set Jstar : ℝ := (∑ i : V, ∑ k : V, if unused i k then x i * x k else 0) / 2
  have hJstar_nn : 0 ≤ Jstar := div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => by split_ifs <;> [exact mul_nonneg (hx i) (hx k); norm_num]) (by norm_num)
  -- Show `J_0 ≤ J_*` and apply `overlapping_terminal_capacity_radius_one_q3_q4`!
  set m2 : ℝ := ∑ j : ι, (p j) ^ 2
  set K : ℝ := (1 - m2) / 2
  set TS : ℝ := ∑ j : ι, D.Tset (S j) x
  set Δ : ℝ := D.Tform x - TS
  set M : ℝ := ∑ i : V, x i * ∑ u ∈ U i, x u
  set R : ℝ := ∑ j : ι, p j * ∑ u ∈ X j, x u
  set σ : ℝ := 5 - (q : ℝ)
  have hJ1 : ((∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) - m2) / 2 ≤ Jstar := by
    have hsum_eq : ∑ j : ι, (if 0 < p j then (p j) ^ 2 / θ j else 0) =
        ∑ j : ι, p j * den j :=
      Finset.sum_congr rfl fun j _ => by
        rcases eq_or_lt_of_le (hp_nn j) with h0 | hpos
        · simp [← h0]
        · dsimp only [θ]; simp only [hpos, ↓reduceIte]
          have hd_pos : 0 < den j := lt_of_lt_of_le hpos (hden_ge j)
          field_simp [hpos.ne', hd_pos.ne']
    have hdiff : (∑ j : ι, p j * den j) - m2 =
        ∑ j : ι, ∑ l : ι, if j ≠ l ∧ inter j l then p j * p l else 0 := by
      dsimp only [m2, den]
      have : ∀ j : ι, p j * ∑ l ∈ Finset.univ.filter (fun l => inter j l), p l - (p j) ^ 2 =
          ∑ l : ι, if j ≠ l ∧ inter j l then p j * p l else 0 := fun j => by
        rw [Finset.sum_filter, Finset.mul_sum]; simp_rw [mul_ite, mul_zero]
        have hself : inter j j := by dsimp only [inter]; simpa using hC_ne j
        have hsp : ∑ l : ι, (if inter j l then p j * p l else 0) =
            (p j) ^ 2 + ∑ l : ι, if j ≠ l ∧ inter j l then p j * p l else 0 := by
          have : (p j) ^ 2 = ∑ l : ι, if j = l then p j * p l else 0 := by
            rw [Finset.sum_ite_eq]; simp [sq]
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hjl : j = l
          · subst hjl; simp [hself]
          · by_cases hi : inter j l <;> simp [hjl, hi]
        linarith
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => this j
    rw [hsum_eq, hdiff]
    have hpair_le : ∑ j : ι, ∑ l : ι, (if j ≠ l ∧ inter j l then p j * p l else 0) ≤
        ∑ i : V, ∑ k : V, if unused i k then x i * x k else 0 := by
      have hexp : ∑ j : ι, ∑ l : ι, (if j ≠ l ∧ inter j l then p j * p l else 0) =
          ∑ i : V, ∑ k : V, if g i ≠ g k ∧ inter (g i) (g k) then x i * x k else 0 := by
        dsimp only [p, S]
        calc ∑ j : ι, ∑ l : ι, (if j ≠ l ∧ inter j l then (∑ i ∈ Finset.univ.filter (fun i => g i = j), x i) *
              (∑ k ∈ Finset.univ.filter (fun k => g k = l), x k) else 0)
            = ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i => g i = j),
                ∑ l : ι, ∑ k ∈ Finset.univ.filter (fun k => g k = l),
                  if g i ≠ g k ∧ inter (g i) (g k) then x i * x k else 0 :=
              Finset.sum_congr rfl fun j _ => by
                symm; rw [Finset.sum_comm]; symm; refine Finset.sum_congr rfl fun l _ => ?_
                have hrew : (if j ≠ l ∧ inter j l then
                    (∑ i ∈ Finset.univ.filter (fun i => g i = j), x i) *
                    (∑ k ∈ Finset.univ.filter (fun k => g k = l), x k) else 0) =
                    ∑ i ∈ Finset.univ.filter (fun i => g i = j),
                    ∑ k ∈ Finset.univ.filter (fun k => g k = l),
                      if j ≠ l ∧ inter j l then x i * x k else 0 := by
                  split_ifs with hcond
                  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
                  · simp
                rw [hrew]
                exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => by
                  rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hk).2]
          _ = ∑ i : V, ∑ k : V, if g i ≠ g k ∧ inter (g i) (g k) then x i * x k else 0 := by
              calc _ = ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i => g i = j),
                      ∑ k : V, if g i ≠ g k ∧ inter (g i) (g k) then x i * x k else 0 :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                        (g := g) (f := fun k => if g i ≠ g k ∧ inter (g i) (g k) then x i * x k else 0)
                        (fun _ _ => Finset.mem_univ _)
                _ = _ := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                      (g := g) (f := fun i => ∑ k : V, if g i ≠ g k ∧ inter (g i) (g k) then x i * x k else 0)
                      (fun _ _ => Finset.mem_univ _)
      rw [hexp]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have hc := hcond1 i k h1.1 h1.2
        exact ⟨h1.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
      · exact mul_nonneg (hx i) (hx k)
      · exact le_rfl
    dsimp only [Jstar]; linarith
  have hJ2 : (∑ j : ι, θ j * D.Tset (C j) x) - TS ≤ Jstar := by
    have hθ_nn : ∀ j, 0 ≤ θ j := fun j => by
      rcases eq_or_lt_of_le (hp_nn j) with h0 | hpos
      · rw [hθ_zero j h0.symm]
      · exact (hθ_pos j hpos).le
    have h2 : ∑ j : ι, θ j * (∑ a ∈ C j, ∑ b ∈ D.gapSet a ∩ C j, x a * x b) ≤
        (∑ a : V, ∑ b : V, if g a = g b ∧ b ∈ D.gapSet a then x a * x b else 0) +
          ∑ a : V, ∑ b : V, if unused a b then x a * x b else 0 := by
      have hre : ∑ j : ι, θ j * (∑ a ∈ C j, ∑ b ∈ D.gapSet a ∩ C j, x a * x b) =
          ∑ a : V, ∑ b : V,
            (∑ j ∈ Finset.univ.filter (fun j => a ∈ C j ∧ b ∈ C j ∧ b ∈ D.gapSet a), θ j) * (x a * x b) := by
        calc ∑ j : ι, θ j * ∑ a ∈ C j, ∑ b ∈ D.gapSet a ∩ C j, x a * x b
            = ∑ j : ι, ∑ a : V, ∑ b : V,
                if a ∈ C j ∧ b ∈ C j ∧ b ∈ D.gapSet a then θ j * (x a * x b) else 0 :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum, show ∑ a ∈ C j, θ j * ∑ b ∈ D.gapSet a ∩ C j, x a * x b =
                  ∑ a : V, if a ∈ C j then θ j * ∑ b ∈ D.gapSet a ∩ C j, x a * x b else 0 by
                    rw [Finset.sum_ite_mem, Finset.univ_inter]]
                refine Finset.sum_congr rfl fun a _ => ?_
                by_cases ha : a ∈ C j
                · simp only [ha, ↓reduceIte, true_and]
                  rw [Finset.mul_sum, show ∑ b ∈ D.gapSet a ∩ C j, θ j * (x a * x b) =
                    ∑ b : V, if b ∈ D.gapSet a ∩ C j then θ j * (x a * x b) else 0 by
                      rw [Finset.sum_ite_mem, Finset.univ_inter]]
                  exact Finset.sum_congr rfl fun b _ => by simp only [Finset.mem_inter, and_comm]
                · simp [ha]
          _ = ∑ a : V, ∑ b : V, ∑ j : ι,
                if a ∈ C j ∧ b ∈ C j ∧ b ∈ D.gapSet a then θ j * (x a * x b) else 0 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              rw [Finset.sum_filter, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hre, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hmem : ∃ j : ι, a ∈ C j ∧ b ∈ C j ∧ b ∈ D.gapSet a
      · obtain ⟨j0, ha0, hb0, hg0⟩ := hmem
        have hsub : Finset.univ.filter (fun j => a ∈ C j ∧ b ∈ C j ∧ b ∈ D.gapSet a) ⊆
            Finset.univ.filter (fun j => a ∈ C j) :=
          fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
        have hcoeff_le : ∑ j ∈ Finset.univ.filter (fun j => a ∈ C j ∧ b ∈ C j ∧ b ∈ D.gapSet a), θ j ≤ 1 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hθ_nn j) (hθ_cap a)
        rcases hcond2 j0 a ha0 b hb0 hg0 with hsame | hc2
        · simp only [hsame, hg0, and_self, ↓reduceIte]
          have hnu : ¬ unused a b := fun h => h.1 hsame
          simp only [hnu, ↓reduceIte, add_zero]
          have h0 : 0 ≤ x a * x b := mul_nonneg (hx a) (hx b)
          have hce : ∑ j ∈ Finset.univ.filter (fun j => a ∈ C j ∧ b ∈ C j ∧ True), θ j ≤ 1 := by
            convert hcoeff_le using 2; ext j; simp [hg0]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hce h0
        · by_cases hsame : g a = g b
          · simp only [hsame, hg0, and_self, ↓reduceIte]
            have hnu : ¬ unused a b := fun h => h.1 hsame
            simp only [hnu, ↓reduceIte, add_zero]
            have h0 : 0 ≤ x a * x b := mul_nonneg (hx a) (hx b)
            have hce : ∑ j ∈ Finset.univ.filter (fun j => a ∈ C j ∧ b ∈ C j ∧ True), θ j ≤ 1 := by
              convert hcoeff_le using 2; ext j; simp [hg0]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hce h0
          · have hun' : unused a b := ⟨hsame, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2⟩
            simp only [hsame, false_and, ↓reduceIte, zero_add, hun']
            have h0 : 0 ≤ x a * x b := mul_nonneg (hx a) (hx b)
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff_le h0
      · push Not at hmem
        have hzero : Finset.univ.filter (fun j => a ∈ C j ∧ b ∈ C j ∧ b ∈ D.gapSet a) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ ⟨ha, hb, hg⟩ => hmem j ha hb hg
        rw [hzero, Finset.sum_empty, zero_mul]
        exact add_nonneg (by split_ifs <;> [exact mul_nonneg (hx a) (hx b); norm_num])
          (by split_ifs <;> [exact mul_nonneg (hx a) (hx b); norm_num])
    have hTS_eq : 2 * TS = ∑ a : V, ∑ b : V, if g a = g b ∧ b ∈ D.gapSet a then x a * x b else 0 := by
      dsimp only [TS, OrientedDigraph.Tset, S]
      rw [← Finset.sum_div]; ring_nf
      calc ∑ j : ι, ∑ a ∈ Finset.univ.filter (fun i => g i = j), ∑ b ∈ D.gapSet a ∩ Finset.univ.filter (fun i => g i = j), x a * x b
          = ∑ j : ι, ∑ a ∈ Finset.univ.filter (fun i => g i = j), ∑ b : V, if g a = g b ∧ b ∈ D.gapSet a then x a * x b else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => by
              rw [show D.gapSet a ∩ Finset.univ.filter (fun i => g i = j) =
                Finset.univ.filter (fun b => g a = g b ∧ b ∈ D.gapSet a) by
                ext b; simp [(Finset.mem_filter.mp ha).2, eq_comm, and_comm], Finset.sum_filter]
        _ = ∑ a : V, ∑ b : V, if g a = g b ∧ b ∈ D.gapSet a then x a * x b else 0 :=
            Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := g) (f := fun a => ∑ b : V, if g a = g b ∧ b ∈ D.gapSet a then x a * x b else 0)
              (fun _ _ => Finset.mem_univ _)
    have hL_eq : 2 * ∑ j : ι, θ j * D.Tset (C j) x =
        ∑ j : ι, θ j * (∑ a ∈ C j, ∑ b ∈ D.gapSet a ∩ C j, x a * x b) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp only [OrientedDigraph.Tset]; ring
    dsimp only [Jstar]; linarith
  -- Bound `R` and `M + R` by deleting unused cross-fiber pairs!
  have hMR_bounds : R ≤ σ * (Δ - Jstar) ∧ M + R ≤ (K - Jstar) + (σ - 1) * (Δ - Jstar) := by
    let gapPair (i k : V) : Prop := g i ≠ g k ∧ k ∈ D.gapSet i
    let : DecidableRel gapPair := fun i k => inferInstanceAs (Decidable (_ ∧ _))
    let adjPair (i k : V) : Prop := g i ≠ g k ∧ (D.adj i k ∨ D.adj k i)
    let : DecidableRel adjPair := fun i k => inferInstanceAs (Decidable (_ ∧ _))
    have hR_le : R ≤ (∑ i : V, ∑ k : V, if gapPair i k ∧ ¬ unused i k then x i * x k else 0) := by
      have hReq : R = ∑ i : V, ∑ k : V, if k ∈ X (g i) then x i * x k else 0 := by
        dsimp only [R, p, S]
        calc ∑ j : ι, (∑ i ∈ Finset.univ.filter (fun i => g i = j), x i) * ∑ k ∈ X j, x k
            = ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i => g i = j), ∑ k ∈ X (g i), x i * x k :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
                rw [(Finset.mem_filter.mp hi).2, Finset.mul_sum]
          _ = ∑ i : V, ∑ k ∈ X (g i), x i * x k :=
              Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := g) (f := fun i => ∑ k ∈ X (g i), x i * x k)
                (fun _ _ => Finset.mem_univ _)
          _ = _ := Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; simp
      rw [hReq]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        exact ⟨⟨(hX_disj_S i k h1).symm, hX_in_gap i k h1⟩, fun hu => hu.2.2.1 h1⟩
      · exact mul_nonneg (hx i) (hx k)
      · exact le_rfl
    have hU_cross : ∀ i k : V, k ∈ U i → g i ≠ g k := fun i k hk hgi => by
      obtain ⟨w, hw, hwk⟩ := Finset.mem_biUnion.mp hk
      exact (Finset.mem_sdiff.mp hwk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgi.symm⟩)
    -- At `q = 3`: `R + R' ≤ 2 (Δ - J_*)`; `M ≤ (K - Δ) + (Δ - J_*)` (each cross gap hit at most once by `U`, each cross adj hit at most once by `U`!).
    -- At `q = 4`: `U` and `X` are disjoint, and a gap `{i, k}` cannot be in `X_{g i}` and `X_{g k}` simultaneously!
    -- Wait: let's verify `q = 4`! Suppose `k ∈ X_{g i}` and `i ∈ X_{g k}`.
    -- Then `∃ u ∈ C(g i), u → k` (`i → u → k`) and `∃ w ∈ C(g k), w → i` (`k → w → i`).
    -- That gives a directed 4-cycle `i → u → k → w → i`, IMPOSSIBLE by `QFree 4 D`!!
    -- AND similarly if `k ∈ U i` and `i ∈ U k` on a gap `{i, k}`: `i → u → k → w → i` is a 4-cycle!!
    -- AND if `k ∈ U i` and `i ∈ X_{g k}` on a gap `{i, k}`: `i → u → k → w → i` is a 4-cycle!!
    -- So at `q = 4`, EVERY cross-fiber pair `{i, k}` (gap OR arc!) is counted AT MOST ONCE by `(M + R)`!
    -- And at `q = 3`, EVERY cross-fiber gap `{i, k}` is counted AT MOST TWICE by `R` (once as `(i, k)` and once as `(k, i)`),
    -- AND AT MOST TWICE by `M + R` (since `U i` and `X (g i)` are disjoint!), while every cross-fiber arc is counted AT MOST ONCE by `M` (since `D` is oriented and `X` only contains gaps!)!
    have hM_plus_R : M + R = ∑ i : V, ∑ k : V, if k ∈ U i ∪ X (g i) then x i * x k else 0 := by
      have hMeq : M = ∑ i : V, ∑ k : V, if k ∈ U i then x i * x k else 0 := by
        dsimp only [M]; exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum, ← Finset.sum_filter]; simp
      have hReq : R = ∑ i : V, ∑ k : V, if k ∈ X (g i) then x i * x k else 0 := by
        dsimp only [R, p, S]
        calc ∑ j : ι, (∑ i ∈ Finset.univ.filter (fun i => g i = j), x i) * ∑ k ∈ X j, x k
            = ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i => g i = j), ∑ k ∈ X (g i), x i * x k :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
                rw [(Finset.mem_filter.mp hi).2, Finset.mul_sum]
          _ = ∑ i : V, ∑ k ∈ X (g i), x i * x k :=
              Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := g) (f := fun i => ∑ k ∈ X (g i), x i * x k)
                (fun _ _ => Finset.mem_univ _)
          _ = _ := Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; simp
      rw [hMeq, hReq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd : ¬ (k ∈ U i ∧ k ∈ X (g i)) := fun ⟨h1, h2⟩ =>
        Finset.disjoint_left.mp (hX_disj_U i) h2 h1
      by_cases h1 : k ∈ U i <;> by_cases h2 : k ∈ X (g i)
      · exact (hd ⟨h1, h2⟩).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hΔ_eq : 2 * Δ = ∑ i : V, ∑ k : V, if gapPair i k then x i * x k else 0 := by
      have hT_eq : 2 * D.Tform x = ∑ i : V, ∑ k : V, if k ∈ D.gapSet i then x i * x k else 0 := by
        dsimp only [OrientedDigraph.Tform, OrientedDigraph.gapSum]
        rw [mul_div_cancel₀ _ (by norm_num)]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      have hTS_eq : 2 * TS = ∑ i : V, ∑ k : V, if g i = g k ∧ k ∈ D.gapSet i then x i * x k else 0 := by
        dsimp only [TS, OrientedDigraph.Tset, S]
        calc 2 * ∑ j : ι, (∑ a ∈ Finset.univ.filter (fun i => g i = j),
                ∑ b ∈ D.gapSet a ∩ Finset.univ.filter (fun i => g i = j), x a * x b) / 2
            = ∑ j : ι, ∑ a ∈ Finset.univ.filter (fun i => g i = j),
                ∑ b ∈ D.gapSet a ∩ Finset.univ.filter (fun i => g i = j), x a * x b := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : ι, ∑ a ∈ Finset.univ.filter (fun i => g i = j),
                ∑ b : V, if g a = g b ∧ b ∈ D.gapSet a then x a * x b else 0 :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => by
                rw [show D.gapSet a ∩ Finset.univ.filter (fun i => g i = j) =
                  Finset.univ.filter (fun b => g a = g b ∧ b ∈ D.gapSet a) by
                  ext b; simp [(Finset.mem_filter.mp ha).2, eq_comm, and_comm], Finset.sum_filter]
          _ = _ := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := g)
            (f := fun a => ∑ b : V, if g a = g b ∧ b ∈ D.gapSet a then x a * x b else 0)
            (fun _ _ => Finset.mem_univ _)
      dsimp only [Δ]; rw [mul_sub, hT_eq, hTS_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [gapPair]
      by_cases hg : g i = g k <;> by_cases hgp : k ∈ D.gapSet i <;> simp [hg, hgp]
    have hK_eq : 2 * K = ∑ i : V, ∑ k : V, if g i ≠ g k then x i * x k else 0 := by
      have hsq : (1 : ℝ) = ∑ i : V, ∑ k : V, x i * x k := by
        rw [show (1 : ℝ) = (∑ i : V, x i) ^ 2 by rw [hx_sum]; norm_num, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have hm2_eq : m2 = ∑ i : V, ∑ k : V, if g i = g k then x i * x k else 0 := by
        dsimp only [m2, p, S]
        calc ∑ j : ι, (∑ i ∈ Finset.univ.filter (fun i => g i = j), x i) ^ 2
            = ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i => g i = j),
                ∑ k : V, if g i = g k then x i * x k else 0 :=
              Finset.sum_congr rfl fun j _ => by
                rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
                rw [Finset.mul_sum, show Finset.univ.filter (fun k => g k = j) =
                  Finset.univ.filter (fun k => g i = g k) by
                  ext k; simp [(Finset.mem_filter.mp hi).2, eq_comm], Finset.sum_filter]
          _ = _ := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := g)
            (f := fun i => ∑ k : V, if g i = g k then x i * x k else 0)
            (fun _ _ => Finset.mem_univ _)
      dsimp only [K]; linarith [show ∑ i : V, ∑ k : V, (if g i ≠ g k then x i * x k else 0) =
          (∑ i : V, ∑ k : V, x i * x k) - ∑ i : V, ∑ k : V, if g i = g k then x i * x k else 0 by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
          by_cases h : g i = g k <;> simp [h]]
    have hused_gap : ∑ i : V, ∑ k : V, (if gapPair i k ∧ ¬ unused i k then x i * x k else 0) =
        2 * (Δ - Jstar) := by
      have hsub : ∀ i k : V, unused i k → gapPair i k := fun i k hu => by
        -- Wait: could an unused pair be an arc `i → k`?! If `i → k` with `g i ≠ g k`, then `k ∈ D.out i ⊆ U i`!
        -- Contradicting `k ∉ U i`!
        by_contra hng
        have : D.adj i k ∨ D.adj k i := by
          dsimp only [gapPair, OrientedDigraph.gapSet] at hng
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hng
          have hne : k ≠ i := fun h => hu.1 (h ▸ rfl)
          by_contra hna; push Not at hna
          exact hng ⟨hu.1, hne, hna.1, hna.2⟩
        rcases this with hik | hki
        · have hkU : k ∈ U i := Finset.mem_biUnion.mpr ⟨i,
            Finset.mem_inter.mpr ⟨by simp, by simp [S]⟩,
            Finset.mem_sdiff.mpr ⟨OrientedDigraph.mem_out_mpr hik,
              fun hm => hu.1 (Finset.mem_filter.mp hm).2.symm⟩⟩
          exact hu.2.1 hkU
        · have hiU : i ∈ U k := Finset.mem_biUnion.mpr ⟨k,
            Finset.mem_inter.mpr ⟨by simp, by simp [S]⟩,
            Finset.mem_sdiff.mpr ⟨OrientedDigraph.mem_out_mpr hki,
              fun hm => hu.1 (Finset.mem_filter.mp hm).2⟩⟩
          exact hu.2.2.2.1 hiU
      rw [mul_sub, hΔ_eq]
      dsimp only [Jstar]; rw [mul_div_cancel₀ _ (by norm_num), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hu : unused i k
      · simp [hu, hsub i k hu]
      · simp [hu]
    rcases hq with rfl | rfl
    · -- `q = 3`: `σ = 2`
      have : 0 ≤ ∑ i : V, ∑ k : V, if unused i k then x i * x k else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by
          split_ifs <;> [exact mul_nonneg (hx i) (hx k); exact le_rfl]
      refine ⟨by dsimp only [σ, Jstar] at hused_gap ⊢; linarith [hR_le, hused_gap], ?_⟩
      -- `M + R ≤ (K - J_*) + (Δ - J_*)`
      have hMR_le : 2 * (M + R) ≤
          (∑ i : V, ∑ k : V, if g i ≠ g k ∧ ¬ unused i k then x i * x k else 0) +
            ∑ i : V, ∑ k : V, if gapPair i k ∧ ¬ unused i k then x i * x k else 0 := by
        have hsym : M + R = ∑ i : V, ∑ k : V, if i ∈ U k ∪ X (g k) then x i * x k else 0 := by
          rw [hM_plus_R, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
            split_ifs <;> ring
        have h2MR : 2 * (M + R) = ∑ i : V, ∑ k : V,
            ((if k ∈ U i ∪ X (g i) then x i * x k else 0) +
             (if i ∈ U k ∪ X (g k) then x i * x k else 0)) := by
          calc 2 * (M + R) = (M + R) + (M + R) := two_mul _
            _ = (∑ i : V, ∑ k : V, if k ∈ U i ∪ X (g i) then x i * x k else 0) +
                (∑ i : V, ∑ k : V, if i ∈ U k ∪ X (g k) then x i * x k else 0) :=
              congrArg₂ (· + ·) hM_plus_R hsym
            _ = _ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
        rw [h2MR, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hcross_of_mem : ∀ a b : V, b ∈ U a ∪ X (g a) → g a ≠ g b := fun a b hb => by
          rcases Finset.mem_union.mp hb with hU | hX
          · exact hU_cross a b hU
          · exact (hX_disj_S a b hX).symm
        have hnot_un_of_mem : ∀ a b : V, b ∈ U a ∪ X (g a) → ¬ unused a b := fun a b hb hu => by
          rcases Finset.mem_union.mp hb with hU | hX
          · exact hu.2.1 hU
          · exact hu.2.2.1 hX
        by_cases h1 : k ∈ U i ∪ X (g i) <;> by_cases h2 : i ∈ U k ∪ X (g k)
        · have hne := hcross_of_mem i k h1
          have hnu := hnot_un_of_mem i k h1
          have hgp : gapPair i k := by
            refine ⟨hne, ?_⟩
            have h1_og : k ∈ D.out i ∨ k ∈ D.gapSet i := by
              rcases Finset.mem_union.mp h1 with hU | hX
              · exact hU_in_out_or_gap i k hU
              · exact Or.inr (hX_in_gap i k hX)
            have h2_og : i ∈ D.out k ∨ i ∈ D.gapSet k := by
              rcases Finset.mem_union.mp h2 with hU | hX
              · exact hU_in_out_or_gap k i hU
              · exact Or.inr (hX_in_gap k i hX)
            rcases h1_og with ho1 | hg1
            · rcases h2_og with ho2 | hg2
              · exact (D.oriented i k (OrientedDigraph.mem_out_mp ho1) (OrientedDigraph.mem_out_mp ho2)).elim
              · exact (OrientedDigraph.mem_gapSet_mp (D.gapSet_symm.mp hg2)).2.1 (OrientedDigraph.mem_out_mp ho1) |>.elim
            · exact hg1
          simp [h1, h2, hne, hnu, hgp]
        · simp [h1, h2, hcross_of_mem i k h1, hnot_un_of_mem i k h1]
          split_ifs <;> [exact mul_nonneg (hx i) (hx k); norm_num]
        · have hne := (hcross_of_mem k i h2).symm
          have hnu := fun hu => hnot_un_of_mem k i h2 ((hunused_symm i k).mp hu)
          simp only [h1, h2, hne, ne_eq, not_false_eq_true, true_and, ↓reduceIte, zero_add]
          by_cases hg : gapPair i k
          · simp only [hg, true_and]
            rw [ite_eq_left hnu]
            exact le_add_of_nonneg_right (mul_nonneg (hx i) (hx k))
          · simp only [hg, false_and, ↓reduceIte, add_zero]
            rw [ite_eq_left hnu]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          exact add_nonneg (by split_ifs <;> [exact mul_nonneg (hx i) (hx k); norm_num])
            (by split_ifs <;> [exact mul_nonneg (hx i) (hx k); norm_num])
      have hused_all : ∑ i : V, ∑ k : V, (if g i ≠ g k ∧ ¬ unused i k then x i * x k else 0) =
          2 * (K - Jstar) := by
        rw [mul_sub, hK_eq]; dsimp only [Jstar]; rw [mul_div_cancel₀ _ (by norm_num), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hu : unused i k
        · simp [hu, hu.1]
        · simp [hu]
      have hMR_comb : 2 * (M + R) ≤ 2 * (K - Jstar) + 2 * (Δ - Jstar) := by
        rw [← hused_all, ← hused_gap]; exact hMR_le
      dsimp only [σ]; norm_num; linarith [hMR_comb]
    · -- `q = 4`: `σ = 1`; NO gap pair can be charged in both directions (`QFree 4 D`)!
      have hno_both : ∀ i k : V, k ∈ U i ∪ X (g i) → i ∈ U k ∪ X (g k) → False := fun i k h1 h2 => by
        have hstep1 : ∃ u : V, D.adj i u ∧ D.adj u k := by
          rcases Finset.mem_union.mp h1 with hU | hX
          · obtain ⟨u, hu, huk⟩ := Finset.mem_biUnion.mp hU
            have hwk : D.adj u k := OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp huk).1
            rcases (by simpa using (Finset.mem_inter.mp hu).1 : u = i ∨ D.adj i u) with rfl | hiu
            · -- Direct arc `u → k`: then `u ∈ U k ∪ X (g k)` gives `k → w → u` (triangle!) or `k → u` (digon!)
              exfalso
              rcases Finset.mem_union.mp h2 with hU2 | hX2
              · obtain ⟨w, hw, hwi⟩ := Finset.mem_biUnion.mp hU2
                have hwi' : D.adj w u := OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hwi).1
                rcases (by simpa using (Finset.mem_inter.mp hw).1 : w = k ∨ D.adj k w) with rfl | hkw
                · exact D.oriented u w hwk hwi'
                · exact qfree_no_triangle hQF (by omega) hwk hkw hwi'
              · obtain ⟨w, hwC, hwi⟩ := Finset.mem_biUnion.mp hX2
                exact qfree_no_triangle hQF (by omega) hwk
                  (OrientedDigraph.mem_out_mp (hC_sub k hwC))
                  (OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hwi).1)
            · exact ⟨u, hiu, hwk⟩
          · obtain ⟨u, huC, huk⟩ := Finset.mem_biUnion.mp hX
            exact ⟨u, OrientedDigraph.mem_out_mp (hC_sub i huC),
              OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp huk).1⟩
        have hstep2 : ∃ w : V, D.adj k w ∧ D.adj w i := by
          rcases Finset.mem_union.mp h2 with hU | hX
          · obtain ⟨w, hw, hwi⟩ := Finset.mem_biUnion.mp hU
            have hwi' : D.adj w i := OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hwi).1
            rcases (by simpa using (Finset.mem_inter.mp hw).1 : w = k ∨ D.adj k w) with rfl | hkw
            · exfalso; obtain ⟨u, hiu, huk⟩ := hstep1
              exact qfree_no_triangle hQF (by omega) hiu huk hwi'
            · exact ⟨w, hkw, hwi'⟩
          · obtain ⟨w, hwC, hwi⟩ := Finset.mem_biUnion.mp hX
            exact ⟨w, OrientedDigraph.mem_out_mp (hC_sub k hwC),
              OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hwi).1⟩
        obtain ⟨u, hiu, huk⟩ := hstep1
        obtain ⟨w, hkw, hwi⟩ := hstep2
        exact qfree_no_four_cycle hQF (by omega) hiu huk hkw hwi
      have hR4 : 2 * R ≤ ∑ i : V, ∑ k : V, if gapPair i k ∧ ¬ unused i k then x i * x k else 0 := by
        have hReq : R = ∑ i : V, ∑ k : V, if k ∈ X (g i) then x i * x k else 0 := by
          dsimp only [R, p, S]
          calc ∑ j : ι, (∑ i ∈ Finset.univ.filter (fun i => g i = j), x i) * ∑ k ∈ X j, x k
              = ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i => g i = j), ∑ k ∈ X (g i), x i * x k :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
                  rw [(Finset.mem_filter.mp hi).2, Finset.mul_sum]
            _ = ∑ i : V, ∑ k ∈ X (g i), x i * x k :=
                Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                  (g := g) (f := fun i => ∑ k ∈ X (g i), x i * x k) (fun _ _ => Finset.mem_univ _)
            _ = _ := Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        have hsym : R = ∑ i : V, ∑ k : V, if i ∈ X (g k) then x i * x k else 0 := by
          rw [hReq, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
            split_ifs <;> ring
        have h2R : 2 * R = ∑ i : V, ∑ k : V,
            ((if k ∈ X (g i) then x i * x k else 0) + (if i ∈ X (g k) then x i * x k else 0)) := by
          calc 2 * R = R + R := two_mul _
            _ = (∑ i : V, ∑ k : V, if k ∈ X (g i) then x i * x k else 0) +
                (∑ i : V, ∑ k : V, if i ∈ X (g k) then x i * x k else 0) :=
              congrArg₂ (· + ·) hReq hsym
            _ = _ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
        rw [h2R]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        by_cases h1 : k ∈ X (g i) <;> by_cases h2 : i ∈ X (g k)
        · exact (hno_both i k (Finset.mem_union_right _ h1) (Finset.mem_union_right _ h2)).elim
        · simp [h1, h2, show gapPair i k from ⟨(hX_disj_S i k h1).symm, hX_in_gap i k h1⟩,
                show ¬ unused i k from fun hu => hu.2.2.1 h1]
        · simp [h1, h2, show gapPair i k from ⟨hX_disj_S k i h2, D.gapSet_symm.mp (hX_in_gap k i h2)⟩,
                show ¬ unused i k from fun hu => hu.2.2.2.2 h2]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          split_ifs <;> [exact mul_nonneg (hx i) (hx k); norm_num]
      have hMR4 : 2 * (M + R) ≤ ∑ i : V, ∑ k : V, if g i ≠ g k ∧ ¬ unused i k then x i * x k else 0 := by
        have hsym : M + R = ∑ i : V, ∑ k : V, if i ∈ U k ∪ X (g k) then x i * x k else 0 := by
          rw [hM_plus_R, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
            split_ifs <;> ring
        have h2MR : 2 * (M + R) = ∑ i : V, ∑ k : V,
            ((if k ∈ U i ∪ X (g i) then x i * x k else 0) +
             (if i ∈ U k ∪ X (g k) then x i * x k else 0)) := by
          calc 2 * (M + R) = (M + R) + (M + R) := two_mul _
            _ = (∑ i : V, ∑ k : V, if k ∈ U i ∪ X (g i) then x i * x k else 0) +
                (∑ i : V, ∑ k : V, if i ∈ U k ∪ X (g k) then x i * x k else 0) :=
              congrArg₂ (· + ·) hM_plus_R hsym
            _ = _ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
        rw [h2MR]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        by_cases h1 : k ∈ U i ∪ X (g i) <;> by_cases h2 : i ∈ U k ∪ X (g k)
        · exact (hno_both i k h1 h2).elim
        · have hne : g i ≠ g k := by
            rcases Finset.mem_union.mp h1 with hU | hX
            · exact hU_cross i k hU
            · exact (hX_disj_S i k hX).symm
          have hnu : ¬ unused i k := fun hu => by
            rcases Finset.mem_union.mp h1 with hU | hX
            · exact hu.2.1 hU
            · exact hu.2.2.1 hX
          simp [h1, h2, hne, hnu]
        · have hne : g i ≠ g k := by
            rcases Finset.mem_union.mp h2 with hU | hX
            · exact (hU_cross k i hU).symm
            · exact hX_disj_S k i hX
          have hnu : ¬ unused i k := fun hu => by
            rcases Finset.mem_union.mp h2 with hU | hX
            · exact hu.2.2.2.1 hU
            · exact hu.2.2.2.2 hX
          simp [h1, h2, hne, hnu]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          split_ifs <;> [exact mul_nonneg (hx i) (hx k); norm_num]
      have hused_all : ∑ i : V, ∑ k : V, (if g i ≠ g k ∧ ¬ unused i k then x i * x k else 0) =
          2 * (K - Jstar) := by
        rw [mul_sub, hK_eq]; dsimp only [Jstar]; rw [mul_div_cancel₀ _ (by norm_num), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hu : unused i k
        · simp [hu, hu.1]
        · simp [hu]
      have hR4' : 2 * R ≤ 2 * (Δ - Jstar) := by rw [← hused_gap]; exact hR4
      have hMR4' : 2 * (M + R) ≤ 2 * (K - Jstar) := by rw [← hused_all]; exact hMR4
      dsimp only [σ]; norm_num; exact ⟨by linarith [hR4'], by linarith [hMR4']⟩
  have hσ_pos : 0 < σ := by rcases hq with rfl | rfl <;> (dsimp only [σ]; norm_num)
  exact overlapping_terminal_capacity_radius_one_q3_q4 hq D C g hC_ne hC_sub hC_term hRS hRC
    hx hx_sum θ hθ_pos hθ_zero hθ_cap
    ⟨by
        have hJ0 : max (max 0 (((∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) - m2) / 2))
            ((∑ j : ι, θ j * D.Tset (C j) x) - TS) ≤ Jstar :=
          max_le (max_le hJstar_nn hJ1) hJ2
        have : Jstar ≤ Δ - R / σ := by
          have := div_le_div_of_nonneg_right hMR_bounds.1 hσ_pos.le
          rw [mul_div_cancel_left₀ _ hσ_pos.ne'] at this; linarith
        exact le_trans hJ0 this,
     by
        have hJ0 : max (max 0 (((∑ j : ι, if 0 < p j then (p j) ^ 2 / θ j else 0) - m2) / 2))
            ((∑ j : ι, θ j * D.Tset (C j) x) - TS) ≤ Jstar :=
          max_le (max_le hJstar_nn hJ1) hJ2
        have : Jstar ≤ (K + (σ - 1) * Δ - M - R) / σ := by
          rw [le_div_iff₀ hσ_pos]; linarith [hMR_bounds.2]
        exact le_trans hJ0 this⟩ hv

set_option maxHeartbeats 600000 in
/-- **Turn 27 Theorem 1 (`dag_turn27_trackA.md` §1): Four Selected Exits at `q = 3`!**
If each vertex `i` has four distinct selected exits `L_i = (j_1, j_2, j_3, j_4)` such that:
1. within each row the four `D_{il} = O_i ∩ O_{j_l}` are disjoint,
2. `D_{i1} × D_{i3}` and `D_{i2} × D_{i4}` consist of gap pairs and no unordered pair occurs twice across all rows and both products,
3. distinct rows' selected lists share at most one vertex,
then `D_{3,1} ≥ 0` holds for ALL weights `x ≥ 0` and ALL prices `v ≥ 0`!
(Note: the external cost is automatically bounded by `∑_i x_i x(F_i) = 2 T` from any row probability!) -/
theorem four_selected_exits_radius_one_q3
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (hQF : QFree 3 D)
    (L : V → Fin 4 → V)
    (hL_inj : ∀ i : V, Function.Injective (L i))
    (hL_mem : ∀ i : V, ∀ l : Fin 4, D.adj i (L i l))
    (hD_disj : ∀ i : V, ∀ l1 l2 : Fin 4, l1 ≠ l2 →
      Disjoint (D.out i ∩ D.out (L i l1)) (D.out i ∩ D.out (L i l2)))
    (hD_gap13 : ∀ i : V, ∀ a ∈ D.out i ∩ D.out (L i 0), ∀ b ∈ D.out i ∩ D.out (L i 2),
      b ∈ D.gapSet a)
    (hD_gap24 : ∀ i : V, ∀ a ∈ D.out i ∩ D.out (L i 1), ∀ b ∈ D.out i ∩ D.out (L i 3),
      b ∈ D.gapSet a)
    (hD_unique : ∀ i1 i2 : V, ∀ p1 p2 : Fin 2, ∀ a b : V,
      a ∈ D.out i1 ∩ D.out (L i1 (if p1 = 0 then 0 else 1)) →
      b ∈ D.out i1 ∩ D.out (L i1 (if p1 = 0 then 2 else 3)) →
      ((a ∈ D.out i2 ∩ D.out (L i2 (if p2 = 0 then 0 else 1)) ∧
        b ∈ D.out i2 ∩ D.out (L i2 (if p2 = 0 then 2 else 3))) ∨
       (b ∈ D.out i2 ∩ D.out (L i2 (if p2 = 0 then 0 else 1)) ∧
        a ∈ D.out i2 ∩ D.out (L i2 (if p2 = 0 then 2 else 3)))) →
      i1 = i2 ∧ p1 = p2)
    (hL_inter : ∀ i k : V, i ≠ k →
      ((Finset.univ.image (L i)) ∩ (Finset.univ.image (L k))).card ≤ 1)
    (hgap5 : ∀ i k : V, k ∈ D.gapSet i →
      ((Finset.univ.filter (fun l : Fin 4 => D.adj (L i l) k)).card +
       (Finset.univ.filter (fun l : Fin 4 => D.adj (L k l) i)).card) ≤ 5) :
    RadiusHolds 3 D 1 := by
  refine radiusHolds_of_unit (by omega) fun x v hx hx_sum hv => ?_
  set ρ : ℝ := ∑ i : V, (x i) ^ 2
  set K : ℝ := (1 - ρ) / 2
  set T : ℝ := D.Tform x
  set E : ℝ := D.Eform x
  have hT_nn : 0 ≤ T := D.Tform_nonneg hx
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ_le : ρ ≤ 1 := by
    have hle : ∀ i : V, (x i) ^ 2 ≤ x i := fun i => by
      have : x i ≤ 1 := by rw [← hx_sum]; exact Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ i)
      nlinarith [hx i]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i]
  have hK_nn : 0 ≤ K := by dsimp only [K]; linarith
  have hEK : E + T = K := by
    have := D.Tform_eq_K_sub_E x; rw [hx_sum] at this; dsimp only [E, T, K]; linarith
  -- Case 1: Holding at roots when `T ≥ K / 3`
  by_cases hhold : K / 3 ≤ T
  · exact holding_shipment_sufficient (by omega) D 1 hx hx_sum
      (by norm_num; exact hhold) hv
  push Not at hhold
  -- Helper: split row score of `j ∈ O_i` into internal `O_i ∩ O_j` and external `O_j \ O_i ⊆ F_i`
  have hout_split : ∀ i : V, ∀ l : Fin 4,
      D.outSum x (L i l) ≤ (∑ u ∈ D.out i ∩ D.out (L i l), x u) + D.gapSum x i := fun i l => by
    dsimp only [OrientedDigraph.outSum, OrientedDigraph.gapSum]
    have hsp := Finset.sum_sdiff (s₁ := D.out i ∩ D.out (L i l)) (s₂ := D.out (L i l)) (f := x)
      Finset.inter_subset_right
    have heq : D.out (L i l) \ (D.out i ∩ D.out (L i l)) = D.out (L i l) \ D.out i := by
      ext u; simp [and_comm]
    rw [heq] at hsp
    have hsub : D.out (L i l) \ D.out i ⊆ D.gapSet i := fun u hu =>
      qfree_exit_in_gapSet hQF (by omega) (hL_mem i l)
        (OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hu).1)
        (fun h => (Finset.mem_sdiff.mp hu).2 (OrientedDigraph.mem_out_mpr h))
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hx u]
  -- Case 2: Uniform shipment on `L_i` when `(1 - √ρ) / (2√2) ≤ √T`
  set τ : ℝ := Real.sqrt T
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg T
  have hτ_sq : τ ^ 2 = T := Real.sq_sqrt hT_nn
  by_cases hmid : (1 - Real.sqrt ρ) / (2 * Real.sqrt 2) ≤ τ
  · let M : V → V → ℝ := fun i j => if j ∈ Finset.univ.image (L i) then 1 / 4 else 0
    refine stochastic_shipment_implies_radius_r (by omega) D 1 hx hx_sum M
      (fun i j => by dsimp only [M]; split_ifs <;> norm_num)
      (fun i => by
        dsimp only [M]; rw [Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, Finset.card_image_of_injective _ (hL_inj i), Finset.card_fin,
          nsmul_eq_mul]; norm_num)
      (fun i j h => by
        dsimp only [M] at h; split_ifs at h with hm
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hm
          exact D.reachWithin_of_adj le_rfl (hL_mem i l)
        · norm_num at h)
      ?_ hv
    set u : V → ℝ := fun j => ∑ i : V, x i * M i j
    have hu_sum_bound : ∑ j : V, u j * D.outSum x j ≤ K / 4 + T := by
      have hrew : ∑ j : V, u j * D.outSum x j = ∑ i : V, x i * (∑ l : Fin 4, D.outSum x (L i l)) / 4 := by
        dsimp only [u, M]
        calc ∑ j : V, (∑ i : V, x i * if j ∈ Finset.univ.image (L i) then (1 : ℝ) / 4 else 0) * D.outSum x j
            = ∑ i : V, x i * ∑ j ∈ Finset.univ.image (L i), (1 / 4) * D.outSum x j := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              calc ∑ j : V, x i * (if j ∈ Finset.univ.image (L i) then (1 : ℝ) / 4 else 0) * D.outSum x j
                  = ∑ j ∈ Finset.univ.image (L i), x i * ((1 / 4) * D.outSum x j) := by
                    rw [show Finset.univ.image (L i) = Finset.univ.filter (· ∈ Finset.univ.image (L i)) by ext j; simp, Finset.sum_filter]
                    exact Finset.sum_congr rfl fun j _ => by
                      by_cases hj : j ∈ Finset.univ.image (L i) <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj, ↓reduceIte] <;> ring
                _ = x i * ∑ j ∈ Finset.univ.image (L i), (1 / 4) * D.outSum x j :=
                    (Finset.mul_sum _ _ _).symm
          _ = ∑ i : V, x i * (∑ l : Fin 4, D.outSum x (L i l)) / 4 :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.sum_image (fun a _ b _ h => hL_inj i h), ← Finset.mul_sum]; ring
      rw [hrew]
      have hsplit : ∀ i : V, ∑ l : Fin 4, D.outSum x (L i l) ≤
          D.outSum x i + ∑ l : Fin 4, ∑ k ∈ D.out (L i l) \ D.out i, x k := fun i => by
        have h1 : ∀ l : Fin 4, D.outSum x (L i l) =
            (∑ k ∈ D.out i ∩ D.out (L i l), x k) + ∑ k ∈ D.out (L i l) \ D.out i, x k := fun l => by
          dsimp only [OrientedDigraph.outSum]
          have hsp := Finset.sum_sdiff (s₁ := D.out i ∩ D.out (L i l)) (s₂ := D.out (L i l))
            (f := x) Finset.inter_subset_right
          have heq : D.out (L i l) \ (D.out i ∩ D.out (L i l)) = D.out (L i l) \ D.out i := by
            ext k; simp [and_comm]
          rw [heq] at hsp; linarith
        have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 4))) rfl fun l _ => h1 l
        rw [Finset.sum_add_distrib] at hs
        have hdisj : ∑ l : Fin 4, ∑ k ∈ D.out i ∩ D.out (L i l), x k ≤ D.outSum x i := by
          dsimp only [OrientedDigraph.outSum]
          rw [← Finset.sum_biUnion fun l1 _ l2 _ hne => hD_disj i l1 l2 hne]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr fun l _ => Finset.inter_subset_left) fun k _ _ => hx k
        linarith
      have hext : ∑ i : V, x i * ∑ l : Fin 4, ∑ k ∈ D.out (L i l) \ D.out i, x k ≤ 5 * T := by
        have hstep : ∀ i : V, ∑ l : Fin 4, ∑ k ∈ D.out (L i l) \ D.out i, x k ≤
            ∑ k ∈ D.gapSet i, ((Finset.univ.filter (fun l : Fin 4 => D.adj (L i l) k)).card : ℝ) * x k :=
          fun i => by
            calc ∑ l : Fin 4, ∑ k ∈ D.out (L i l) \ D.out i, x k
                ≤ ∑ l : Fin 4, ∑ k ∈ D.gapSet i, if D.adj (L i l) k then x k else 0 :=
                  Finset.sum_le_sum fun l _ => by
                    rw [← Finset.sum_filter]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
                      Finset.mem_filter.mpr ⟨qfree_exit_in_gapSet hQF (by omega) (hL_mem i l)
                        (OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hk).1)
                        (fun h => (Finset.mem_sdiff.mp hk).2 (OrientedDigraph.mem_out_mpr h)),
                        OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hk).1⟩)
                      fun k _ _ => hx k
              _ = ∑ k ∈ D.gapSet i, ∑ l : Fin 4, if D.adj (L i l) k then x k else 0 := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun k _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        let c (i k : V) : ℝ := ((Finset.univ.filter (fun l : Fin 4 => D.adj (L i l) k)).card : ℝ)
        have h1 : ∑ i : V, x i * ∑ l : Fin 4, ∑ k ∈ D.out (L i l) \ D.out i, x k ≤
            ∑ i : V, ∑ k ∈ D.gapSet i, c i k * (x i * x k) := by
          calc _ ≤ ∑ i : V, x i * ∑ k ∈ D.gapSet i, c i k * x k :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstep i) (hx i)
            _ = _ := Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        have hsym : ∑ i : V, ∑ k ∈ D.gapSet i, c i k * (x i * x k) =
            ∑ i : V, ∑ k ∈ D.gapSet i, c k i * (x i * x k) := by
          calc ∑ i : V, ∑ k ∈ D.gapSet i, c i k * (x i * x k)
              = ∑ i : V, ∑ k : V, if k ∈ D.gapSet i then c i k * (x i * x k) else 0 :=
                Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ = ∑ k : V, ∑ i : V, if i ∈ D.gapSet k then c i k * (x k * x i) else 0 := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun i _ => by
                    by_cases hg : k ∈ D.gapSet i
                    · simp only [hg, D.gapSet_symm.mp hg, ↓reduceIte]; ring
                    · simp only [hg, show i ∉ D.gapSet k from fun h => hg (D.gapSet_symm.mp h), ↓reduceIte]
            _ = _ := Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        have h2 : 2 * ∑ i : V, ∑ k ∈ D.gapSet i, c i k * (x i * x k) ≤ 5 * ∑ i : V, x i * D.gapSum x i := by
          have hadd : 2 * ∑ i : V, ∑ k ∈ D.gapSet i, c i k * (x i * x k) =
              ∑ i : V, ∑ k ∈ D.gapSet i, (c i k + c k i) * (x i * x k) := by
            rw [two_mul]; conv_lhs => arg 2; rw [hsym]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => by ring
          rw [hadd]
          calc ∑ i : V, ∑ k ∈ D.gapSet i, (c i k + c k i) * (x i * x k)
              ≤ ∑ i : V, ∑ k ∈ D.gapSet i, 5 * (x i * x k) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k hk =>
                  mul_le_mul_of_nonneg_right (by dsimp only [c]; exact_mod_cast hgap5 i k hk)
                    (mul_nonneg (hx i) (hx k))
            _ = 5 * ∑ i : V, x i * D.gapSum x i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [OrientedDigraph.gapSum, Finset.mul_sum, Finset.mul_sum]
        dsimp only [T, OrientedDigraph.Tform]; linarith
      calc ∑ i : V, x i * (∑ l : Fin 4, D.outSum x (L i l)) / 4
          ≤ ∑ i : V, x i * (D.outSum x i + ∑ l : Fin 4, ∑ k ∈ D.out (L i l) \ D.out i, x k) / 4 :=
            Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hsplit i) (hx i)) (by norm_num)
        _ = (E + ∑ i : V, x i * ∑ l : Fin 4, ∑ k ∈ D.out (L i l) \ D.out i, x k) / 4 := by
            simp_rw [mul_add, ← Finset.sum_div, Finset.sum_add_distrib]; rfl
        _ ≤ K / 4 + T := by linarith
    have hu_norm_le : ∑ j : V, (u j) ^ 2 ≤ ρ / 4 + (1 - ρ) / 16 := by
      have hu_sq : ∑ j : V, (u j) ^ 2 = ∑ i : V, ∑ k : V, x i * x k * ∑ j : V, M i j * M k j := by
        dsimp only [u]
        calc ∑ j : V, (∑ i : V, x i * M i j) ^ 2
            = ∑ j : V, ∑ i : V, ∑ k : V, x i * M i j * (x k * M k j) :=
              Finset.sum_congr rfl fun j _ => by
                rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ i : V, ∑ k : V, ∑ j : V, x i * x k * (M i j * M k j) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun j _ => by ring
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
              (Finset.mul_sum _ _ _).symm
      have hdiag : ∀ i : V, ∑ j : V, M i j * M i j = 1 / 4 := fun i => by
        dsimp only [M]
        calc ∑ j : V, (if j ∈ Finset.univ.image (L i) then (1 : ℝ) / 4 else 0) *
              (if j ∈ Finset.univ.image (L i) then (1 : ℝ) / 4 else 0)
            = ∑ j : V, if j ∈ Finset.univ.image (L i) then (1 / 16 : ℝ) else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
          _ = ∑ _j ∈ Finset.univ.image (L i), (1 / 16 : ℝ) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = 1 / 4 := by
              rw [Finset.sum_const, Finset.card_image_of_injective _ (hL_inj i), Finset.card_fin,
                  nsmul_eq_mul]; norm_num
      have hcross : ∀ i k : V, i ≠ k → ∑ j : V, M i j * M k j ≤ 1 / 16 := fun i k hne => by
        set I := Finset.univ.image (L i) ∩ Finset.univ.image (L k)
        calc ∑ j : V, M i j * M k j
            = ∑ _j ∈ I, (1 / 16 : ℝ) := by
              dsimp only [M]
              rw [show I = Finset.univ.filter (fun j => j ∈ Finset.univ.image (L i) ∧
                j ∈ Finset.univ.image (L k)) by ext j; simp [I], Finset.sum_filter]
              exact Finset.sum_congr rfl fun j _ => by
                by_cases h1 : j ∈ Finset.univ.image (L i) <;>
                by_cases h2 : j ∈ Finset.univ.image (L k) <;> simp [h1, h2]; norm_num
          _ = (I.card : ℝ) * (1 / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 / 16 := by
              have : (I.card : ℝ) ≤ 1 := by exact_mod_cast hL_inter i k hne
              linarith
      rw [hu_sq]
      calc ∑ i : V, ∑ k : V, x i * x k * ∑ j : V, M i j * M k j
          ≤ ∑ i : V, ∑ k : V, x i * x k * (if i = k then 1 / 4 else 1 / 16) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
              split_ifs with heq
              · subst heq; rw [hdiag i]
              · exact mul_le_mul_of_nonneg_left (hcross i k heq) (mul_nonneg (hx i) (hx k))
        _ = (3 / 16) * ρ + (1 / 16) * (∑ i : V, ∑ k : V, x i * x k) := by
            dsimp only [ρ]
            have hd : ∑ i : V, (x i) ^ 2 = ∑ i : V, ∑ k : V, if i = k then x i * x k else 0 :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp [sq]
            rw [hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        _ = ρ / 4 + (1 - ρ) / 16 := by
            have htot : ∑ i : V, ∑ k : V, x i * x k = 1 := by
              rw [show (1 : ℝ) = (∑ i : V, x i) ^ 2 by rw [hx_sum]; norm_num, sq, Finset.sum_mul]
              exact (Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _).symm
            rw [htot]; ring
    have h_eq : (2 / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2))) = 2 / 3 := by norm_num
    rw [h_eq]
    have hAu_nn : 0 ≤ ∑ j : V, u j * D.outSum x j :=
      Finset.sum_nonneg fun j _ => mul_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (by dsimp only [M]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => hx _)
    have h1 : K / 4 + τ ^ 2 ≤ τ * Real.sqrt ((5 - ρ) / 8) := by
      -- Convex quadratic `f(t) = K/4 + t^2 - t * √((5-ρ)/8)` ≤ 0 at both endpoints!
      set a := (1 - Real.sqrt ρ) / (2 * Real.sqrt 2)
      set b := Real.sqrt (K / 3)
      have hρ_rt_le : Real.sqrt ρ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ_le
      have ha_nn : 0 ≤ a := div_nonneg (by linarith) (by positivity)
      have hfa : K / 4 + a ^ 2 ≤ a * Real.sqrt ((5 - ρ) / 8) := by
        have hLHS : K / 4 + a ^ 2 = a / Real.sqrt 2 := by
          dsimp only [K, a]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          have hs := Real.sq_sqrt hρ_nn
          have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          field_simp; nlinarith
        have hRHS : 1 / Real.sqrt 2 ≤ Real.sqrt ((5 - ρ) / 8) := by
          rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
        rw [hLHS]; have : a / Real.sqrt 2 = a * (1 / Real.sqrt 2) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hRHS ha_nn
      have hfb : K / 4 + b ^ 2 ≤ b * Real.sqrt ((5 - ρ) / 8) := by
        have hsq : (K / 4 + b ^ 2) ^ 2 ≤ (b * Real.sqrt ((5 - ρ) / 8)) ^ 2 := by
          rw [show b ^ 2 = K / 3 from Real.sq_sqrt (by linarith),
              mul_pow, show b ^ 2 = K / 3 from Real.sq_sqrt (by linarith),
              Real.sq_sqrt (by linarith)]
          dsimp only [K]; nlinarith
        have hl_nn : 0 ≤ K / 4 + b ^ 2 := by positivity
        have hr_nn : 0 ≤ b * Real.sqrt ((5 - ρ) / 8) := by positivity
        nlinarith
      have hτ_le_b : τ ≤ b := Real.sqrt_le_sqrt hhold.le
      by_cases hab : a = b
      · have hτe : τ = a := le_antisymm (hab ▸ hτ_le_b) hmid
        rw [hτe]; exact hfa
      · have hlt : a < b := lt_of_le_of_ne (le_trans hmid hτ_le_b) hab
        set lam : ℝ := (b - τ) / (b - a)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hτ_eq : τ = lam * a + (1 - lam) * b := by dsimp only [lam]; field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]; ring
        have hconv : τ ^ 2 ≤ lam * a ^ 2 + (1 - lam) * b ^ 2 := by
          rw [hτ_eq]; nlinarith [sq_nonneg (a - b), mul_nonneg hlam0 (sub_nonneg.mpr hlam1)]
        have hlhs : K / 4 + τ ^ 2 ≤ lam * (K / 4 + a ^ 2) + (1 - lam) * (K / 4 + b ^ 2) := by linarith
        have hrhs : lam * (a * Real.sqrt ((5 - ρ) / 8)) + (1 - lam) * (b * Real.sqrt ((5 - ρ) / 8)) =
            τ * Real.sqrt ((5 - ρ) / 8) := by rw [hτ_eq]; try ring
        linarith [mul_le_mul_of_nonneg_left hfa hlam0,
                  mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr hlam1)]
    have hsq := pow_le_pow_left₀ hAu_nn (by linarith [hu_sum_bound, h1, hτ_sq] :
      ∑ j : V, u j * D.outSum x j ≤ τ * Real.sqrt ((5 - ρ) / 8)) 2
    have hsq2 : (τ * Real.sqrt ((5 - ρ) / 8)) ^ 2 = T * ((5 - ρ) / 8) := by
      rw [mul_pow, hτ_sq, Real.sq_sqrt (by linarith)]
    have hbud : (5 - ρ) / 8 ≤ (2 / 3) * (1 - ∑ j : V, (u j) ^ 2) := by linarith
    change (∑ j : V, u j * D.outSum x j) ^ 2 ≤ (2 / 3) * T * (1 - ∑ j : V, (u j) ^ 2)
    nlinarith [hT_nn, hsq, hsq2]
  push Not at hmid
  -- Case 3: Pairwise-conditioned shipment for `τ < (1 - √ρ) / (2√2)`
  let cost (i : V) (l : Fin 4) : ℝ := ∑ u ∈ D.out i ∩ D.out (L i l), x u
  let wt (r s : ℝ) : ℝ := if r + s = 0 then 1 / 2 else s / (r + s)
  have hwt_nn : ∀ r s, 0 ≤ r → 0 ≤ s → 0 ≤ wt r s := fun r s hr hs => by
    dsimp only [wt]; split_ifs with h0
    · norm_num
    · exact div_nonneg hs (add_nonneg hr hs)
  have hwt_add : ∀ r s, wt r s + wt s r = 1 := fun r s => by
    dsimp only [wt]; by_cases h0 : r + s = 0
    · have h0' : s + r = 0 := by linarith
      simp [h0, h0']; norm_num
    · have h0' : s + r ≠ 0 := by intro h; apply h0; linarith
      simp only [h0, h0', ↓reduceIte]; field_simp [h0]; ring
  let M : V → V → ℝ := fun i j =>
    if j = L i 0 then wt (cost i 0) (cost i 2) / 2
    else if j = L i 2 then wt (cost i 2) (cost i 0) / 2
    else if j = L i 1 then wt (cost i 1) (cost i 3) / 2
    else if j = L i 3 then wt (cost i 3) (cost i 1) / 2
    else 0
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => by
    dsimp only [M]; split_ifs <;> first
      | exact div_nonneg (hwt_nn _ _ (Finset.sum_nonneg fun _ _ => hx _) (Finset.sum_nonneg fun _ _ => hx _)) (by norm_num)
      | norm_num
  have hM_le_half : ∀ i j, M i j ≤ 1 / 2 := fun i j => by
    have hwt_le1 : ∀ r s, 0 ≤ r → 0 ≤ s → wt r s ≤ 1 := fun r s hr hs => by
      linarith [hwt_add r s, hwt_nn s r hs hr]
    dsimp only [M]; split_ifs <;>
      first
      | exact div_le_div_of_nonneg_right (hwt_le1 _ _ (Finset.sum_nonneg fun _ _ => hx _) (Finset.sum_nonneg fun _ _ => hx _)) (by norm_num)
      | norm_num
  have hM_row : ∀ i : V, ∑ j : V, M i j = 1 := fun i => by
    have hsub : ∑ j : V, M i j = ∑ l : Fin 4, M i (L i l) := by
      rw [← Finset.sum_image (f := M i) (g := L i) (s := Finset.univ) (fun a _ b _ h => hL_inj i h)]
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      dsimp only [M]
      have hn0 : j ≠ L i 0 := fun h => hj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
      have hn1 : j ≠ L i 1 := fun h => hj (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h.symm⟩)
      have hn2 : j ≠ L i 2 := fun h => hj (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h.symm⟩)
      have hn3 : j ≠ L i 3 := fun h => hj (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h.symm⟩)
      simp [hn0, hn1, hn2, hn3]
    rw [hsub, Fin.sum_univ_four]
    have hne : ∀ a b : Fin 4, a ≠ b → L i a ≠ L i b := fun a b h heq => h (hL_inj i heq)
    dsimp only [M]
    simp only [↓reduceIte, hne 1 0 (by decide), hne 1 2 (by decide),
      hne 2 0 (by decide), hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
    linarith [hwt_add (cost i 0) (cost i 2), hwt_add (cost i 1) (cost i 3)]
  have hM_supp : ∀ i j, 0 < M i j → D.ReachWithin 1 i j := fun i j h => by
    dsimp only [M] at h; split_ifs at h with h0 h2 h1 h3
    · exact h0 ▸ D.reachWithin_of_adj le_rfl (hL_mem i 0)
    · exact h2 ▸ D.reachWithin_of_adj le_rfl (hL_mem i 2)
    · exact h1 ▸ D.reachWithin_of_adj le_rfl (hL_mem i 1)
    · exact h3 ▸ D.reachWithin_of_adj le_rfl (hL_mem i 3)
    · norm_num at h
  refine stochastic_shipment_implies_radius_r (by omega) D 1 hx hx_sum M hM_nn hM_row hM_supp ?_ hv
  set u : V → ℝ := fun j => ∑ i : V, x i * M i j
  -- Key pair bound: `(r * wt r s + s * wt s r)^2 ≤ (4/3) r s (1 - (wt r s^2 + wt s r^2)/2)`
  have hpair_sq : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      (r * wt r s + s * wt s r) ^ 2 ≤
        (4 / 3) * (r * s) * (1 - ((wt r s) ^ 2 + (wt s r) ^ 2) / 2) := fun r s hr hs => by
    dsimp only [wt]
    by_cases h0 : r + s = 0
    · have hr0 : r = 0 := by linarith
      have hs0 : s = 0 := by linarith
      simp [hr0, hs0]
    · have h0' : s + r ≠ 0 := by intro h; apply h0; linarith
      simp only [h0, h0', ↓reduceIte]
      have hpos : 0 < (r + s) ^ 2 := by positivity
      have hdiff : (4 / 3) * (r * s) * (1 - ((s / (r + s)) ^ 2 + (r / (r + s)) ^ 2) / 2) -
          (r * (s / (r + s)) + s * (r / (r + s))) ^ 2 =
          2 * r * s * (r - s) ^ 2 / (3 * (r + s) ^ 2) := by
        field_simp [h0]; ring
      have hnn : 0 ≤ 2 * r * s * (r - s) ^ 2 / (3 * (r + s) ^ 2) := by positivity
      have hcomm : s + r = r + s := add_comm _ _
      simp only [hcomm]; linarith
  let Ti (i : V) : ℝ := cost i 0 * cost i 2 + cost i 1 * cost i 3
  let rowN (i : V) : ℝ := ∑ j : V, (M i j) ^ 2
  let Ci (i : V) : ℝ := ∑ l : Fin 4, M i (L i l) * cost i l
  have hCi_sq : ∀ i : V, (Ci i) ^ 2 ≤ (2 / 3) * Ti i * (1 - rowN i) := fun i => by
    have hne : ∀ a b : Fin 4, a ≠ b → L i a ≠ L i b := fun a b h heq => h (hL_inj i heq)
    have hCi_eq : Ci i = ((cost i 0 * wt (cost i 0) (cost i 2) + cost i 2 * wt (cost i 2) (cost i 0)) +
        (cost i 1 * wt (cost i 1) (cost i 3) + cost i 3 * wt (cost i 3) (cost i 1))) / 2 := by
      dsimp only [Ci]; rw [Fin.sum_univ_four]; dsimp only [M]
      simp only [↓reduceIte, hne 1 0 (by decide), hne 1 2 (by decide),
        hne 2 0 (by decide), hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
      ring
    have hrowN_eq : 1 - rowN i =
        ((1 - ((wt (cost i 0) (cost i 2)) ^ 2 + (wt (cost i 2) (cost i 0)) ^ 2) / 2) +
         (1 - ((wt (cost i 1) (cost i 3)) ^ 2 + (wt (cost i 3) (cost i 1)) ^ 2) / 2)) / 2 := by
      have hr : rowN i = ∑ l : Fin 4, (M i (L i l)) ^ 2 := by
        dsimp only [rowN]
        rw [← Finset.sum_image (f := fun j => (M i j) ^ 2) (g := L i) (s := Finset.univ)
          (fun a _ b _ h => hL_inj i h)]
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        dsimp only [M]
        have hn0 : j ≠ L i 0 := fun h => hj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
        have hn1 : j ≠ L i 1 := fun h => hj (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h.symm⟩)
        have hn2 : j ≠ L i 2 := fun h => hj (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h.symm⟩)
        have hn3 : j ≠ L i 3 := fun h => hj (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h.symm⟩)
        simp [hn0, hn1, hn2, hn3]
      rw [hr, Fin.sum_univ_four]; dsimp only [M]
      simp only [↓reduceIte, hne 1 0 (by decide), hne 1 2 (by decide),
        hne 2 0 (by decide), hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
      ring
    set r0 := cost i 0; set s0 := cost i 2; set r1 := cost i 1; set s1 := cost i 3
    have hc_nn : ∀ l : Fin 4, 0 ≤ cost i l := fun l => Finset.sum_nonneg fun _ _ => hx _
    have h1 := hpair_sq r0 s0 (hc_nn 0) (hc_nn 2)
    have h2 := hpair_sq r1 s1 (hc_nn 1) (hc_nn 3)
    set p0 := 1 - ((wt r0 s0) ^ 2 + (wt s0 r0) ^ 2) / 2
    set p1 := 1 - ((wt r1 s1) ^ 2 + (wt s1 r1) ^ 2) / 2
    have hp0_nn : 0 ≤ p0 := by
      have ha := hwt_nn r0 s0 (hc_nn 0) (hc_nn 2)
      have hb := hwt_nn s0 r0 (hc_nn 2) (hc_nn 0)
      have hs : wt r0 s0 + wt s0 r0 = 1 := hwt_add r0 s0
      dsimp only [p0]
      linarith [mul_nonneg ha hb,
        show (wt r0 s0) ^ 2 + (wt s0 r0) ^ 2 = (wt r0 s0 + wt s0 r0) ^ 2 - 2 * (wt r0 s0 * wt s0 r0) by ring,
        show (wt r0 s0 + wt s0 r0) ^ 2 = 1 by rw [hs]; norm_num]
    have hp1_nn : 0 ≤ p1 := by
      have ha := hwt_nn r1 s1 (hc_nn 1) (hc_nn 3)
      have hb := hwt_nn s1 r1 (hc_nn 3) (hc_nn 1)
      have hs : wt r1 s1 + wt s1 r1 = 1 := hwt_add r1 s1
      dsimp only [p1]
      linarith [mul_nonneg ha hb,
        show (wt r1 s1) ^ 2 + (wt s1 r1) ^ 2 = (wt r1 s1 + wt s1 r1) ^ 2 - 2 * (wt r1 s1 * wt s1 r1) by ring,
        show (wt r1 s1 + wt s1 r1) ^ 2 = 1 by rw [hs]; norm_num]
    set A0 := r0 * wt r0 s0 + s0 * wt s0 r0
    set A1 := r1 * wt r1 s1 + s1 * wt s1 r1
    have hA0_nn : 0 ≤ A0 := add_nonneg (mul_nonneg (hc_nn 0) (hwt_nn _ _ (hc_nn 0) (hc_nn 2)))
      (mul_nonneg (hc_nn 2) (hwt_nn _ _ (hc_nn 2) (hc_nn 0)))
    have hA1_nn : 0 ≤ A1 := add_nonneg (mul_nonneg (hc_nn 1) (hwt_nn _ _ (hc_nn 1) (hc_nn 3)))
      (mul_nonneg (hc_nn 3) (hwt_nn _ _ (hc_nn 3) (hc_nn 1)))
    rw [hCi_eq, hrowN_eq]; dsimp only [Ti]
    have h0_nn : 0 ≤ (4 / 3) * (r0 * s0) * p0 :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hc_nn 0) (hc_nn 2))) hp0_nn
    have h1_nn : 0 ≤ (4 / 3) * (r1 * s1) * p1 :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hc_nn 1) (hc_nn 3))) hp1_nn
    have hprod_le : A0 * A1 ≤ Real.sqrt ((4 / 3) * (r0 * s0) * p0) * Real.sqrt ((4 / 3) * (r1 * s1) * p1) := by
      rw [← Real.sqrt_mul h0_nn]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow]; exact mul_le_mul h1 h2 (sq_nonneg A1) h0_nn
    have hcs_aux : 2 * (Real.sqrt ((4 / 3) * (r0 * s0) * p0) * Real.sqrt ((4 / 3) * (r1 * s1) * p1)) ≤
        (4 / 3) * (r0 * s0 * p1 + r1 * s1 * p0) := by
      have ha : Real.sqrt ((4 / 3) * (r0 * s0) * p0) = Real.sqrt (4 / 3) * Real.sqrt (r0 * s0 * p0) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]; congr 1; ring
      have hb : Real.sqrt ((4 / 3) * (r1 * s1) * p1) = Real.sqrt (4 / 3) * Real.sqrt (r1 * s1 * p1) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]; congr 1; ring
      rw [ha, hb]
      have hrt : 2 * (Real.sqrt (r0 * s0 * p0) * Real.sqrt (r1 * s1 * p1)) ≤ r0 * s0 * p1 + r1 * s1 * p0 := by
        set u1 := Real.sqrt (r0 * s0 * p1)
        set u2 := Real.sqrt (r1 * s1 * p0)
        have hsq : 0 ≤ (u1 - u2) ^ 2 := sq_nonneg _
        have hu1 : u1 ^ 2 = r0 * s0 * p1 := Real.sq_sqrt (mul_nonneg (mul_nonneg (hc_nn 0) (hc_nn 2)) hp1_nn)
        have hu2 : u2 ^ 2 = r1 * s1 * p0 := Real.sq_sqrt (mul_nonneg (mul_nonneg (hc_nn 1) (hc_nn 3)) hp0_nn)
        have heq1 : Real.sqrt (r0 * s0 * p0) * Real.sqrt (r1 * s1 * p1) = u1 * u2 := by
          rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg (hc_nn 0) (hc_nn 2)) hp0_nn),
              ← Real.sqrt_mul (mul_nonneg (mul_nonneg (hc_nn 0) (hc_nn 2)) hp1_nn)]
          congr 1; ring
        rw [heq1]; linarith [show (u1 - u2) ^ 2 = u1 ^ 2 - 2 * (u1 * u2) + u2 ^ 2 by ring]
      have h43 : Real.sqrt (4 / 3) * Real.sqrt (4 / 3) = 4 / 3 := by
        rw [← sq, Real.sq_sqrt (by norm_num)]
      have hmul_eq : 2 * (Real.sqrt (4 / 3) * Real.sqrt (r0 * s0 * p0) * (Real.sqrt (4 / 3) * Real.sqrt (r1 * s1 * p1))) =
          (4 / 3) * (2 * (Real.sqrt (r0 * s0 * p0) * Real.sqrt (r1 * s1 * p1))) := by
        calc _ = (Real.sqrt (4 / 3) * Real.sqrt (4 / 3)) * (2 * (Real.sqrt (r0 * s0 * p0) * Real.sqrt (r1 * s1 * p1))) := by ring
          _ = _ := by rw [h43]
      linarith [hmul_eq, mul_le_mul_of_nonneg_left hrt (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    nlinarith [h1, h2, hprod_le, hcs_aux]
  -- Bound `∑ T_i ≤ T` by uniqueness of unordered gap pairs in `hD_unique`!
  have hsum_Ti : ∑ i : V, Ti i ≤ T := by
    let pairSet (i : V) (p : Fin 2) : Finset (V × V) :=
      (D.out i ∩ D.out (L i (if p = 0 then 0 else 1))) ×ˢ
        (D.out i ∩ D.out (L i (if p = 0 then 2 else 3)))
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (V × Fin 2)) : Set (V × Fin 2))
        (fun (ip : V × Fin 2) => (pairSet ip.1 ip.2).image (fun ab => s(ab.1, ab.2))) := by
      rintro ⟨i1, p1⟩ _ ⟨i2, p2⟩ _ hne
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      obtain ⟨⟨a1, b1⟩, h1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨⟨a2, b2⟩, h2, heq⟩ := Finset.mem_image.mp he2
      have hab1 := Finset.mem_product.mp h1
      have hab2 := Finset.mem_product.mp h2
      have hsym := Sym2.eq_iff.mp heq
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hi, hp⟩ := hD_unique i1 i2 p1 p2 a2 b2 hab1.1 hab1.2 (Or.inl ⟨hab2.1, hab2.2⟩)
        exact hne (Prod.ext hi hp)
      · obtain ⟨hi, hp⟩ := hD_unique i1 i2 p1 p2 b2 a2 hab1.1 hab1.2 (Or.inr ⟨hab2.1, hab2.2⟩)
        exact hne (Prod.ext hi hp)
    have hcard_eq : ∀ i : V, ∀ p : Fin 2,
        ∑ e ∈ (pairSet i p).image (fun ab => s(ab.1, ab.2)),
          Sym2.lift ⟨fun a b => x a * x b, fun a b => mul_comm _ _⟩ e =
          cost i (if p = 0 then 0 else 1) * cost i (if p = 0 then 2 else 3) := fun i p => by
      have hinj : Set.InjOn (fun ab : V × V => s(ab.1, ab.2)) (pairSet i p) := by
        rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exfalso
          have h1m := (Finset.mem_product.mp h1).1
          have h2m := (Finset.mem_product.mp h2).2
          have hlne : (if p = 0 then (0 : Fin 4) else 1) ≠ (if p = 0 then 2 else 3) := by
            fin_cases p <;> decide
          exact Finset.disjoint_left.mp (hD_disj i _ _ hlne) h1m h2m
      rw [Finset.sum_image hinj]
      simp only [Sym2.lift_mk, pairSet, Finset.sum_product, cost]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    have hsub_gap : (Finset.univ : Finset (V × Fin 2)).biUnion
        (fun ip => (pairSet ip.1 ip.2).image (fun ab => s(ab.1, ab.2))) ⊆
        (Finset.univ.filter (fun ab : V × V => ab.2 ∈ D.gapSet ab.1)).image (fun ab => s(ab.1, ab.2)) := by
      refine Finset.biUnion_subset.mpr fun ⟨i, p⟩ _ e he => ?_
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      have h1 := (Finset.mem_product.mp hab).1
      have h2 := (Finset.mem_product.mp hab).2
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      fin_cases p
      · exact hD_gap13 i a h1 b h2
      · exact hD_gap24 i a h1 b h2
    -- Every unordered gap pair is hit twice in the ordered sum `∑ a, ∑ b ∈ gapSet a, x a * x b`!
    have hdouble : 2 * ∑ e ∈ (Finset.univ.filter (fun ab : V × V => ab.2 ∈ D.gapSet ab.1)).image
        (fun ab => s(ab.1, ab.2)),
        Sym2.lift ⟨fun a b => x a * x b, fun a b => mul_comm _ _⟩ e =
        ∑ a : V, x a * D.gapSum x a := by
      set f : Sym2 V → ℝ := Sym2.lift ⟨fun a b => x a * x b, fun a b => mul_comm _ _⟩
      set Gpairs := (Finset.univ.filter (fun ab : V × V => ab.2 ∈ D.gapSet ab.1)).image
        (fun ab => s(ab.1, ab.2))
      have hord : ∑ a : V, x a * D.gapSum x a =
          ∑ ab ∈ Finset.univ.filter (fun ab : V × V => ab.2 ∈ D.gapSet ab.1), f s(ab.1, ab.2) := by
        simp_rw [f, Sym2.lift_mk, OrientedDigraph.gapSum, Finset.mul_sum]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter]; simp [OrientedDigraph.gapSet]
      rw [hord, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun ab : V × V => ab.2 ∈ D.gapSet ab.1))
        (t := Gpairs) (g := fun ab => s(ab.1, ab.2)) (fun ab hab => Finset.mem_image_of_mem _ hab)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      have hga : b ∈ D.gapSet a := (Finset.mem_filter.mp hab).2
      have hne : a ≠ b := (OrientedDigraph.mem_gapSet_mp hga).1.symm
      have hfib : (Finset.univ.filter (fun ab : V × V => ab.2 ∈ D.gapSet ab.1)).filter
          (fun ab => s(ab.1, ab.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hga, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨D.gapSet_symm.mp hga, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfib, Finset.sum_pair (fun h => hne (congrArg Prod.fst h)),
          show s(b, a) = s(a, b) from Sym2.eq_swap]; ring
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := Sym2.lift ⟨fun a b => x a * x b, fun a b => mul_comm _ _⟩)
      hsub_gap fun e he _ => by
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp he
      exact mul_nonneg (hx a) (hx b)
    rw [Finset.sum_biUnion hdisj] at hsum_le
    have hLHS : ∑ ip : V × Fin 2, ∑ e ∈ (pairSet ip.1 ip.2).image (fun ab => s(ab.1, ab.2)),
        Sym2.lift ⟨fun a b => x a * x b, fun a b => mul_comm _ _⟩ e = ∑ i : V, Ti i := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two, hcard_eq i 0, hcard_eq i 1]; dsimp only [Ti]; simp
    rw [hLHS] at hsum_le
    dsimp only [T, OrientedDigraph.Tform]; linarith
  -- Bound `1 - ‖u‖² ≥ B_x + 3K/2` where `B_x = ∑ x_i² (1 - rowN i) ≤ 3ρ/4`
  set Bx : ℝ := ∑ i : V, (x i) ^ 2 * (1 - rowN i)
  have hrowN_ge : ∀ i : V, 1 / 4 ≤ rowN i := fun i => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun _ => (1 : ℝ)) (fun l => M i (L i l))
    have hsumM : ∑ l : Fin 4, M i (L i l) = 1 := by
      rw [← hM_row i, ← Finset.sum_image (fun a _ b _ h => hL_inj i h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      dsimp only [M]
      have hn0 : j ≠ L i 0 := fun h => hj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
      have hn1 : j ≠ L i 1 := fun h => hj (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h.symm⟩)
      have hn2 : j ≠ L i 2 := fun h => hj (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h.symm⟩)
      have hn3 : j ≠ L i 3 := fun h => hj (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h.symm⟩)
      simp [hn0, hn1, hn2, hn3]
    have hsqM : ∑ l : Fin 4, (M i (L i l)) ^ 2 = rowN i := by
      dsimp only [rowN]
      rw [← Finset.sum_image (f := fun j => (M i j) ^ 2) (fun a _ b _ h => hL_inj i h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      dsimp only [M]
      have hn0 : j ≠ L i 0 := fun h => hj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
      have hn1 : j ≠ L i 1 := fun h => hj (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h.symm⟩)
      have hn2 : j ≠ L i 2 := fun h => hj (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h.symm⟩)
      have hn3 : j ≠ L i 3 := fun h => hj (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h.symm⟩)
      simp [hn0, hn1, hn2, hn3]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      hsumM, hsqM] at hcs
    norm_num at hcs
    linarith
  have hrowN_le : ∀ i : V, rowN i ≤ 1 := fun i => by
    have : ∑ j : V, (M i j) ^ 2 ≤ ∑ j : V, M i j := Finset.sum_le_sum fun j _ => by
      nlinarith [hM_nn i j, hM_le_half i j]
    linarith [hM_row i]
  have hBx_nn : 0 ≤ Bx := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by linarith [hrowN_le i])
  have hBx_le : Bx ≤ (3 / 4) * ρ := by
    dsimp only [Bx, ρ]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hrowN_ge i, sq_nonneg (x i)]
  have hcross_u : ∀ i k : V, i ≠ k → ∑ j : V, M i j * M k j ≤ 1 / 4 := fun i k hne => by
    set I := Finset.univ.image (L i) ∩ Finset.univ.image (L k)
    have hcard : I.card ≤ 1 := hL_inter i k hne
    calc ∑ j : V, M i j * M k j
        = ∑ j ∈ I, M i j * M k j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hnot : j ∉ Finset.univ.image (L i) ∨ j ∉ Finset.univ.image (L k) := by
            by_contra hc; push Not at hc; exact hj (Finset.mem_inter.mpr hc)
          have hzero : ∀ a : V, j ∉ Finset.univ.image (L a) → M a j = 0 := fun a ha => by
            dsimp only [M]
            have hn0 : j ≠ L a 0 := fun h => ha (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
            have hn1 : j ≠ L a 1 := fun h => ha (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h.symm⟩)
            have hn2 : j ≠ L a 2 := fun h => ha (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h.symm⟩)
            have hn3 : j ≠ L a 3 := fun h => ha (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h.symm⟩)
            simp [hn0, hn1, hn2, hn3]
          rcases hnot with h1 | h2
          · rw [hzero i h1, zero_mul]
          · rw [hzero k h2, mul_zero]
      _ ≤ ∑ _j ∈ I, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun j _ => by nlinarith [hM_le_half i j, hM_le_half k j, hM_nn i j, hM_nn k j]
      _ = (I.card : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 4 := by
          have : (I.card : ℝ) ≤ 1 := by exact_mod_cast hcard
          linarith
  have h1mu : Bx + (3 / 2) * K ≤ 1 - ∑ j : V, (u j) ^ 2 := by
    have hu_sq : ∑ j : V, (u j) ^ 2 = ∑ i : V, ∑ k : V, x i * x k * ∑ j : V, M i j * M k j := by
      dsimp only [u]
      calc ∑ j : V, (∑ i : V, x i * M i j) ^ 2
          = ∑ j : V, ∑ i : V, ∑ k : V, x i * M i j * (x k * M k j) :=
            Finset.sum_congr rfl fun j _ => by
              rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i : V, ∑ k : V, ∑ j : V, x i * x k * (M i j * M k j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
            (Finset.mul_sum _ _ _).symm
    have hdiag : ∑ i : V, (x i) ^ 2 * rowN i = ∑ i : V, ∑ k : V, if i = k then x i * x k * ∑ j : V, M i j * M k j else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp [rowN, sq]
    have hoff : ∑ i : V, ∑ k : V, (if i = k then 0 else x i * x k * ∑ j : V, M i j * M k j) ≤ K / 2 := by
      calc ∑ i : V, ∑ k : V, (if i = k then 0 else x i * x k * ∑ j : V, M i j * M k j)
          ≤ ∑ i : V, ∑ k : V, if i = k then 0 else x i * x k * (1 / 4) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
              split_ifs with heq
              · exact le_rfl
              · exact mul_le_mul_of_nonneg_left (hcross_u i k heq) (mul_nonneg (hx i) (hx k))
        _ = (1 / 4) * (1 - ρ) := by
            have htot : (1 : ℝ) = ∑ i : V, ∑ k : V, x i * x k := by
              calc (1 : ℝ) = (∑ i : V, x i) ^ 2 := by rw [hx_sum]; norm_num
                _ = ∑ i : V, ∑ k : V, x i * x k := by
                  rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            have hd : ρ = ∑ i : V, ∑ k : V, if i = k then x i * x k else 0 :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp [sq]
            have : ∑ i : V, ∑ k : V, (if i = k then 0 else x i * x k * (1 / 4)) =
                (1 / 4) * ((∑ i : V, ∑ k : V, x i * x k) - ∑ i : V, ∑ k : V, if i = k then x i * x k else 0) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs <;> ring
            rw [this, ← htot, ← hd]
        _ = K / 2 := by dsimp only [K]; ring
    have hsp : ∑ j : V, (u j) ^ 2 = (∑ i : V, (x i) ^ 2 * rowN i) +
        ∑ i : V, ∑ k : V, if i = k then 0 else x i * x k * ∑ j : V, M i j * M k j := by
      rw [hu_sq, hdiag, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hBx_eq : Bx = ρ - ∑ i : V, (x i) ^ 2 * rowN i := by
      dsimp only [Bx, ρ]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    dsimp only [K] at hoff ⊢; linarith
  -- Bound total shipment cost: `uᵀ (Ax) ≤ √((2/3) B_x T) + 2 T`
  have hcost_bound : ∑ j : V, u j * D.outSum x j ≤ Real.sqrt ((2 / 3) * Bx * T) + 2 * T := by
    have hrew : ∑ j : V, u j * D.outSum x j = ∑ i : V, x i * ∑ l : Fin 4, M i (L i l) * D.outSum x (L i l) := by
      dsimp only [u]
      calc ∑ j : V, (∑ i : V, x i * M i j) * D.outSum x j
          = ∑ i : V, x i * ∑ j : V, M i j * D.outSum x j := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := Finset.sum_congr rfl fun i _ => by
            congr 1; rw [← Finset.sum_image (f := fun j => M i j * D.outSum x j) (fun a _ b _ h => hL_inj i h)]
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            dsimp only [M]
            have hn0 : j ≠ L i 0 := fun h => hj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
            have hn1 : j ≠ L i 1 := fun h => hj (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h.symm⟩)
            have hn2 : j ≠ L i 2 := fun h => hj (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h.symm⟩)
            have hn3 : j ≠ L i 3 := fun h => hj (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h.symm⟩)
            simp [hn0, hn1, hn2, hn3]
    rw [hrew]
    have hsplit : ∑ i : V, x i * ∑ l : Fin 4, M i (L i l) * D.outSum x (L i l) ≤
        (∑ i : V, x i * Ci i) + 2 * T := by
      have h1 : ∀ i : V, ∑ l : Fin 4, M i (L i l) * D.outSum x (L i l) ≤ Ci i + D.gapSum x i := fun i => by
        have hs := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin 4))) =>
          mul_le_mul_of_nonneg_left (hout_split i l) (hM_nn i (L i l))
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
        have hsumM : ∑ l : Fin 4, M i (L i l) = 1 := by
          rw [← hM_row i, ← Finset.sum_image (fun a _ b _ h => hL_inj i h)]
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          dsimp only [M]
          have hn0 : j ≠ L i 0 := fun h => hj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
          have hn1 : j ≠ L i 1 := fun h => hj (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h.symm⟩)
          have hn2 : j ≠ L i 2 := fun h => hj (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h.symm⟩)
          have hn3 : j ≠ L i 3 := fun h => hj (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h.symm⟩)
          simp [hn0, hn1, hn2, hn3]
        rw [hsumM, one_mul] at hs; exact hs
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (h1 i) (hx i)
      simp_rw [mul_add, Finset.sum_add_distrib] at hs
      have hT2 : ∑ i : V, x i * D.gapSum x i = 2 * T := by dsimp only [T, OrientedDigraph.Tform]; ring
      linarith
    have hint : ∑ i : V, x i * Ci i ≤ Real.sqrt ((2 / 3) * Bx * T) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hci_nn : ∀ i, 0 ≤ Ci i := fun i => Finset.sum_nonneg fun l _ =>
        mul_nonneg (hM_nn i (L i l)) (Finset.sum_nonneg fun _ _ => hx _)
      have hTi_nn : ∀ i : V, 0 ≤ Ti i := fun i =>
        add_nonneg
          (mul_nonneg (Finset.sum_nonneg fun _ _ => hx _) (Finset.sum_nonneg fun _ _ => hx _))
          (mul_nonneg (Finset.sum_nonneg fun _ _ => hx _) (Finset.sum_nonneg fun _ _ => hx _))
      have h1 : ∀ i : V, x i * Ci i ≤ Real.sqrt (2 / 3) * (x i * Real.sqrt (1 - rowN i)) * Real.sqrt (Ti i) := fun i => by
        have hsq : (x i * Ci i) ^ 2 ≤ (Real.sqrt (2 / 3) * (x i * Real.sqrt (1 - rowN i)) * Real.sqrt (Ti i)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by linarith [hrowN_le i]),
              Real.sq_sqrt (hTi_nn i)]
          nlinarith [hCi_sq i, sq_nonneg (x i)]
        have hln : 0 ≤ x i * Ci i := mul_nonneg (hx i) (hci_nn i)
        have hrn : 0 ≤ Real.sqrt (2 / 3) * (x i * Real.sqrt (1 - rowN i)) * Real.sqrt (Ti i) :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hx i) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
        nlinarith
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => x i * Real.sqrt (1 - rowN i)) (fun i => Real.sqrt (Ti i))
      have ha : ∑ i : V, (x i * Real.sqrt (1 - rowN i)) ^ 2 = Bx :=
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (by linarith [hrowN_le i])]
      have hb : ∑ i : V, (Real.sqrt (Ti i)) ^ 2 = ∑ i : V, Ti i :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (add_nonneg
          (mul_nonneg (Finset.sum_nonneg fun _ _ => hx _) (Finset.sum_nonneg fun _ _ => hx _))
          (mul_nonneg (Finset.sum_nonneg fun _ _ => hx _) (Finset.sum_nonneg fun _ _ => hx _)))
      rw [ha, hb] at hcs
      have hsum_nn : 0 ≤ ∑ i : V, x i * Ci i := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hci_nn i)
      have hfac : ∑ i : V, Real.sqrt (2 / 3) * (x i * Real.sqrt (1 - rowN i)) * Real.sqrt (Ti i) =
          Real.sqrt (2 / 3) * ∑ i : V, (x i * Real.sqrt (1 - rowN i)) * Real.sqrt (Ti i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfac] at hs
      have hsq := pow_le_pow_left₀ hsum_nn hs 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
      nlinarith [mul_le_mul_of_nonneg_left hsum_Ti hBx_nn]
    linarith
  -- Final algebraic step: `√((2/3) B_x T) + 2 T ≤ √((2/3) T (B_x + 3K/2))`!
  have hfinal_rt : 2 * τ ≤ Real.sqrt (2 / 3) * (Real.sqrt (Bx + (3 / 2) * K) - Real.sqrt Bx) := by
    have h1 : 2 * τ ≤ (1 - Real.sqrt ρ) / Real.sqrt 2 := by
      have := mul_le_mul_of_nonneg_left hmid.le (by norm_num : (0 : ℝ) ≤ 2)
      have heq : 2 * ((1 - Real.sqrt ρ) / (2 * Real.sqrt 2)) = (1 - Real.sqrt ρ) / Real.sqrt 2 := by ring
      linarith
    have h2 : (1 - Real.sqrt ρ) / Real.sqrt 2 ≤
        Real.sqrt (2 / 3) * (Real.sqrt (Bx + (3 / 2) * K) - Real.sqrt Bx) := by
      have hsum_le : Real.sqrt (Bx + (3 / 2) * K) + Real.sqrt Bx ≤ (Real.sqrt 3 / 2) * (1 + Real.sqrt ρ) := by
        have hA : Real.sqrt (Bx + (3 / 2) * K) ≤ Real.sqrt 3 / 2 := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [div_pow, Real.sq_sqrt (by norm_num)]; dsimp only [K]; linarith
        have hB : Real.sqrt Bx ≤ (Real.sqrt 3 / 2) * Real.sqrt ρ := by
          have h34 : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
            rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          rw [h34, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hsum_pos : 0 < Real.sqrt (Bx + (3 / 2) * K) + Real.sqrt Bx := by
        by_cases hK0 : K = 0
        · have : ρ = 1 := by dsimp only [K] at hK0; linarith
          rw [this, Real.sqrt_one] at hmid; norm_num at hmid; linarith
        · have hKpos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
          exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
      have hrat : (Real.sqrt (Bx + (3 / 2) * K) - Real.sqrt Bx) *
          (Real.sqrt (Bx + (3 / 2) * K) + Real.sqrt Bx) = (3 / 2) * K := by
        nlinarith [Real.sq_sqrt (show 0 ≤ Bx + (3 / 2) * K by linarith), Real.sq_sqrt hBx_nn]
      have hdiff_ge : (Real.sqrt 3 / 2) * (1 - Real.sqrt ρ) ≤
          Real.sqrt (Bx + (3 / 2) * K) - Real.sqrt Bx := by
        have hprod : ((Real.sqrt 3 / 2) * (1 - Real.sqrt ρ)) *
            ((Real.sqrt 3 / 2) * (1 + Real.sqrt ρ)) = (3 / 2) * K := by
          dsimp only [K]
          have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
          have hr := Real.sq_sqrt hρ_nn
          nlinarith
        have hnn1 : 0 ≤ (Real.sqrt 3 / 2) * (1 - Real.sqrt ρ) :=
          mul_nonneg (by positivity) (by
            have : Real.sqrt ρ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ_le
            linarith)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge (Real.sqrt_nonneg (2 / 3))
      have hcoef : Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) = 1 / Real.sqrt 2 := by
        have hpos : 0 < Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) := by positivity
        have hpos2 : 0 < 1 / Real.sqrt 2 := by positivity
        have hsq : (Real.sqrt (2 / 3) * (Real.sqrt 3 / 2)) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith
      rw [← mul_assoc, hcoef] at hmul
      rwa [show 1 / Real.sqrt 2 * (1 - Real.sqrt ρ) = (1 - Real.sqrt ρ) / Real.sqrt 2 by ring] at hmul
    exact le_trans h1 h2
  have hfinal_sum : Real.sqrt ((2 / 3) * Bx * T) + 2 * T ≤
      Real.sqrt ((2 / 3) * T * (Bx + (3 / 2) * K)) := by
    have hmul := mul_le_mul_of_nonneg_left hfinal_rt hτ_nn
    have hl : τ * (2 * τ) = 2 * T := by nlinarith [hτ_sq]
    have hr1 : τ * (Real.sqrt (2 / 3) * Real.sqrt (Bx + (3 / 2) * K)) =
        Real.sqrt ((2 / 3) * T * (Bx + (3 / 2) * K)) := by
      have : Real.sqrt ((2 / 3) * T * (Bx + (3 / 2) * K)) =
          Real.sqrt T * (Real.sqrt (2 / 3) * Real.sqrt (Bx + (3 / 2) * K)) := by
        rw [Real.sqrt_mul (mul_nonneg (by norm_num) hT_nn), Real.sqrt_mul (by norm_num)]; ring
      rw [this]
    have hr2 : τ * (Real.sqrt (2 / 3) * Real.sqrt Bx) = Real.sqrt ((2 / 3) * Bx * T) := by
      have : Real.sqrt ((2 / 3) * Bx * T) =
          Real.sqrt T * (Real.sqrt (2 / 3) * Real.sqrt Bx) := by
        rw [Real.sqrt_mul (mul_nonneg (by norm_num) hBx_nn), Real.sqrt_mul (by norm_num)]; ring
      rw [this]
    linarith
  rw [show (2 / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2))) = 2 / 3 by norm_num]
  have hcomb : ∑ j : V, u j * D.outSum x j ≤ Real.sqrt ((2 / 3) * T * (1 - ∑ j : V, (u j) ^ 2)) :=
    le_trans hcost_bound (le_trans hfinal_sum
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1mu (by positivity))))
  have hAu_nn : 0 ≤ ∑ j : V, u j * D.outSum x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hM_nn i j))
      (Finset.sum_nonneg fun _ _ => hx _)
  have hsq := pow_le_pow_left₀ hAu_nn hcomb 2
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))] at hsq
  exact hsq

/-! ### Turn 27 Theorem 2: Five-Cycle Out-Neighborhoods at `q = 4` -/

set_option maxHeartbeats 1200000 in
/-- Helper: local 5-cycle shipment lemma (`dag_turn27_trackA.md` Theorem 2 `(3)`).
On any 5 nonnegative costs `w : Fin 5 → ℝ` arranged on a directed 5-cycle (whose gap graph is
the complementary 5-cycle `i ↔ i + 2, i + 3`), there is a probability vector `u : Fin 5 → ℝ`
with `∀ k, u k ≤ 1/3` and `4 * (∑ k, u k * w k)^2 ≤ T_5 * (1 - ∑ k, (u k)^2)`. -/
lemma five_cycle_local_law (w : Fin 5 → ℝ) (hw : ∀ k : Fin 5, 0 ≤ w k) :
    let T5 := w 0 * w 2 + w 2 * w 4 + w 4 * w 1 + w 1 * w 3 + w 3 * w 0
    ∃ u : Fin 5 → ℝ,
      (∀ k : Fin 5, 0 ≤ u k) ∧
      (∀ k : Fin 5, u k ≤ 1 / 3) ∧
      (∑ k : Fin 5, u k = 1) ∧
      4 * (∑ k : Fin 5, u k * w k) ^ 2 ≤ T5 * (1 - ∑ k : Fin 5, (u k) ^ 2) := by
  intro T5
  -- Pick the 2 cheapest distinct indices `p0, p1` and remaining 3 indices `p2, p3, p4` sorted `a ≤ b ≤ c ≤ d ≤ e`
  let l : List (Fin 5) := List.finRange 5
  have hsorted_exists : ∃ σ : Equiv.Perm (Fin 5),
      w (σ 0) ≤ w (σ 1) ∧ w (σ 1) ≤ w (σ 2) ∧ w (σ 2) ≤ w (σ 3) ∧ w (σ 3) ≤ w (σ 4) := by
    let s := Tuple.sort w
    have hm := Tuple.monotone_sort w
    exact ⟨s, hm (by decide), hm (by decide), hm (by decide), hm (by decide)⟩
  obtain ⟨σ, h01, h12, h23, h34⟩ := hsorted_exists
  set a := w (σ 0); set b := w (σ 1); set c := w (σ 2); set d := w (σ 3); set e := w (σ 4)
  have ha_nn : 0 ≤ a := hw (σ 0)
  have hT_nn : 0 ≤ T5 := by
    have := hw 0; have := hw 1; have := hw 2; have := hw 3; have := hw 4
    dsimp only [T5]; positivity
  -- Helper: check `σ 0` and `σ 1` are either adjacent or nonadjacent in the gap 5-cycle
  -- Wait: even simpler! Prove directly by `fin_cases` on the pair `(σ 0, σ 1)`!
  by_cases hc0 : c = 0
  · -- Uniform on the 3 cheapest (`σ 0, σ 1, σ 2`), all zero cost!
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    let u : Fin 5 → ℝ := fun k =>
      if k = σ 0 ∨ k = σ 1 ∨ k = σ 2 then 1 / 3 else 0
    refine ⟨u, fun k => by dsimp only [u]; split_ifs <;> norm_num,
      fun k => by dsimp only [u]; split_ifs <;> norm_num, ?_, ?_⟩
    · rw [← Equiv.sum_comp σ, Fin.sum_univ_five]
      dsimp only [u]
      simp [σ.injective.eq_iff]; norm_num
    · have hC0 : ∑ k : Fin 5, u k * w k = 0 := by
        rw [← Equiv.sum_comp σ, Fin.sum_univ_five]
        dsimp only [u]
        simp [σ.injective.eq_iff, show w (σ 0) = 0 from ha0,
          show w (σ 1) = 0 from hb0, show w (σ 2) = 0 from hc0]
      have huN : ∑ k : Fin 5, (u k) ^ 2 = 1 / 3 := by
        rw [← Equiv.sum_comp σ, Fin.sum_univ_five]
        dsimp only [u]
        simp [σ.injective.eq_iff]; norm_num
      rw [hC0, huN]; norm_num; linarith
  have hc_pos : 0 < c := lt_of_le_of_ne (by linarith) (Ne.symm hc0)
  -- Scale by `1 / c`: `a' = a/c, b' = b/c, c' = 1, d' = d/c, e' = e/c`
  set r : ℝ := (a + b) / (2 * c)
  set s : ℝ := (d + e - 2 * c) / c
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr_le : r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hs_nn : 0 ≤ s := div_nonneg (by linarith) hc_pos.le
  -- Gap-cycle lower bound: `T5 / c^2 ≥ 1 + 4r + 2rs`!
  have hT_ge : c ^ 2 * (1 + 4 * r + 2 * r * s) ≤ T5 := by
    have hRHS : c ^ 2 * (1 + 4 * r + 2 * r * s) =
        c ^ 2 + 2 * c * (a + b) + (a + b) * (d + e - 2 * c) := by
      dsimp only [r, s]; field_simp [hc_pos.ne']; ring
    have hsimp : c ^ 2 + 2 * c * (a + b) + (a + b) * (d + e - 2 * c) =
        c ^ 2 + (a + b) * (d + e) := by ring
    rw [hRHS, hsimp]
    -- Embed the gap 5-cycle as `g k = 2 * k` in `Fin 5`: `T5 = ∑ k, w (g k) * w (g (k + 1))`!
    let g : Fin 5 → Fin 5 := fun k => 2 * k
    have hg_inj : Function.Injective g := by decide
    have hT5_eq : ∀ s : Fin 5,
        T5 = w (g s) * w (g (s + 1)) + w (g (s + 1)) * w (g (s + 2)) +
             w (g (s + 2)) * w (g (s + 3)) + w (g (s + 3)) * w (g (s + 4)) +
             w (g (s + 4)) * w (g s) := fun s => by
      have hg0 : g 0 = 0 := by decide
      have hg1 : g 1 = 2 := by decide
      have hg2 : g 2 = 4 := by decide
      have hg3 : g 3 = 1 := by decide
      have hg4 : g 4 = 3 := by decide
      fin_cases s <;> dsimp only [T5] <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, hg0, hg1, hg2, hg3, hg4]; try ring)
    have hT5_rev : ∀ s : Fin 5,
        T5 = w (g s) * w (g (s - 1)) + w (g (s - 1)) * w (g (s - 2)) +
             w (g (s - 2)) * w (g (s - 3)) + w (g (s - 3)) * w (g (s - 4)) +
             w (g (s - 4)) * w (g s) := fun s => by
      have hg0 : g 0 = 0 := by decide
      have hg1 : g 1 = 2 := by decide
      have hg2 : g 2 = 4 := by decide
      have hg3 : g 3 = 1 := by decide
      have hg4 : g 4 = 3 := by decide
      fin_cases s <;> dsimp only [T5] <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSub, hg0, hg1, hg2, hg3, hg4]; ring)
    -- Choose `s` with `g s = σ 0` and let `d = g⁻¹(σ 1) - s ∈ {1, 2, 3, 4}`!
    have hg_surj : Function.Surjective g := Finite.surjective_of_injective hg_inj
    obtain ⟨s, hs⟩ := hg_surj (σ 0)
    obtain ⟨t, ht⟩ := hg_surj (σ 1)
    have hst : s ≠ t := fun h => by
      have : σ 0 = σ 1 := by rw [← hs, ← ht, h]
      exact (by decide : (0 : Fin 5) ≠ 1) (σ.injective this)
    have hbase_adj : ∀ p0 p1 p2 p3 p4 : ℝ,
        0 ≤ p0 → p0 ≤ p1 → p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 →
        p2 ^ 2 + (p0 + p1) * (p3 + p4) ≤
          p0 * p1 + p1 * p2 + p2 * p3 + p3 * p4 + p4 * p0 := by
      intro p0 p1 p2 p3 p4 h0 h1 h2 h3 h4; nlinarith
    have hmin_ge : ∀ (v0 v1 v2 v3 v4 : ℝ),
        0 ≤ v0 → v0 ≤ v1 → v1 ≤ v2 → v2 ≤ v3 → v3 ≤ v4 →
        ∀ (x2 x3 x4 : Fin 3), x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
        let f : Fin 3 → ℝ := ![v2, v3, v4]
        v2 ^ 2 + (v0 + v1) * (v3 + v4) ≤
          min (v0 * v1 + v1 * f x2 + f x2 * f x3 + f x3 * f x4 + f x4 * v0)
              (v0 * f x2 + f x2 * v1 + v1 * f x3 + f x3 * f x4 + f x4 * v0) := by
      intro v0 v1 v2 v3 v4 h0 h1 h2 h3 h4 x2 x3 x4 h23 h24 h34 f
      set d1 := v1 - v0; set d2 := v2 - v1; set d3 := v3 - v2; set d4 := v4 - v3
      have hd1 : 0 ≤ d1 := sub_nonneg.mpr h1
      have hd2 : 0 ≤ d2 := sub_nonneg.mpr h2
      have hd3 : 0 ≤ d3 := sub_nonneg.mpr h3
      have hd4 : 0 ≤ d4 := sub_nonneg.mpr h4
      have hv1 : v1 = v0 + d1 := by dsimp only [d1]; ring
      have hv2 : v2 = v0 + d1 + d2 := by dsimp only [d1, d2]; ring
      have hv3 : v3 = v0 + d1 + d2 + d3 := by dsimp only [d1, d2, d3]; ring
      have hv4 : v4 = v0 + d1 + d2 + d3 + d4 := by dsimp only [d1, d2, d3, d4]; ring
      fin_cases x2 <;> fin_cases x3 <;> fin_cases x4 <;>
        first
        | contradiction
        | (dsimp only [f]; simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]; refine le_min ?_ ?_ <;>
            (rw [hv1, hv2, hv3, hv4, ← sub_nonneg]; ring_nf; positivity))
    -- Match the remaining 3 positions of the cycle against `(σ 2, σ 3, σ 4)`!
    have hrem : ∀ (q2 q3 q4 : Fin 5),
        q2 ≠ σ 0 → q2 ≠ σ 1 → q3 ≠ σ 0 → q3 ≠ σ 1 → q4 ≠ σ 0 → q4 ≠ σ 1 →
        q2 ≠ q3 → q2 ≠ q4 → q3 ≠ q4 →
        c ^ 2 + (a + b) * (d + e) ≤
          min (w (σ 0) * w (σ 1) + w (σ 1) * w q2 + w q2 * w q3 + w q3 * w q4 + w q4 * w (σ 0))
              (w (σ 0) * w q2 + w q2 * w (σ 1) + w (σ 1) * w q3 + w q3 * w q4 + w q4 * w (σ 0)) := by
      intro q2 q3 q4 h20 h21 h30 h31 h40 h41 h23' h24' h34'
      have hidx : ∀ q : Fin 5, q ≠ σ 0 → q ≠ σ 1 → ∃ x : Fin 3, q = σ ⟨x.val + 2, by omega⟩ := fun q h0 h1 => by
        obtain ⟨k, rfl⟩ := σ.surjective q
        have hk0 : k ≠ 0 := fun h => h0 (by rw [h])
        have hk1 : k ≠ 1 := fun h => h1 (by rw [h])
        fin_cases k
        · exact (hk0 rfl).elim
        · exact (hk1 rfl).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨x2, hx2⟩ := hidx q2 h20 h21
      obtain ⟨x3, hx3⟩ := hidx q3 h30 h31
      obtain ⟨x4, hx4⟩ := hidx q4 h40 h41
      have hx23 : x2 ≠ x3 := fun h => h23' (by rw [hx2, hx3, h])
      have hx24 : x2 ≠ x4 := fun h => h24' (by rw [hx2, hx4, h])
      have hx34 : x3 ≠ x4 := fun h => h34' (by rw [hx3, hx4, h])
      have h := hmin_ge a b c d e ha_nn h01 h12 h23 h34 x2 x3 x4 hx23 hx24 hx34
      have hf2 : w q2 = (![c, d, e] : Fin 3 → ℝ) x2 := by rw [hx2]; fin_cases x2 <;> rfl
      have hf3 : w q3 = (![c, d, e] : Fin 3 → ℝ) x3 := by rw [hx3]; fin_cases x3 <;> rfl
      have hf4 : w q4 = (![c, d, e] : Fin 3 → ℝ) x4 := by rw [hx4]; fin_cases x4 <;> rfl
      rw [hf2, hf3, hf4]; exact h
    have hdiff : t - s = 1 ∨ t - s = 2 ∨ t - s = 3 ∨ t - s = 4 :=
      (by decide : ∀ z : Fin 5, z ≠ 0 → z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) (t - s) (sub_ne_zero.mpr hst.symm)
    have hg_ne : ∀ i j : Fin 5, i ≠ j → g i ≠ g j := fun i j h heq => h (hg_inj heq)
    have hadd_ne : ∀ (x : Fin 5) (a b : Fin 5), a ≠ b → x + a ≠ x + b := fun x a b h heq =>
      h (add_left_cancel heq)
    have hadd_ne0 : ∀ (x : Fin 5) (a : Fin 5), a ≠ 0 → x ≠ x + a := fun x a h heq =>
      h (add_left_cancel (a := x) (by simpa using heq.symm))
    have hsub_ne : ∀ (x : Fin 5) (a b : Fin 5), a ≠ b → x - a ≠ x - b := fun x a b h heq =>
      h (sub_right_inj.mp heq)
    have hsub_ne0 : ∀ (x : Fin 5) (a : Fin 5), a ≠ 0 → x ≠ x - a := fun x a h heq => by
      have : x - 0 ≠ x - a := hsub_ne x 0 a h.symm
      exact this (by simpa using heq)
    rcases hdiff with hd1 | hd2 | hd3 | hd4
    · have ht_eq : t = s + 1 := by rw [← add_comm 1 s]; exact eq_add_of_sub_eq hd1
      have h := hrem (g (s + 2)) (g (s + 3)) (g (s + 4))
        (hs ▸ hg_ne _ _ (hadd_ne0 s 2 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hadd_ne s 2 1 (by decide)))
        (hs ▸ hg_ne _ _ (hadd_ne0 s 3 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hadd_ne s 3 1 (by decide)))
        (hs ▸ hg_ne _ _ (hadd_ne0 s 4 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hadd_ne s 4 1 (by decide)))
        (hg_ne _ _ (hadd_ne s 2 3 (by decide)))
        (hg_ne _ _ (hadd_ne s 2 4 (by decide)))
        (hg_ne _ _ (hadd_ne s 3 4 (by decide)))
      exact le_trans h (le_trans (min_le_left _ _) (by rw [hT5_eq s, ← hs, ← ht_eq, ← ht]))
    · have ht_eq : t = s + 2 := by rw [← add_comm 2 s]; exact eq_add_of_sub_eq hd2
      have h := hrem (g (s + 1)) (g (s + 3)) (g (s + 4))
        (hs ▸ hg_ne _ _ (hadd_ne0 s 1 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hadd_ne s 1 2 (by decide)))
        (hs ▸ hg_ne _ _ (hadd_ne0 s 3 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hadd_ne s 3 2 (by decide)))
        (hs ▸ hg_ne _ _ (hadd_ne0 s 4 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hadd_ne s 4 2 (by decide)))
        (hg_ne _ _ (hadd_ne s 1 3 (by decide)))
        (hg_ne _ _ (hadd_ne s 1 4 (by decide)))
        (hg_ne _ _ (hadd_ne s 3 4 (by decide)))
      have h_eq : min (w (σ 0) * w (σ 1) + w (σ 1) * w (g (s + 1)) + w (g (s + 1)) * w (g (s + 3)) + w (g (s + 3)) * w (g (s + 4)) + w (g (s + 4)) * w (σ 0))
          (w (σ 0) * w (g (s + 1)) + w (g (s + 1)) * w (σ 1) + w (σ 1) * w (g (s + 3)) + w (g (s + 3)) * w (g (s + 4)) + w (g (s + 4)) * w (σ 0)) ≤ T5 := by
        have hT' : w (σ 0) * w (g (s + 1)) + w (g (s + 1)) * w (σ 1) + w (σ 1) * w (g (s + 3)) + w (g (s + 3)) * w (g (s + 4)) + w (g (s + 4)) * w (σ 0) = T5 := by
          rw [← hs, ← ht, ht_eq]; exact (hT5_eq s).symm
        exact hT' ▸ min_le_right _ _
      exact le_trans h h_eq
    · have ht_eq : t = s - 2 := by
        have : s - t = 2 := by
          have : -(t - s) = s - t := neg_sub t s
          rw [← this, hd3]; decide
        have : s = t + 2 := by rw [← add_comm 2 t]; exact eq_add_of_sub_eq this
        rw [this]; exact (add_sub_cancel_right t 2).symm
      have h := hrem (g (s - 1)) (g (s - 3)) (g (s - 4))
        (hs ▸ hg_ne _ _ (hsub_ne0 s 1 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hsub_ne s 1 2 (by decide)))
        (hs ▸ hg_ne _ _ (hsub_ne0 s 3 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hsub_ne s 3 2 (by decide)))
        (hs ▸ hg_ne _ _ (hsub_ne0 s 4 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hsub_ne s 4 2 (by decide)))
        (hg_ne _ _ (hsub_ne s 1 3 (by decide)))
        (hg_ne _ _ (hsub_ne s 1 4 (by decide)))
        (hg_ne _ _ (hsub_ne s 3 4 (by decide)))
      have h_eq : min (w (σ 0) * w (σ 1) + w (σ 1) * w (g (s - 1)) + w (g (s - 1)) * w (g (s - 3)) + w (g (s - 3)) * w (g (s - 4)) + w (g (s - 4)) * w (σ 0))
          (w (σ 0) * w (g (s - 1)) + w (g (s - 1)) * w (σ 1) + w (σ 1) * w (g (s - 3)) + w (g (s - 3)) * w (g (s - 4)) + w (g (s - 4)) * w (σ 0)) ≤ T5 := by
        have hT' : w (σ 0) * w (g (s - 1)) + w (g (s - 1)) * w (σ 1) + w (σ 1) * w (g (s - 3)) + w (g (s - 3)) * w (g (s - 4)) + w (g (s - 4)) * w (σ 0) = T5 := by
          rw [← hs, ← ht, ht_eq]; exact (hT5_rev s).symm
        exact hT' ▸ min_le_right _ _
      exact le_trans h h_eq
    · have ht_eq : t = s - 1 := by
        have : s - t = 1 := by
          have : -(t - s) = s - t := neg_sub t s
          rw [← this, hd4]; decide
        have : s = t + 1 := by rw [← add_comm 1 t]; exact eq_add_of_sub_eq this
        rw [this]; exact (add_sub_cancel_right t 1).symm
      have h := hrem (g (s - 2)) (g (s - 3)) (g (s - 4))
        (hs ▸ hg_ne _ _ (hsub_ne0 s 2 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hsub_ne s 2 1 (by decide)))
        (hs ▸ hg_ne _ _ (hsub_ne0 s 3 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hsub_ne s 3 1 (by decide)))
        (hs ▸ hg_ne _ _ (hsub_ne0 s 4 (by decide)).symm)
        (ht ▸ ht_eq ▸ hg_ne _ _ (hsub_ne s 4 1 (by decide)))
        (hg_ne _ _ (hsub_ne s 2 3 (by decide)))
        (hg_ne _ _ (hsub_ne s 2 4 (by decide)))
        (hg_ne _ _ (hsub_ne s 3 4 (by decide)))
      have h_eq : min (w (σ 0) * w (σ 1) + w (σ 1) * w (g (s - 2)) + w (g (s - 2)) * w (g (s - 3)) + w (g (s - 3)) * w (g (s - 4)) + w (g (s - 4)) * w (σ 0))
          (w (σ 0) * w (g (s - 2)) + w (g (s - 2)) * w (σ 1) + w (σ 1) * w (g (s - 3)) + w (g (s - 3)) * w (g (s - 4)) + w (g (s - 4)) * w (σ 0)) ≤ T5 := by
        have hT' : w (σ 0) * w (σ 1) + w (σ 1) * w (g (s - 2)) + w (g (s - 2)) * w (g (s - 3)) + w (g (s - 3)) * w (g (s - 4)) + w (g (s - 4)) * w (σ 0) = T5 := by
          rw [← hs, ← ht, ht_eq]; exact (hT5_rev s).symm
        exact hT' ▸ min_le_left _ _
      exact le_trans h h_eq
  -- Case A: uniform on the cheapest 3 works when `1 + 4r + 2rs ≥ (2/3)(2r + 1)^2`
  by_cases hcaseA : (2 / 3) * (2 * r + 1) ^ 2 ≤ 1 + 4 * r + 2 * r * s
  · let u : Fin 5 → ℝ := fun k =>
      if k = σ 0 ∨ k = σ 1 ∨ k = σ 2 then 1 / 3 else 0
    refine ⟨u, fun k => by dsimp only [u]; split_ifs <;> norm_num,
      fun k => by dsimp only [u]; split_ifs <;> norm_num, ?_, ?_⟩
    · rw [← Equiv.sum_comp σ, Fin.sum_univ_five]; dsimp only [u]
      simp [σ.injective.eq_iff]; norm_num
    · have hC : ∑ k : Fin 5, u k * w k = c * (2 * r + 1) / 3 := by
        rw [← Equiv.sum_comp σ, Fin.sum_univ_five]; dsimp only [u]
        simp [σ.injective.eq_iff]
        dsimp only [r, a, b, c]; have hc_ne : w (σ 2) ≠ 0 := hc_pos.ne'
        field_simp [hc_ne]
      have huN : ∑ k : Fin 5, (u k) ^ 2 = 1 / 3 := by
        rw [← Equiv.sum_comp σ, Fin.sum_univ_five]; dsimp only [u]
        simp [σ.injective.eq_iff]; norm_num
      rw [hC, huN]
      nlinarith [mul_le_mul_of_nonneg_left hcaseA (sq_nonneg c), hT_ge]
  push Not at hcaseA
  -- Case B: `r > 2/3` and `0 ≤ s < (8r^2 - 4r - 1) / (6r) ≤ 1/2`
  have hr_gt : 2 / 3 < r := by
    by_contra hle; push Not at hle
    have : 1 + 4 * r - (2 / 3) * (2 * r + 1) ^ 2 ≥ 0 := by nlinarith
    nlinarith [mul_nonneg hr_nn hs_nn]
  have hs_lt : s < (8 * r ^ 2 - 4 * r - 1) / (6 * r) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hs_le_half : s ≤ 1 / 2 := by
    have : (8 * r ^ 2 - 4 * r - 1) / (6 * r) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  set z : ℝ := min (1 / 3) (1 - 4 * r / (2 * r + 3 + s))
  have hden_pos : 0 < 2 * r + 3 + s := by linarith
  have hz_le : z ≤ 1 / 3 := min_le_left _ _
  have hz_ge : 1 / 5 ≤ z := by
    refine le_min (by norm_num) ?_
    have h1 : 4 * r / (2 * r + 3 + s) ≤ 4 / 5 := by
      rw [div_le_iff₀ hden_pos]; linarith
    linarith
  let u : Fin 5 → ℝ := fun k =>
    if k = σ 0 ∨ k = σ 1 then z else (1 - 2 * z) / 3
  refine ⟨u, fun k => by dsimp only [u]; split_ifs <;> linarith,
    fun k => by dsimp only [u]; split_ifs <;> linarith, ?_, ?_⟩
  · rw [← Equiv.sum_comp σ, Fin.sum_univ_five]; dsimp only [u]
    simp [σ.injective.eq_iff]; ring
  have hC : ∑ k : Fin 5, u k * w k = c * (2 * r * z + (3 + s) * (1 - 2 * z) / 3) := by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_five]; dsimp only [u]
    simp [σ.injective.eq_iff]
    dsimp only [r, s, a, b, c, d, e]
    have hc_ne : w (σ 2) ≠ 0 := hc_pos.ne'
    field_simp [hc_ne]; ring
  have huN : 1 - ∑ k : Fin 5, (u k) ^ 2 = (2 + 4 * z - 10 * z ^ 2) / 3 := by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_five]; dsimp only [u]
    simp [σ.injective.eq_iff]; ring
  have hom_pos : 0 < (2 + 4 * z - 10 * z ^ 2) / 3 := by nlinarith
  rw [hC, huN]
  suffices hred : 4 * (2 * r * z + (3 + s) * (1 - 2 * z) / 3) ^ 2 ≤
      (1 + 4 * r + 2 * r * s) * ((2 + 4 * z - 10 * z ^ 2) / 3) by
    nlinarith [mul_le_mul_of_nonneg_left hred (sq_nonneg c), hT_ge]
  by_cases hclip : 1 - 4 * r / (2 * r + 3 + s) ≤ 1 / 3
  · -- Unclipped: `z = 1 - 4r / (2r + 3 + s)`
    have hzeq : z = 1 - 4 * r / (2 * r + 3 + s) := min_eq_right hclip
    rw [hzeq]
    have hdiff : (1 + 4 * r + 2 * r * s) *
          ((2 + 4 * (1 - 4 * r / (2 * r + 3 + s)) - 10 * (1 - 4 * r / (2 * r + 3 + s)) ^ 2) / 3) -
          4 * (2 * r * (1 - 4 * r / (2 * r + 3 + s)) +
            (3 + s) * (1 - 2 * (1 - 4 * r / (2 * r + 3 + s))) / 3) ^ 2 =
        ((2 + 4 * (1 - 4 * r / (2 * r + 3 + s)) - 10 * (1 - 4 * r / (2 * r + 3 + s)) ^ 2) / 3) *
          (4 * (1 - r) ^ 2 + 2 * (1 - r) * s + s ^ 2 / 3) := by
      field_simp [hden_pos.ne']; ring
    have hom_pos' : 0 < (2 + 4 * (1 - 4 * r / (2 * r + 3 + s)) -
        10 * (1 - 4 * r / (2 * r + 3 + s)) ^ 2) / 3 := by rwa [← hzeq]
    have hpos2 : 0 ≤ 4 * (1 - r) ^ 2 + 2 * (1 - r) * s + s ^ 2 / 3 := by nlinarith
    nlinarith
  · -- Clipped: `z = 1/3`, `s > 4r - 3` (actually `s ≥ 4r - 3`)
    push Not at hclip
    have hzeq : z = 1 / 3 := min_eq_left hclip.le
    rw [hzeq]
    have hs_ge : 4 * r - 3 ≤ s := by
      have h1 : 4 * r / (2 * r + 3 + s) < 2 / 3 := by linarith only [hclip]
      have h2 := (div_lt_iff₀ hden_pos).mp h1
      linarith only [h2]
    -- Scaled difference is `(4/27) * (-12 r^2 + 8 r + 2 + (6r - 2) s - s^2 / 3)`
    have hdiff : (1 + 4 * r + 2 * r * s) * ((2 + 4 * (1 / 3) - 10 * (1 / 3) ^ 2) / 3) -
        4 * (2 * r * (1 / 3) + (3 + s) * (1 - 2 * (1 / 3)) / 3) ^ 2 =
        (4 / 27) * (-12 * r ^ 2 + 8 * r + 2 + (6 * r - 2) * s - s ^ 2 / 3) := by ring
    rw [show (4 * (2 * r * (1 / 3) + (3 + s) * (1 - 2 * (1 / 3)) / 3) ^ 2 ≤
          (1 + 4 * r + 2 * r * s) * ((2 + 4 * (1 / 3) - 10 * (1 / 3) ^ 2) / 3)) ↔
          (0 : ℝ) ≤ (1 + 4 * r + 2 * r * s) * ((2 + 4 * (1 / 3) - 10 * (1 / 3) ^ 2) / 3) -
          4 * (2 * r * (1 / 3) + (3 + s) * (1 - 2 * (1 / 3)) / 3) ^ 2 from sub_nonneg.symm, hdiff]
    refine mul_nonneg (div_nonneg (by norm_num) (by norm_num)) ?_
    set s0 : ℝ := max 0 (4 * r - 3)
    have hs0_le : s0 ≤ s := max_le hs_nn hs_ge
    have hmono : -12 * r ^ 2 + 8 * r + 2 + (6 * r - 2) * s0 - s0 ^ 2 / 3 ≤
        -12 * r ^ 2 + 8 * r + 2 + (6 * r - 2) * s - s ^ 2 / 3 := by
      have hfac : (-12 * r ^ 2 + 8 * r + 2 + (6 * r - 2) * s - s ^ 2 / 3) -
          (-12 * r ^ 2 + 8 * r + 2 + (6 * r - 2) * s0 - s0 ^ 2 / 3) =
          (s - s0) * (6 * r - 2 - (s + s0) / 3) := by ring
      have : 0 ≤ (s - s0) * (6 * r - 2 - (s + s0) / 3) :=
        mul_nonneg (by linarith only [hs0_le])
          (by linarith only [hr_gt, hs_le_half, hs0_le])
      linarith only [hfac, this]
    have hbase : 0 ≤ -12 * r ^ 2 + 8 * r + 2 + (6 * r - 2) * s0 - s0 ^ 2 / 3 := by
      by_cases hr34 : r ≤ 3 / 4
      · have hs0_eq : s0 = 0 := max_eq_left (by linarith only [hr34])
        rw [hs0_eq]
        nlinarith only [hr_gt, hr34]
      · push Not at hr34
        have hs0_eq : s0 = 4 * r - 3 := max_eq_right (by linarith only [hr34])
        rw [hs0_eq]
        nlinarith only [hr34, hr_le]
    linarith only [hmono, hbase]

set_option maxHeartbeats 600000 in
/-- **Turn 27 Theorem 2 (`dag_turn27_trackA.md` §1): Five-Cycle Out-Neighborhoods at `q = 4`!**
If every out-neighborhood `O_i` induces a directed 5-cycle, distinct rows have at most one common
exit, and every directed gap admits at most three two-step paths, then `D_{4,1} ≥ 0` holds for
ALL weights `x ≥ 0` and ALL prices `v ≥ 0`! -/
theorem five_cycle_out_radius_one_q4
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (hQF : QFree 4 D)
    (cyc : V → Fin 5 → V)
    (hcyc_inj : ∀ i : V, Function.Injective (cyc i))
    (hcyc_out : ∀ i : V, D.out i = Finset.univ.image (cyc i))
    (hcyc_adj : ∀ i : V, ∀ a b : Fin 5, D.adj (cyc i a) (cyc i b) ↔ b = a + 1)
    (hinter : ∀ i k : V, i ≠ k → (D.out i ∩ D.out k).card ≤ 1)
    (hgap3 : ∀ i k : V, k ∈ D.gapSet i →
      ((D.out i).filter (fun j => D.adj j k)).card ≤ 3) :
    RadiusHolds 4 D 1 := by
  refine radiusHolds_of_unit (by omega) fun x v hx hx_sum hv => ?_
  set ρ : ℝ := ∑ i : V, (x i) ^ 2
  set K : ℝ := (1 - ρ) / 2
  set T : ℝ := D.Tform x
  set E : ℝ := D.Eform x
  have hT_nn : 0 ≤ T := D.Tform_nonneg hx
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ_le : ρ ≤ 1 := by
    have hle : ∀ i : V, (x i) ^ 2 ≤ x i := fun i => by
      have : x i ≤ 1 := by rw [← hx_sum]; exact Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ i)
      nlinarith [hx i]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i]
  have hK_nn : 0 ≤ K := by dsimp only [K]; linarith
  have hK_le : K ≤ 1 / 2 := by dsimp only [K]; linarith
  have hEK : E + T = K := by
    have := D.Tform_eq_K_sub_E x; rw [hx_sum] at this; dsimp only [E, T, K]; linarith
  have h4_eq : (2 / ((4 : ℝ) * ((4 : ℝ) - 2))) = 1 / 4 := by norm_num
  -- Case 1: Holding when `T ≥ K / 2`
  by_cases hhold : K / 2 ≤ T
  · refine holding_shipment_sufficient (by omega) D 1 hx hx_sum ?_ hv
    rw [show (((4 : ℕ) : ℝ) - 2) * ((1 - ∑ i : V, (x i) ^ 2) / 2) / ((4 : ℕ) : ℝ) = K / 2 by
      dsimp only [K]; norm_num; ring]
    exact hhold
  push Not at hhold
  -- Helper: split `D.outSum x (cyc i a) = x (cyc i (a + 1)) + x(O_{cyc i a} \ O_i)`
  have hout_split : ∀ i : V, ∀ a : Fin 5,
      D.outSum x (cyc i a) = x (cyc i (a + 1)) + ∑ k ∈ D.out (cyc i a) \ D.out i, x k := fun i a => by
    dsimp only [OrientedDigraph.outSum]
    have hsp := Finset.sum_sdiff (s₁ := D.out i ∩ D.out (cyc i a)) (s₂ := D.out (cyc i a))
      (f := x) Finset.inter_subset_right
    have heq1 : D.out (cyc i a) \ (D.out i ∩ D.out (cyc i a)) = D.out (cyc i a) \ D.out i := by
      ext k; simp [and_comm]
    have heq2 : D.out i ∩ D.out (cyc i a) = {cyc i (a + 1)} := by
      ext k; simp only [Finset.mem_inter, OrientedDigraph.mem_out, Finset.mem_singleton, hcyc_out i,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨b, rfl⟩, hadj⟩; rw [(hcyc_adj i a b).mp hadj]
      · rintro rfl; exact ⟨⟨a + 1, rfl⟩, (hcyc_adj i a (a + 1)).mpr rfl⟩
    rw [heq1, heq2, Finset.sum_singleton] at hsp; linarith
  -- Case 2: Uniform on all 5 exits when `K + 2 T ≤ √5 * √T`
  set τ : ℝ := Real.sqrt T
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg T
  have hτ_sq : τ ^ 2 = T := Real.sq_sqrt hT_nn
  by_cases hunif : K + 2 * T ≤ Real.sqrt 5 * τ
  · let M : V → V → ℝ := fun i j => if j ∈ D.out i then 1 / 5 else 0
    refine stochastic_shipment_implies_radius_r (by omega) D 1 hx hx_sum M
      (fun i j => by dsimp only [M]; split_ifs <;> norm_num)
      (fun i => by
        dsimp only [M]; rw [Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, hcyc_out i, Finset.card_image_of_injective _ (hcyc_inj i),
          Finset.card_fin, nsmul_eq_mul]; norm_num)
      (fun i j h => by
        dsimp only [M] at h; split_ifs at h with hm
        · exact D.reachWithin_of_adj le_rfl (OrientedDigraph.mem_out_mp hm)
        · norm_num at h)
      ?_ hv
    set u : V → ℝ := fun j => ∑ i : V, x i * M i j
    have hcost : ∑ j : V, u j * D.outSum x j ≤ (K + 2 * T) / 5 := by
      have hrew : ∑ j : V, u j * D.outSum x j =
          (∑ i : V, x i * ∑ a : Fin 5, D.outSum x (cyc i a)) / 5 := by
        dsimp only [u, M]
        calc ∑ j : V, (∑ i : V, x i * if j ∈ D.out i then (1 : ℝ) / 5 else 0) * D.outSum x j
            = ∑ i : V, x i * (∑ j ∈ D.out i, D.outSum x j) / 5 := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              calc ∑ j : V, x i * (if j ∈ D.out i then (1 : ℝ) / 5 else 0) * D.outSum x j
                  = ∑ j ∈ D.out i, x i * D.outSum x j / 5 := by
                    rw [show D.out i = Finset.univ.filter (· ∈ D.out i) by ext j; simp, Finset.sum_filter]
                    exact Finset.sum_congr rfl fun j _ => by
                      by_cases hj : j ∈ D.out i <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj, ↓reduceIte] <;> ring
                _ = x i * (∑ j ∈ D.out i, D.outSum x j) / 5 := by
                    rw [← Finset.sum_div, Finset.mul_sum]
          _ = _ := by
              rw [← Finset.sum_div]; congr 1
              exact Finset.sum_congr rfl fun i _ => by
                rw [hcyc_out i, Finset.sum_image (fun a _ b _ h => hcyc_inj i h)]
      have hext : ∑ i : V, x i * ∑ a : Fin 5, ∑ k ∈ D.out (cyc i a) \ D.out i, x k ≤ 3 * T := by
        have hrow : ∀ i : V, ∑ a : Fin 5, ∑ k ∈ D.out (cyc i a) \ D.out i, x k ≤ 3 * D.gapSum x i := fun i => by
          calc ∑ a : Fin 5, ∑ k ∈ D.out (cyc i a) \ D.out i, x k
              ≤ ∑ a : Fin 5, ∑ k ∈ D.gapSet i, if D.adj (cyc i a) k then x k else 0 :=
                Finset.sum_le_sum fun a _ => by
                  rw [← Finset.sum_filter]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
                    Finset.mem_filter.mpr ⟨qfree_exit_in_gapSet hQF (by omega)
                      (by rw [← OrientedDigraph.mem_out, hcyc_out i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a))
                      (OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hk).1)
                      (fun h => (Finset.mem_sdiff.mp hk).2 (OrientedDigraph.mem_out_mpr h)),
                      OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hk).1⟩)
                    fun k _ _ => hx k
            _ = ∑ k ∈ D.gapSet i, ((D.out i).filter (fun j => D.adj j k)).card * x k := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
                rw [hcyc_out i, Finset.filter_image, Finset.card_image_of_injective _ (hcyc_inj i)]
            _ ≤ ∑ k ∈ D.gapSet i, 3 * x k :=
                Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
                  (by exact_mod_cast hgap3 i k hk) (hx k)
            _ = 3 * D.gapSum x i := (Finset.mul_sum _ _ _).symm
        -- No opposite two-step paths on a gap (`QFree 4 D`)! So each unordered gap is hit at most `3` times total!
        let twoStep (i k : V) : Prop := k ∈ D.gapSet i ∧ ∃ j ∈ D.out i, D.adj j k
        let : DecidableRel twoStep := fun i k => inferInstanceAs (Decidable (_ ∧ _))
        have hno_opp : ∀ i k : V, twoStep i k → ¬ twoStep k i := fun i k ⟨_, j1, hj1, h1⟩ ⟨_, j2, hj2, h2⟩ =>
          qfree_no_four_cycle hQF (by omega) (OrientedDigraph.mem_out_mp hj1) h1
            (OrientedDigraph.mem_out_mp hj2) h2
        have hrow2 : ∀ i : V, ∑ a : Fin 5, ∑ k ∈ D.out (cyc i a) \ D.out i, x k ≤
            ∑ k ∈ D.gapSet i, if twoStep i k then 3 * x k else 0 := fun i => by
          calc ∑ a : Fin 5, ∑ k ∈ D.out (cyc i a) \ D.out i, x k
              ≤ ∑ a : Fin 5, ∑ k ∈ D.gapSet i, if D.adj (cyc i a) k then x k else 0 :=
                Finset.sum_le_sum fun a _ => by
                  rw [← Finset.sum_filter]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
                    Finset.mem_filter.mpr ⟨qfree_exit_in_gapSet hQF (by omega)
                      (by rw [← OrientedDigraph.mem_out, hcyc_out i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a))
                      (OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hk).1)
                      (fun h => (Finset.mem_sdiff.mp hk).2 (OrientedDigraph.mem_out_mpr h)),
                      OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hk).1⟩)
                    fun k _ _ => hx k
            _ = ∑ k ∈ D.gapSet i, ((D.out i).filter (fun j => D.adj j k)).card * x k := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
                rw [hcyc_out i, Finset.filter_image, Finset.card_image_of_injective _ (hcyc_inj i)]
            _ ≤ ∑ k ∈ D.gapSet i, if twoStep i k then 3 * x k else 0 :=
                Finset.sum_le_sum fun k hk => by
                  by_cases ht : twoStep i k
                  · rw [ite_eq_left ht]
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgap3 i k hk) (hx k)
                  · rw [ite_eq_right ht]
                    have hempty : (D.out i).filter (fun j => D.adj j k) = ∅ :=
                      Finset.filter_eq_empty_iff.mpr fun j hj hadj => ht ⟨hk, j, hj, hadj⟩
                    rw [hempty]; simp
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hrow2 i) (hx i)
        have hsym : ∑ i : V, ∑ k : V, (if twoStep i k then x i * x k else 0) =
            ∑ i : V, ∑ k : V, if twoStep k i then x i * x k else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        have hle_gap : 2 * ∑ i : V, ∑ k : V, (if twoStep i k then x i * x k else 0) ≤
            ∑ i : V, x i * D.gapSum x i := by
          have : 2 * ∑ i : V, ∑ k : V, (if twoStep i k then x i * x k else 0) =
              ∑ i : V, ∑ k : V, ((if twoStep i k then x i * x k else 0) +
                (if twoStep k i then x i * x k else 0)) := by
            have h0 : 2 * ∑ i : V, ∑ k : V, (if twoStep i k then x i * x k else 0) =
                (∑ i : V, ∑ k : V, if twoStep i k then x i * x k else 0) +
                  ∑ i : V, ∑ k : V, if twoStep k i then x i * x k else 0 := by linarith
            rw [h0, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
          rw [this]
          calc _ ≤ ∑ i : V, ∑ k : V, if k ∈ D.gapSet i then x i * x k else 0 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
                  by_cases h1 : twoStep i k
                  · have h2 : ¬ twoStep k i := hno_opp i k h1
                    simp [h1, h2, h1.1]
                  · by_cases h2 : twoStep k i
                    · simp [h1, h2, D.gapSet_symm.mp h2.1]
                    · simp only [h1, h2, ↓reduceIte, add_zero]
                      split_ifs <;> [exact mul_nonneg (hx i) (hx k); norm_num]
            _ = ∑ i : V, x i * D.gapSum x i := Finset.sum_congr rfl fun i _ => by
                rw [OrientedDigraph.gapSum, Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        have hLHS_eq : ∑ i : V, x i * ∑ k ∈ D.gapSet i, (if twoStep i k then 3 * x k else 0) =
            3 * ∑ i : V, ∑ k : V, if twoStep i k then x i * x k else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          have h_ext : ∑ k ∈ D.gapSet i, (if twoStep i k then 3 * x k else 0) =
              ∑ k : V, if twoStep i k then 3 * x k else 0 := by
            refine Finset.sum_subset (Finset.subset_univ (D.gapSet i)) fun k _ hk => by
              have : ¬ twoStep i k := fun h => hk h.1
              simp only [this, ↓reduceIte]
          calc ∑ k ∈ D.gapSet i, x i * (if twoStep i k then 3 * x k else 0)
              = x i * ∑ k ∈ D.gapSet i, (if twoStep i k then 3 * x k else 0) := (Finset.mul_sum _ _ _).symm
            _ = x i * ∑ k : V, (if twoStep i k then 3 * x k else 0) := congrArg (x i * ·) h_ext
            _ = ∑ k : V, 3 * (if twoStep i k then x i * x k else 0) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        dsimp only [T, OrientedDigraph.Tform]; linarith
      rw [hrew]
      have hsp : ∑ i : V, x i * ∑ a : Fin 5, D.outSum x (cyc i a) =
          E + ∑ i : V, x i * ∑ a : Fin 5, ∑ k ∈ D.out (cyc i a) \ D.out i, x k := by
        have h1 : ∀ i : V, ∑ a : Fin 5, D.outSum x (cyc i a) =
            D.outSum x i + ∑ a : Fin 5, ∑ k ∈ D.out (cyc i a) \ D.out i, x k := fun i => by
          simp_rw [hout_split i, Finset.sum_add_distrib]
          congr 1; dsimp only [OrientedDigraph.outSum]
          rw [hcyc_out i, Finset.sum_image (fun a _ b _ h => hcyc_inj i h)]
          exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun a => x (cyc i a))
        simp_rw [h1, mul_add, Finset.sum_add_distrib]; rfl
      linarith
    have hu_norm : ∑ j : V, (u j) ^ 2 ≤ 1 / 5 := by
      have hle : ∀ j : V, (u j) ^ 2 ≤ ∑ i : V, x i * (M i j) ^ 2 := fun j => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i => Real.sqrt (x i)) (fun i => Real.sqrt (x i) * M i j)
        have h1 : ∑ i : V, Real.sqrt (x i) * (Real.sqrt (x i) * M i j) = u j :=
          Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← sq, Real.sq_sqrt (hx i)]
        have h2 : ∑ i : V, (Real.sqrt (x i)) ^ 2 = 1 := by
          rw [← hx_sum]; exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hx i)
        have h3 : ∑ i : V, (Real.sqrt (x i) * M i j) ^ 2 = ∑ i : V, x i * (M i j) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hx i)]
        rw [h1, h2, h3, one_mul] at hcs; exact hcs
      calc ∑ j : V, (u j) ^ 2 ≤ ∑ j : V, ∑ i : V, x i * (M i j) ^ 2 := Finset.sum_le_sum fun j _ => hle j
        _ = ∑ i : V, x i * ∑ j : V, (M i j) ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : V, x i * (1 / 5) := Finset.sum_congr rfl fun i _ => by
            congr 1; dsimp only [M]
            calc ∑ j : V, (if j ∈ D.out i then (1 : ℝ) / 5 else 0) ^ 2
                = ∑ j : V, if j ∈ D.out i then (1 / 25 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
              _ = ∑ _j ∈ D.out i, (1 / 25 : ℝ) := by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              _ = 1 / 5 := by
                  rw [Finset.sum_const, hcyc_out i, Finset.card_image_of_injective _ (hcyc_inj i),
                    Finset.card_fin, nsmul_eq_mul]; norm_num
        _ = 1 / 5 := by rw [← Finset.sum_mul, hx_sum, one_mul]
    have h4_eq' : (2 / (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 2))) = 1 / 4 := by norm_num
    rw [h4_eq']
    have hAu_nn : 0 ≤ ∑ j : V, u j * D.outSum x j :=
      Finset.sum_nonneg fun j _ => mul_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (by dsimp only [M]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => hx _)
    have hsq := pow_le_pow_left₀ hAu_nn (le_trans hcost (div_le_div_of_nonneg_right hunif (by norm_num))) 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hτ_sq] at hsq
    nlinarith [hT_nn]
  push Not at hunif
  -- From `hunif` and `hhold`: `τ < 2 K / (√5 + √(5 - 8K))`!
  have h58_pos : 0 < 5 - 8 * K := by linarith
  have hτ_lt : τ < 2 * K / (Real.sqrt 5 + Real.sqrt (5 - 8 * K)) := by
    have hden_pos : 0 < Real.sqrt 5 + Real.sqrt (5 - 8 * K) := by positivity
    have hbig_root : (Real.sqrt 5 + Real.sqrt (5 - 8 * K)) / 4 > τ := by
      have hρ_pos : 0 < ρ := by
        by_contra h0; push Not at h0
        have hz : ∀ i : V, (x i) ^ 2 = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp (le_antisymm h0 hρ_nn) i (Finset.mem_univ i)
        have hsum0 : ∑ i : V, x i = 0 := Finset.sum_eq_zero fun i _ => sq_eq_zero_iff.mp (hz i)
        linarith
      have h1 : 1 < Real.sqrt (5 - 8 * K) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by dsimp only [K]; linarith [hρ_pos])
      have h2 : 2 < Real.sqrt 5 := by
        have : (2 : ℝ) ^ 2 < 5 := by norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) (by rw [Real.sq_sqrt (by norm_num)]; linarith)
      have hτ_le_half : τ ≤ 1 / 2 := by
        have : T < 1 / 4 := by linarith
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      linarith
    have hsmall : (Real.sqrt 5 - Real.sqrt (5 - 8 * K)) / 4 =
        2 * K / (Real.sqrt 5 + Real.sqrt (5 - 8 * K)) := by
      field_simp [hden_pos.ne']
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sq_sqrt h58_pos.le]
    rw [← hsmall]
    have hfac : 2 * τ ^ 2 - Real.sqrt 5 * τ + K =
        2 * (τ - (Real.sqrt 5 - Real.sqrt (5 - 8 * K)) / 4) *
          (τ - (Real.sqrt 5 + Real.sqrt (5 - 8 * K)) / 4) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sq_sqrt h58_pos.le]
    nlinarith [hτ_sq]
  -- Case 3: Apply the local 5-cycle law at every vertex `i`!
  have hloc : ∀ i : V, ∃ u : Fin 5 → ℝ,
      (∀ k : Fin 5, 0 ≤ u k) ∧ (∀ k : Fin 5, u k ≤ 1 / 3) ∧ (∑ k : Fin 5, u k = 1) ∧
      4 * (∑ k : Fin 5, u k * x (cyc i (k + 1))) ^ 2 ≤
        D.Tset (D.out i) x * (1 - ∑ k : Fin 5, (u k) ^ 2) := fun i => by
    obtain ⟨u, hu0, hu3, hus, hsq⟩ := five_cycle_local_law (fun k => x (cyc i (k + 1))) (fun k => hx _)
    refine ⟨u, hu0, hu3, hus, ?_⟩
    have hTeq : D.Tset (D.out i) x =
        x (cyc i 1) * x (cyc i 3) + x (cyc i 3) * x (cyc i 0) + x (cyc i 0) * x (cyc i 2) +
        x (cyc i 2) * x (cyc i 4) + x (cyc i 4) * x (cyc i 1) := by
      dsimp only [OrientedDigraph.Tset]
      have hsum : ∑ a ∈ D.out i, ∑ b ∈ D.gapSet a ∩ D.out i, x a * x b =
          ∑ a : Fin 5, ∑ b : Fin 5, if b = a + 2 ∨ b = a + 3 then x (cyc i a) * x (cyc i b) else 0 := by
        rw [hcyc_out i, Finset.sum_image (fun a _ b _ h => hcyc_inj i h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hfg : D.gapSet (cyc i a) ∩ Finset.univ.image (cyc i) =
            (Finset.univ.filter (fun b : Fin 5 => b = a + 2 ∨ b = a + 3)).image (cyc i) := by
          ext z; simp only [Finset.mem_inter, OrientedDigraph.mem_gapSet, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hne, h1, h2⟩, b, rfl⟩
            refine ⟨b, ?_, rfl⟩
            have hba : b ≠ a := fun h => hne (by rw [h])
            have hb1 : b ≠ a + 1 := fun h => h1 ((hcyc_adj i a b).mpr h)
            have ha1 : a ≠ b + 1 := fun h => h2 ((hcyc_adj i b a).mpr h)
            exact (by decide : ∀ x y : Fin 5, y ≠ x → y ≠ x + 1 → x ≠ y + 1 → y = x + 2 ∨ y = x + 3) a b hba hb1 ha1
          · rintro ⟨b, hba, rfl⟩
            refine ⟨⟨?_, ?_, ?_⟩, b, rfl⟩
            · intro h; exact (by decide : ∀ x y : Fin 5, y = x + 2 ∨ y = x + 3 → y ≠ x) a b hba (hcyc_inj i h)
            · rw [hcyc_adj]; exact (by decide : ∀ x y : Fin 5, y = x + 2 ∨ y = x + 3 → y ≠ x + 1) a b hba
            · rw [hcyc_adj]; exact (by decide : ∀ x y : Fin 5, y = x + 2 ∨ y = x + 3 → x ≠ y + 1) a b hba
        rw [hfg, Finset.sum_image (fun a1 _ b1 _ h => hcyc_inj i h), Finset.sum_filter]
      rw [hsum]
      simp only [Fin.sum_univ_five, Fin.isValue, Fin.reduceAdd, Fin.reduceEq, or_false, or_true, ↓reduceIte]
      ring
    rw [hTeq]
    have heq : x (cyc i (0 + 1)) * x (cyc i (2 + 1)) + x (cyc i (2 + 1)) * x (cyc i (4 + 1)) +
        x (cyc i (4 + 1)) * x (cyc i (1 + 1)) + x (cyc i (1 + 1)) * x (cyc i (3 + 1)) +
        x (cyc i (3 + 1)) * x (cyc i (0 + 1)) =
        x (cyc i 1) * x (cyc i 3) + x (cyc i 3) * x (cyc i 0) + x (cyc i 0) * x (cyc i 2) +
        x (cyc i 2) * x (cyc i 4) + x (cyc i 4) * x (cyc i 1) := by
      simp only [show (0 : Fin 5) + 1 = 1 by decide, show (1 : Fin 5) + 1 = 2 by decide,
        show (2 : Fin 5) + 1 = 3 by decide, show (3 : Fin 5) + 1 = 4 by decide,
        show (4 : Fin 5) + 1 = 0 by decide]
    rw [← heq]; exact hsq
  choose ui hui0 hui3 huis hlocal using hloc
  let M : V → V → ℝ := fun i j =>
    if h : ∃ k : Fin 5, cyc i k = j then ui i h.choose else 0
  have hM_apply : ∀ i : V, ∀ k : Fin 5, M i (cyc i k) = ui i k := fun i k => by
    dsimp only [M]; have hex : ∃ a : Fin 5, cyc i a = cyc i k := ⟨k, rfl⟩
    rw [dite_eq_left hex, hcyc_inj i hex.choose_spec]
  have hM_zero : ∀ i j : V, j ∉ D.out i → M i j = 0 := fun i j hj => by
    dsimp only [M]; rw [dite_eq_right]; rintro ⟨k, rfl⟩
    exact hj (by rw [hcyc_out i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => by
    by_cases hj : j ∈ D.out i
    · rw [hcyc_out i] at hj; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      rw [hM_apply]; exact hui0 i k
    · rw [hM_zero i j hj]
  have hM_le3 : ∀ i j, M i j ≤ 1 / 3 := fun i j => by
    by_cases hj : j ∈ D.out i
    · rw [hcyc_out i] at hj; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      rw [hM_apply]; exact hui3 i k
    · rw [hM_zero i j hj]; norm_num
  have hM_row : ∀ i : V, ∑ j : V, M i j = 1 := fun i => by
    calc ∑ j : V, M i j = ∑ j ∈ D.out i, M i j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hM_zero i j hj
      _ = ∑ k : Fin 5, ui i k := by
          rw [hcyc_out i, Finset.sum_image (fun a _ b _ h => hcyc_inj i h)]
          exact Finset.sum_congr rfl fun k _ => hM_apply i k
      _ = 1 := huis i
  have hM_supp : ∀ i j, 0 < M i j → D.ReachWithin 1 i j := fun i j h => by
    by_contra hnr
    have hno : j ∉ D.out i := fun hm => hnr (D.reachWithin_of_adj le_rfl (OrientedDigraph.mem_out_mp hm))
    rw [hM_zero i j hno] at h; linarith
  refine stochastic_shipment_implies_radius_r (by omega) D 1 hx hx_sum M hM_nn hM_row hM_supp ?_ hv
  set u : V → ℝ := fun j => ∑ i : V, x i * M i j
  let rowN (i : V) : ℝ := ∑ k : Fin 5, (ui i k) ^ 2
  have hrowN_ge : ∀ i : V, 1 / 5 ≤ rowN i := fun i => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5)) (fun _ => (1 : ℝ)) (ui i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, huis i] at hcs
    norm_num at hcs; change 1 ≤ 5 * rowN i at hcs; linarith
  have hrowN_le : ∀ i : V, rowN i ≤ 1 := fun i => by
    have : ∑ k : Fin 5, (ui i k) ^ 2 ≤ ∑ k : Fin 5, ui i k :=
      Finset.sum_le_sum fun k _ => by nlinarith [hui0 i k, hui3 i k]
    linarith [huis i]
  set Bx : ℝ := ∑ i : V, (x i) ^ 2 * (1 - rowN i)
  have hBx_nn : 0 ≤ Bx := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by linarith [hrowN_le i])
  have hBx_le : Bx ≤ (4 / 5) * ρ := by
    dsimp only [Bx, ρ]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hrowN_ge i, sq_nonneg (x i)]
  -- `∑_i T(O_i) ≤ T` since distinct `O_i` share at most 1 vertex, hence NO gap pair!
  have hsum_Ti : ∑ i : V, D.Tset (D.out i) x ≤ T := by
    have hdisj : ∀ a b : V, b ∈ D.gapSet a →
        ∀ i k : V, a ∈ D.out i → b ∈ D.out i → a ∈ D.out k → b ∈ D.out k → i = k :=
      fun a b hgap i k hai hbi hak hbk => by
        by_contra hne
        have hpair : ({a, b} : Finset V) ⊆ D.out i ∩ D.out k := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
        have hc := Finset.card_le_card hpair
        rw [Finset.card_pair (OrientedDigraph.mem_gapSet_mp hgap).1.symm] at hc
        linarith [hinter i k hne]
    have h2 : ∑ i : V, ∑ a ∈ D.out i, ∑ b ∈ D.gapSet a ∩ D.out i, x a * x b ≤
        ∑ a : V, x a * D.gapSum x a := by
      have hrew : ∑ i : V, ∑ a ∈ D.out i, ∑ b ∈ D.gapSet a ∩ D.out i, x a * x b =
          ∑ a : V, ∑ b ∈ D.gapSet a,
            (∑ i : V, if a ∈ D.out i ∧ b ∈ D.out i then x a * x b else 0) := by
        calc ∑ i : V, ∑ a ∈ D.out i, ∑ b ∈ D.gapSet a ∩ D.out i, x a * x b
            = ∑ i : V, ∑ a : V, ∑ b ∈ D.gapSet a, if a ∈ D.out i ∧ b ∈ D.out i then x a * x b else 0 :=
              Finset.sum_congr rfl fun i _ => by
                calc ∑ a ∈ D.out i, ∑ b ∈ D.gapSet a ∩ D.out i, x a * x b
                    = ∑ a : V, if a ∈ D.out i then ∑ b ∈ D.gapSet a ∩ D.out i, x a * x b else 0 := by
                      rw [Finset.sum_ite_mem, Finset.univ_inter]
                  _ = _ := Finset.sum_congr rfl fun a _ => by
                      by_cases ha : a ∈ D.out i
                      · simp only [ha, ↓reduceIte, true_and]
                        rw [show D.gapSet a ∩ D.out i = (D.gapSet a).filter (· ∈ D.out i) by
                          ext b; simp [and_comm], Finset.sum_filter]
                      · simp [ha]
          _ = _ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hrew]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [OrientedDigraph.gapSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      by_cases hex : ∃ i : V, a ∈ D.out i ∧ b ∈ D.out i
      · obtain ⟨i0, ha0, hb0⟩ := hex
        have huniq : ∀ i : V, (a ∈ D.out i ∧ b ∈ D.out i) ↔ i = i0 := fun i =>
          ⟨fun ⟨ha, hbm⟩ => hdisj a b hb i i0 ha hbm ha0 hb0, fun h => h ▸ ⟨ha0, hb0⟩⟩
        simp_rw [huniq]; rw [Finset.sum_ite_eq']; simp
      · push Not at hex
        have hzero : ∑ i : V, (if a ∈ D.out i ∧ b ∈ D.out i then x a * x b else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [ite_eq_right]; rintro ⟨ha, hbm⟩; exact hex i ha hbm
        rw [hzero]; exact mul_nonneg (hx a) (hx b)
    dsimp only [OrientedDigraph.Tset, T, OrientedDigraph.Tform]
    rw [← Finset.sum_div]; linarith
  -- Bound `1 - ‖u‖² ≥ B_x + 16 K / 9`
  have h1mu : Bx + (16 / 9) * K ≤ 1 - ∑ j : V, (u j) ^ 2 := by
    have hu_sq : ∑ j : V, (u j) ^ 2 = ∑ i : V, ∑ k : V, x i * x k * ∑ j : V, M i j * M k j := by
      dsimp only [u]
      calc ∑ j : V, (∑ i : V, x i * M i j) ^ 2
          = ∑ j : V, ∑ i : V, ∑ k : V, x i * M i j * (x k * M k j) :=
            Finset.sum_congr rfl fun j _ => by
              rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i : V, ∑ k : V, ∑ j : V, x i * x k * (M i j * M k j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
            (Finset.mul_sum _ _ _).symm
    have hdiag : ∀ i : V, ∑ j : V, M i j * M i j = rowN i := fun i => by
      calc ∑ j : V, M i j * M i j = ∑ j ∈ D.out i, M i j * M i j := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
              rw [hM_zero i j hj, zero_mul]
        _ = rowN i := by
            rw [hcyc_out i, Finset.sum_image (fun a _ b _ h => hcyc_inj i h)]
            exact Finset.sum_congr rfl fun k _ => by rw [hM_apply, sq]
    have hcross : ∀ i k : V, i ≠ k → ∑ j : V, M i j * M k j ≤ 1 / 9 := fun i k hne => by
      calc ∑ j : V, M i j * M k j = ∑ j ∈ D.out i ∩ D.out k, M i j * M k j := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
              have : j ∉ D.out i ∨ j ∉ D.out k := by
                by_contra hc; push Not at hc; exact hj (Finset.mem_inter.mpr hc)
              rcases this with h1 | h2
              · rw [hM_zero i j h1, zero_mul]
              · rw [hM_zero k j h2, mul_zero]
        _ ≤ ∑ _j ∈ D.out i ∩ D.out k, (1 / 9 : ℝ) := Finset.sum_le_sum fun j _ => by
            nlinarith [hM_le3 i j, hM_le3 k j, hM_nn i j, hM_nn k j]
        _ = ((D.out i ∩ D.out k).card : ℝ) * (1 / 9) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 / 9 := by have : ((D.out i ∩ D.out k).card : ℝ) ≤ 1 := by exact_mod_cast hinter i k hne
                        linarith
    have htot : ∑ i : V, ∑ k : V, x i * x k = 1 := by
      rw [show (1 : ℝ) = (∑ i : V, x i) ^ 2 by rw [hx_sum]; norm_num, sq, Finset.sum_mul]
      exact (Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _).symm
    have hupper : ∑ j : V, (u j) ^ 2 ≤
        (∑ i : V, (x i) ^ 2 * rowN i) + (1 / 9) * (1 - ρ) := by
      rw [hu_sq]
      calc ∑ i : V, ∑ k : V, x i * x k * ∑ j : V, M i j * M k j
          ≤ ∑ i : V, ∑ k : V, (if i = k then (x i) ^ 2 * rowN i else (1 / 9) * (x i * x k)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
              split_ifs with heq
              · subst heq; rw [hdiag i]; ring_nf; exact le_rfl
              · nlinarith [hcross i k heq, mul_nonneg (hx i) (hx k)]
        _ = (∑ i : V, (x i) ^ 2 * rowN i) + (1 / 9) * (1 - ρ) := by
            have hd : ∑ i : V, (x i) ^ 2 = ∑ i : V, ∑ k : V, if i = k then x i * x k else 0 :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp [sq]
            have h1 : ∑ i : V, (x i) ^ 2 * rowN i =
                ∑ i : V, ∑ k : V, if i = k then (x i) ^ 2 * rowN i else 0 :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp
            rw [h1, show (1 : ℝ) - ρ = (∑ i : V, ∑ k : V, x i * x k) - ∑ i : V, ∑ k : V, if i = k then x i * x k else 0
              by rw [htot, ← hd], ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by
              by_cases hik : i = k <;> simp only [hik, ↓reduceIte] <;> ring
    have hBx_eq : Bx = ρ - ∑ i : V, (x i) ^ 2 * rowN i := by
      dsimp only [Bx, ρ]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    dsimp only [K]; linarith
  -- Bound shipment cost: `uᵀ (Ax) ≤ √(B_x T) / 2 + T`
  have hcost : ∑ j : V, u j * D.outSum x j ≤ Real.sqrt (Bx * T) / 2 + T := by
    have hrew : ∑ j : V, u j * D.outSum x j =
        ∑ i : V, x i * ∑ k : Fin 5, ui i k * D.outSum x (cyc i k) := by
      dsimp only [u]
      calc ∑ j : V, (∑ i : V, x i * M i j) * D.outSum x j
          = ∑ i : V, x i * ∑ j ∈ D.out i, M i j * D.outSum x j := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            calc ∑ j : V, x i * M i j * D.outSum x j
                = ∑ j ∈ D.out i, x i * M i j * D.outSum x j := by
                  symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
                    rw [hM_zero i j hj]; ring
              _ = x i * ∑ j ∈ D.out i, M i j * D.outSum x j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := Finset.sum_congr rfl fun i _ => by
            congr 1; rw [hcyc_out i, Finset.sum_image (fun a _ b _ h => hcyc_inj i h)]
            exact Finset.sum_congr rfl fun k _ => by rw [hM_apply]
    have hext_le : ∑ i : V, x i * ∑ k : Fin 5, ui i k * ∑ u ∈ D.out (cyc i k) \ D.out i, x u ≤ T := by
      -- Each unordered gap `{i, k}` is hit at most once across both directions (`QFree 4 D`)!
      let twoStep (i w : V) : Prop := w ∈ D.gapSet i ∧ ∃ j ∈ D.out i, D.adj j w
      let : DecidableRel twoStep := fun i w => inferInstanceAs (Decidable (_ ∧ _))
      have hno_opp : ∀ i w : V, twoStep i w → ¬ twoStep w i := fun i w ⟨_, j1, hj1, h1⟩ ⟨_, j2, hj2, h2⟩ =>
        qfree_no_four_cycle hQF (by omega) (OrientedDigraph.mem_out_mp hj1) h1
          (OrientedDigraph.mem_out_mp hj2) h2
      have hrow : ∀ i : V, ∑ k : Fin 5, ui i k * ∑ w ∈ D.out (cyc i k) \ D.out i, x w ≤
          ∑ w ∈ D.gapSet i, if twoStep i w then x w else 0 := fun i => by
        calc ∑ k : Fin 5, ui i k * ∑ w ∈ D.out (cyc i k) \ D.out i, x w
            ≤ ∑ k : Fin 5, ui i k * ∑ w ∈ D.gapSet i, if twoStep i w then x w else 0 :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                (by
                  rw [← Finset.sum_filter]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (fun w hw =>
                    Finset.mem_filter.mpr
                      ⟨qfree_exit_in_gapSet hQF (by omega)
                        (by rw [← OrientedDigraph.mem_out, hcyc_out i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k))
                        (OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hw).1)
                        (fun h => (Finset.mem_sdiff.mp hw).2 (OrientedDigraph.mem_out_mpr h)),
                       qfree_exit_in_gapSet hQF (by omega)
                        (by rw [← OrientedDigraph.mem_out, hcyc_out i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k))
                        (OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hw).1)
                        (fun h => (Finset.mem_sdiff.mp hw).2 (OrientedDigraph.mem_out_mpr h)),
                       cyc i k,
                       by rw [hcyc_out i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k),
                       OrientedDigraph.mem_out_mp (Finset.mem_sdiff.mp hw).1⟩)
                    fun w _ _ => hx w)
                (hui0 i k)
          _ = ∑ w ∈ D.gapSet i, if twoStep i w then x w else 0 := by
              rw [← Finset.sum_mul, huis i, one_mul]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hrow i) (hx i)
      have h2 : 2 * ∑ i : V, x i * ∑ w ∈ D.gapSet i, (if twoStep i w then x w else 0) ≤
          ∑ i : V, x i * D.gapSum x i := by
        have hrew2 : ∑ i : V, x i * ∑ w ∈ D.gapSet i, (if twoStep i w then x w else 0) =
            ∑ i : V, ∑ w : V, if twoStep i w then x i * x w else 0 :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]
            calc ∑ w ∈ D.gapSet i, x i * (if twoStep i w then x w else 0)
                = ∑ w : V, if w ∈ D.gapSet i then x i * (if twoStep i w then x w else 0) else 0 := by
                  rw [Finset.sum_ite_mem, Finset.univ_inter]
              _ = ∑ w : V, if twoStep i w then x i * x w else 0 :=
                  Finset.sum_congr rfl fun w _ => by
                    by_cases ht : twoStep i w
                    · simp only [ht, ht.1, ↓reduceIte]
                    · by_cases hg : w ∈ D.gapSet i <;> simp only [ht, hg, ↓reduceIte, mul_zero]
        have hsym : ∑ i : V, ∑ w : V, (if twoStep i w then x i * x w else 0) =
            ∑ i : V, ∑ w : V, if twoStep w i then x i * x w else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
        rw [hrew2, show 2 * ∑ i : V, ∑ w : V, (if twoStep i w then x i * x w else 0) =
            (∑ i : V, ∑ w : V, if twoStep i w then x i * x w else 0) +
              ∑ i : V, ∑ w : V, if twoStep w i then x i * x w else 0 by linarith,
            ← Finset.sum_add_distrib]
        calc _ ≤ ∑ i : V, ∑ w : V, if w ∈ D.gapSet i then x i * x w else 0 :=
              Finset.sum_le_sum fun i _ => by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun w _ => ?_
                by_cases h1 : twoStep i w
                · simp [h1, hno_opp i w h1, h1.1]
                · by_cases h2' : twoStep w i
                  · simp [h1, h2', D.gapSet_symm.mp h2'.1]
                  · simp only [h1, h2', ↓reduceIte, add_zero]
                    split_ifs <;> [exact mul_nonneg (hx i) (hx w); exact le_rfl]
          _ = ∑ i : V, x i * D.gapSum x i := Finset.sum_congr rfl fun i _ => by
              rw [OrientedDigraph.gapSum, Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      dsimp only [T, OrientedDigraph.Tform]; linarith
    have hint_le : ∑ i : V, x i * ∑ k : Fin 5, ui i k * x (cyc i (k + 1)) ≤ Real.sqrt (Bx * T) / 2 := by
      have h1 : ∀ i : V, x i * ∑ k : Fin 5, ui i k * x (cyc i (k + 1)) ≤
          (x i * Real.sqrt (1 - rowN i)) * Real.sqrt (D.Tset (D.out i) x) / 2 := fun i => by
        have hl := hlocal i
        have hln : 0 ≤ x i * ∑ k : Fin 5, ui i k * x (cyc i (k + 1)) :=
          mul_nonneg (hx i) (Finset.sum_nonneg fun k _ => mul_nonneg (hui0 i k) (hx _))
        have hrn : 0 ≤ (x i * Real.sqrt (1 - rowN i)) * Real.sqrt (D.Tset (D.out i) x) / 2 :=
          div_nonneg (mul_nonneg (mul_nonneg (hx i) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by norm_num)
        have hsq : (x i * ∑ k : Fin 5, ui i k * x (cyc i (k + 1))) ^ 2 ≤
            ((x i * Real.sqrt (1 - rowN i)) * Real.sqrt (D.Tset (D.out i) x) / 2) ^ 2 := by
          have hT_i : 0 ≤ D.Tset (D.out i) x := D.Tset_nonneg (D.out i) fun _ _ => hx _
          have hr_i : 0 ≤ 1 - rowN i := by linarith [hrowN_le i]
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr_i, Real.sq_sqrt hT_i]
          nlinarith [sq_nonneg (x i)]
        nlinarith
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      rw [← Finset.sum_div] at hs
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => x i * Real.sqrt (1 - rowN i)) (fun i => Real.sqrt (D.Tset (D.out i) x))
      have ha : ∑ i : V, (x i * Real.sqrt (1 - rowN i)) ^ 2 = Bx :=
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (by linarith [hrowN_le i])]
      have hb : ∑ i : V, (Real.sqrt (D.Tset (D.out i) x)) ^ 2 = ∑ i : V, D.Tset (D.out i) x :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (D.Tset_nonneg (D.out i) fun _ _ => hx _)
      rw [ha, hb] at hcs
      have hrt : ∑ i : V, (x i * Real.sqrt (1 - rowN i)) * Real.sqrt (D.Tset (D.out i) x) ≤
          Real.sqrt (Bx * T) :=
        Real.le_sqrt_of_sq_le (le_trans hcs (mul_le_mul_of_nonneg_left hsum_Ti hBx_nn))
      linarith
    have hsp_rhs : ∑ i : V, x i * ∑ k : Fin 5, ui i k * D.outSum x (cyc i k) =
        (∑ i : V, x i * ∑ k : Fin 5, ui i k * x (cyc i (k + 1))) +
        ∑ i : V, x i * ∑ k : Fin 5, ui i k * ∑ u ∈ D.out (cyc i k) \ D.out i, x u := by
      calc _ = ∑ i : V, x i * ((∑ k : Fin 5, ui i k * x (cyc i (k + 1))) +
                ∑ k : Fin 5, ui i k * ∑ u ∈ D.out (cyc i k) \ D.out i, x u) :=
              Finset.sum_congr rfl fun i _ => by
                congr 1; rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by rw [hout_split i k, mul_add]
        _ = _ := by
            simp_rw [mul_add]; exact Finset.sum_add_distrib
    rw [hrew, hsp_rhs]; exact add_le_add hint_le hext_le
  -- Final step: `√(B_x T) / 2 + T ≤ √(T (B_x + 16 K / 9)) / 2`!
  have hfinal : Real.sqrt (Bx * T) / 2 + T ≤ Real.sqrt (T * (Bx + (16 / 9) * K)) / 2 := by
    have hsum_le : Real.sqrt (Bx + (16 / 9) * K) + Real.sqrt Bx ≤
        (4 / 9) * (Real.sqrt 5 + Real.sqrt (5 - 8 * K)) := by
      have hBx_K : Bx ≤ (4 / 5) * (1 - 2 * K) := by
        dsimp only [K] at *; linarith [hBx_le]
      have h1 : Real.sqrt (Bx + (16 / 9) * K) ≤ (4 / 9) * Real.sqrt 5 := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith [hK_nn, hBx_K]
      have h2 : Real.sqrt Bx ≤ (4 / 9) * Real.sqrt (5 - 8 * K) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt h58_pos.le]; linarith [hK_nn, hBx_K]
      linarith
    have hrat : (Real.sqrt (Bx + (16 / 9) * K) - Real.sqrt Bx) *
        (Real.sqrt (Bx + (16 / 9) * K) + Real.sqrt Bx) = (16 / 9) * K := by
      have hs1 : Real.sqrt (Bx + (16 / 9) * K) ^ 2 = Bx + (16 / 9) * K := Real.sq_sqrt (by linarith)
      have hs2 : Real.sqrt Bx ^ 2 = Bx := Real.sq_sqrt hBx_nn
      calc _ = Real.sqrt (Bx + (16 / 9) * K) ^ 2 - Real.sqrt Bx ^ 2 := by ring
        _ = (16 / 9) * K := by rw [hs1, hs2]; ring
    have hdiff_ge : 4 * K / (Real.sqrt 5 + Real.sqrt (5 - 8 * K)) ≤
        Real.sqrt (Bx + (16 / 9) * K) - Real.sqrt Bx := by
      have hden_pos : 0 < Real.sqrt 5 + Real.sqrt (5 - 8 * K) := by positivity
      have hdiff_nn : 0 ≤ Real.sqrt (Bx + (16 / 9) * K) - Real.sqrt Bx :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      rw [div_le_iff₀ hden_pos]
      have hmul : (Real.sqrt (Bx + (16 / 9) * K) - Real.sqrt Bx) *
          (Real.sqrt (Bx + (16 / 9) * K) + Real.sqrt Bx) ≤
          (Real.sqrt (Bx + (16 / 9) * K) - Real.sqrt Bx) *
          ((4 / 9) * (Real.sqrt 5 + Real.sqrt (5 - 8 * K))) :=
        mul_le_mul_of_nonneg_left hsum_le hdiff_nn
      rw [hrat] at hmul
      linarith [hmul]
    have h2τ : 2 * τ ≤ Real.sqrt (Bx + (16 / 9) * K) - Real.sqrt Bx := by
      have hτ2 : 2 * τ ≤ 4 * K / (Real.sqrt 5 + Real.sqrt (5 - 8 * K)) := by
        have := mul_le_mul_of_nonneg_left hτ_lt.le (by norm_num : (0 : ℝ) ≤ 2)
        have heq : 2 * (2 * K / (Real.sqrt 5 + Real.sqrt (5 - 8 * K))) =
            4 * K / (Real.sqrt 5 + Real.sqrt (5 - 8 * K)) := by ring
        linarith
      exact le_trans hτ2 hdiff_ge
    have hmul := mul_le_mul_of_nonneg_left h2τ hτ_nn
    have hr1 : τ * Real.sqrt (Bx + (16 / 9) * K) = Real.sqrt (T * (Bx + (16 / 9) * K)) := by
      rw [Real.sqrt_mul hT_nn]
    have hr2 : τ * Real.sqrt Bx = Real.sqrt (Bx * T) := by
      rw [Real.sqrt_mul hBx_nn]; ring
    nlinarith [hτ_sq]
  rw [show (2 / (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 2))) = 1 / 4 by norm_num]
  have hAu_nn : 0 ≤ ∑ j : V, u j * D.outSum x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hM_nn i j))
      (Finset.sum_nonneg fun _ _ => hx _)
  have hcomb : ∑ j : V, u j * D.outSum x j ≤ Real.sqrt ((1 / 4) * T * (1 - ∑ j : V, (u j) ^ 2)) := by
    have hr : Real.sqrt (T * (Bx + (16 / 9) * K)) / 2 = Real.sqrt ((1 / 4) * T * (Bx + (16 / 9) * K)) := by
      have : Real.sqrt ((1 / 4) * T * (Bx + (16 / 9) * K)) =
          Real.sqrt (1 / 4) * Real.sqrt (T * (Bx + (16 / 9) * K)) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      rw [this, show Real.sqrt (1 / 4) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
    exact le_trans hcost (le_trans hfinal (by
      rw [hr]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1mu (by positivity))))
  have hsq := pow_le_pow_left₀ hAu_nn hcomb 2
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))] at hsq
  exact hsq

/-! ## Section 3: Walk & Parallel Two-Paths Theorems (Turn 27 Theorem 8) -/

/-- Helper: undirected triangle-free oriented Turán bound `A_z ≤ r_z^2 / 4`. -/
lemma triangle_free_edge_le_sq_div_four {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hloopless : ∀ u, ¬ adj u u)
    (hor : ∀ u v, adj u v → ¬ adj v u)
    (C : Finset V)
    (hutri : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, adj a b → adj b c → ¬ (adj a c ∨ adj c a))
    (x : V → ℝ) (hx : ∀ u ∈ C, 0 ≤ x u) :
    (∑ a ∈ C, ∑ b ∈ C, if adj a b then x a * x b else 0) ≤ (∑ u ∈ C, x u) ^ 2 / 4 := by
  let E (w : V → ℝ) : ℝ := ∑ a ∈ C, ∑ b ∈ C, if adj a b then w a * w b else 0
  have hmerge : ∀ n : ℕ, ∀ w : V → ℝ,
      (∀ u ∈ C, 0 ≤ w u) → (C.filter (fun u => 0 < w u)).card ≤ n →
      E w ≤ (∑ u ∈ C, w u) ^ 2 / 4 := by
    intro n
    induction n with
    | zero =>
      intro w hw hc
      have h0 : ∀ u ∈ C, w u = 0 := fun u hu => by
        by_contra hne
        have : u ∈ C.filter (fun u => 0 < w u) :=
          Finset.mem_filter.mpr ⟨hu, lt_of_le_of_ne (hw u hu) (Ne.symm hne)⟩
        have := Finset.card_pos.mpr ⟨u, this⟩; omega
      have hE0 : E w = 0 := Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by simp [h0 a ha]
      rw [hE0]; positivity
    | succ k ih =>
      intro w hw hc
      set S := C.filter (fun u => 0 < w u)
      by_cases hnonadj : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ adj u v ∧ ¬ adj v u
      · obtain ⟨u, huS, v, hvS, huv, hnuv, hnvu⟩ := hnonadj
        have huC : u ∈ C := (Finset.mem_filter.mp huS).1
        have hvC : v ∈ C := (Finset.mem_filter.mp hvS).1
        let nb (z : V) : ℝ := ∑ t ∈ C, if adj z t ∨ adj t z then w t else 0
        have hstep : ∀ (a b : V), a ∈ S → b ∈ S → a ≠ b → ¬ adj a b → ¬ adj b a →
            nb a ≤ nb b →
            let w' : V → ℝ := fun z => if z = a then 0 else if z = b then w a + w b else w z
            E w ≤ E w' ∧ (∑ z ∈ C, w' z = ∑ z ∈ C, w z) ∧
            (∀ z ∈ C, 0 ≤ w' z) ∧ (C.filter (fun z => 0 < w' z)).card ≤ k := by
          intro a b haS hbS hab hnab hnba hle w'
          have haC : a ∈ C := (Finset.mem_filter.mp haS).1
          have hbC : b ∈ C := (Finset.mem_filter.mp hbS).1
          have hsum_eq : ∑ z ∈ C, w' z = ∑ z ∈ C, w z := by
            have h1 : ∀ z : V, w' z = w z + (if z = b then w a else 0) - (if z = a then w a else 0) :=
              fun z => by
                dsimp only [w']; by_cases hza : z = a
                · subst hza; simp only [hab, ↓reduceIte]; ring
                · by_cases hzb : z = b
                  · subst hzb; simp only [hab.symm, ↓reduceIte]; ring
                  · simp only [hza, hzb, ↓reduceIte]; ring
            simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
              ite_eq_left haC, ite_eq_left hbC]; ring
          have hEw_diff : E w' - E w = w a * (nb b - nb a) := by
            dsimp only [E, nb]
            have hcalc : ∀ (p q : V),
                (if adj p q then w' p * w' q else 0) - (if adj p q then w p * w q else 0) =
                (if adj p q then
                  (if p = b then w a * w q else 0) + (if q = b then w p * w a else 0) -
                  (if p = a then w a * w q else 0) - (if q = a then w p * w a else 0) else 0) :=
              fun p q => by
                by_cases h : adj p q
                · simp only [h, ↓reduceIte, w']
                  have hpa_qb : ¬ (p = a ∧ q = b) := fun ⟨h1, h2⟩ => hnab (h1 ▸ h2 ▸ h)
                  have hpb_qa : ¬ (p = b ∧ q = a) := fun ⟨h1, h2⟩ => hnba (h1 ▸ h2 ▸ h)
                  have hne_pq : p ≠ q := fun heq => hloopless p (heq ▸ h)
                  by_cases hpa : p = a
                  · have hqb : q ≠ b := fun hqb => hpa_qb ⟨hpa, hqb⟩
                    have hqa : q ≠ a := fun hqa => hne_pq (hpa.trans hqa.symm)
                    have hpb : p ≠ b := fun hpb => hab (hpa.symm.trans hpb)
                    simp only [hpa, hqa, hqb, hab, ↓reduceIte]; ring
                  · by_cases hpb : p = b
                    · have hqa : q ≠ a := fun hqa => hpb_qa ⟨hpb, hqa⟩
                      have hqb : q ≠ b := fun hqb => hne_pq (hpb.trans hqb.symm)
                      simp only [hpb, hqa, hqb, hab.symm, ↓reduceIte]; ring
                    · by_cases hqa : q = a
                      · have hqb : q ≠ b := fun hqb => hab (hqa.symm.trans hqb)
                        simp only [hpa, hpb, hqa, hab, ↓reduceIte]; ring
                      · by_cases hqb : q = b
                        · simp only [hpa, hpb, hqb, hab.symm, ↓reduceIte]; ring
                        · simp only [hpa, hpb, hqa, hqb, ↓reduceIte]; ring
                · simp [h]
            have hrow_ite : ∀ (r : V) (f : V → ℝ), r ∈ C →
                (∑ p ∈ C, ∑ q ∈ C, if adj p q then if p = r then f q else 0 else 0) =
                ∑ q ∈ C, if adj r q then f q else 0 := fun r f hr => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
              have : ∀ p, (if adj p q then if p = r then f q else 0 else 0) =
                  if p = r then (if adj r q then f q else 0) else 0 := fun p => by
                by_cases hp : p = r <;> simp [hp]
              simp_rw [this]; rw [Finset.sum_ite_eq', ite_eq_left hr]
            have hcol_ite : ∀ (r : V) (f : V → ℝ), r ∈ C →
                (∑ p ∈ C, ∑ q ∈ C, if adj p q then if q = r then f p else 0 else 0) =
                ∑ p ∈ C, if adj p r then f p else 0 := fun r f hr =>
              Finset.sum_congr rfl fun p _ => by
                have : ∀ q, (if adj p q then if q = r then f p else 0 else 0) =
                    if q = r then (if adj p r then f p else 0) else 0 := fun q => by
                  by_cases hq : q = r <;> simp [hq]
                simp_rw [this]; rw [Finset.sum_ite_eq', ite_eq_left hr]
            have hpair_eq : ∀ (r : V),
                (∑ q ∈ C, if adj r q then w a * w q else 0) +
                (∑ p ∈ C, if adj p r then w p * w a else 0) =
                w a * ∑ t ∈ C, if adj r t ∨ adj t r then w t else 0 := fun r => by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases h1 : adj r t
              · simp [h1, hor r t h1]
              · by_cases h2 : adj t r <;> simp [h1, h2]; ring
            calc E w' - E w
                = ∑ p ∈ C, ∑ q ∈ C, ((if adj p q then w' p * w' q else 0) -
                    (if adj p q then w p * w q else 0)) := by
                  dsimp only [E]; rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun p _ => (Finset.sum_sub_distrib _ _).symm
              _ = ∑ p ∈ C, ∑ q ∈ C, (if adj p q then
                    (if p = b then w a * w q else 0) + (if q = b then w p * w a else 0) -
                    (if p = a then w a * w q else 0) - (if q = a then w p * w a else 0) else 0) :=
                  Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hcalc p q
              _ = ((∑ p ∈ C, ∑ q ∈ C, if adj p q then if p = b then w a * w q else 0 else 0) +
                   (∑ p ∈ C, ∑ q ∈ C, if adj p q then if q = b then w p * w a else 0 else 0)) -
                  ((∑ p ∈ C, ∑ q ∈ C, if adj p q then if p = a then w a * w q else 0 else 0) +
                   (∑ p ∈ C, ∑ q ∈ C, if adj p q then if q = a then w p * w a else 0 else 0)) := by
                  simp_rw [show ∀ (P : Prop) [Decidable P] (t1 t2 t3 t4 : ℝ),
                    (if P then t1 + t2 - t3 - t4 else 0) =
                    ((if P then t1 else 0) + (if P then t2 else 0)) -
                    ((if P then t3 else 0) + (if P then t4 else 0)) by
                    intro P _ t1 t2 t3 t4; by_cases h : P <;> simp [h]; ring,
                    Finset.sum_sub_distrib, Finset.sum_add_distrib]
              _ = _ := by
                  rw [hrow_ite b _ hbC, hcol_ite b _ hbC, hrow_ite a _ haC, hcol_ite a _ haC,
                      hpair_eq b, hpair_eq a]; ring
          have hw'_nn : ∀ z ∈ C, 0 ≤ w' z := fun z hz => by
            dsimp only [w']; split_ifs <;> linarith [hw a haC, hw b hbC, hw z hz]
          have hsub : C.filter (fun z => 0 < w' z) ⊆ S.erase a := fun z hz => by
            have ⟨hzC, hpos⟩ := Finset.mem_filter.mp hz
            refine Finset.mem_erase.mpr ⟨fun hza => ?_, Finset.mem_filter.mpr ⟨hzC, ?_⟩⟩
            · subst hza; simp [w'] at hpos
            · dsimp only [w'] at hpos; split_ifs at hpos with h1 h2
              · linarith
              · subst h2; exact (Finset.mem_filter.mp hbS).2
              · exact hpos
          refine ⟨by nlinarith [hw a haC], hsum_eq, hw'_nn, ?_⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem haS] at hcard; omega
        rcases le_total (nb u) (nb v) with hle | hle
        · have ⟨hE, hs, hn, hcd⟩ := hstep u v huS hvS huv hnuv hnvu hle
          rw [← hs]; exact le_trans hE (ih _ hn hcd)
        · have ⟨hE, hs, hn, hcd⟩ := hstep v u hvS huS huv.symm hnvu hnuv hle
          rw [← hs]; exact le_trans hE (ih _ hn hcd)
      · -- `S` is an undirected clique; by `hutri`, `|S| ≤ 2`!
        push Not at hnonadj
        have hE_eq : E w = ∑ a ∈ S, ∑ b ∈ S, if adj a b then w a * w b else 0 := by
          dsimp only [E]
          have hrow : ∀ a ∈ C, (∑ b ∈ C, if adj a b then w a * w b else 0) =
              ∑ b ∈ S, if adj a b then w a * w b else 0 := fun a ha => by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnb => ?_
            have hb0 : w b = 0 := le_antisymm (by
              by_contra hlt; push Not at hlt; exact hnb (Finset.mem_filter.mpr ⟨hb, hlt⟩)) (hw b hb)
            simp [hb0]
          rw [Finset.sum_congr rfl hrow]
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => ?_
          have ha0 : w a = 0 := le_antisymm (by
            by_contra hlt; push Not at hlt; exact hna (Finset.mem_filter.mpr ⟨ha, hlt⟩)) (hw a ha)
          simp [ha0]
        have hsum_eq : ∑ u ∈ C, w u = ∑ u ∈ S, w u := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu =>
            le_antisymm (by by_contra hlt; push Not at hlt; exact hnu (Finset.mem_filter.mpr ⟨hu, hlt⟩)) (hw u hu)
        have hcard_le2 : S.card ≤ 2 := by
          by_contra hgt; push Not at hgt
          obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
          have h1 := hnonadj a ha b hb hab
          have h2 := hnonadj b hb c hc hbc
          have h3 := hnonadj a ha c hc hac
          have haC : a ∈ C := (Finset.mem_filter.mp ha).1
          have hbC : b ∈ C := (Finset.mem_filter.mp hb).1
          have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
          by_cases hab' : adj a b
          · by_cases hbc' : adj b c
            · exact hutri a haC b hbC c hcC hab' hbc' (by tauto)
            · have hcb' : adj c b := h2 hbc'
              by_cases hac' : adj a c
              · exact hutri a haC c hcC b hbC hac' hcb' (Or.inl hab')
              · exact hutri c hcC a haC b hbC (h3 hac') hab' (Or.inl hcb')
          · have hba' : adj b a := h1 hab'
            by_cases hbc' : adj b c
            · by_cases hac' : adj a c
              · exact hutri b hbC a haC c hcC hba' hac' (Or.inl hbc')
              · exact hutri b hbC c hcC a haC hbc' (h3 hac') (Or.inl hba')
            · exact hutri c hcC b hbC a haC (h2 hbc') hba' (by tauto)
        rw [hE_eq, hsum_eq]
        rcases Nat.le_succ_iff.mp (by omega : S.card ≤ 1 + 1) with hc1 | hc2
        · rcases Nat.le_succ_iff.mp (by omega : S.card ≤ 0 + 1) with hc0 | hc1'
          · rw [Finset.card_eq_zero.mp (by omega : S.card = 0)]; simp
          · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
            rw [ha_eq]; simp [hloopless a]; positivity
        · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hc2
          rw [hab_eq]
          rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
          by_cases h : adj a b
          · simp [h, hor a b h, hloopless a, hloopless b]
            nlinarith [sq_nonneg (w a - w b)]
          · by_cases h' : adj b a
            · simp [h, h', hloopless a, hloopless b]
              nlinarith [sq_nonneg (w a - w b)]
            · simp [h, h', hloopless a, hloopless b]; positivity
  exact hmerge (C.filter (fun u => 0 < x u)).card x hx le_rfl

/-- **Turn 27 Theorem 8 (All-`q` Equal-Length Walks):**
For any `q ≥ 3` (`h = q - 2`) on a sinkless `q`-free oriented digraph, if any two walks of
lengths in `{1, …, q - 1}` sharing both endpoints have the same length, then `D_{q, h} ≥ 0`
holds for ALL weights and prices (and hence `V_D ≥ b^2`, `Q_D ≥ 1`, and `CH(q)`!). -/
theorem equal_length_walks_radius_h
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (hQF : QFree q D)
    (hsinkless : ∀ i : V, (D.out i).Nonempty)
    (heq_len : ∀ a b : ℕ, 1 ≤ a → a ≤ q - 1 → 1 ≤ b → b ≤ q - 1 →
      ∀ u v : V, D.WalkLen a u v → D.WalkLen b u v → a = b) :
    RadiusHolds q D (q - 2) := by
  set h : ℕ := q - 2
  have hh_pos : 0 < h := by omega
  have hh_rpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh_eq : (h : ℝ) = (q : ℝ) - 2 := by
    have : (q : ℝ) = ((q - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : q = q - 2 + 2)
    linarith
  choose σ hσ using fun i : V => hsinkless i
  have hσ_adj : ∀ i : V, D.adj i (σ i) := fun i => OrientedDigraph.mem_out_mp (hσ i)
  refine radiusHolds_of_unit hq fun x v hx hx_sum hv => ?_
  set ρ : ℝ := ∑ i : V, (x i) ^ 2
  set K : ℝ := (1 - ρ) / 2
  set T : ℝ := D.Tform x
  set G : ℝ := 2 * T
  have hT_nn : 0 ≤ T := D.Tform_nonneg hx
  have hG_eq : G = ∑ i : V, x i * D.gapSum x i := by dsimp only [G, T, OrientedDigraph.Tform]; ring
  -- Holding works when `q * G ≥ h * (1 - ρ)` (i.e. `T ≥ h * K / q`)
  by_cases hhold : (h : ℝ) * (1 - ρ) ≤ (q : ℝ) * G
  · exact holding_shipment_sufficient hq D h hx hx_sum
      (by rw [← hh_eq]; dsimp only [G] at hhold; rw [div_le_iff₀ hq_rpos]; linarith) hv
  push Not at hhold
  -- Outgoing sets `O_{σ^s i}` (`s = 1..h`) are disjoint subsets of `F_i`!
  have hO_sub_F : ∀ i : V, ∀ s : ℕ, 1 ≤ s → s ≤ h → D.out (σ^[s] i) ⊆ D.gapSet i := fun i s hs1 hsh k hk => by
    have hwk : D.WalkLen (s + 1) i k :=
      D.walkLen_step_right (D.walkLen_of_iter hσ_adj s i) (OrientedDigraph.mem_out_mp hk)
    rw [OrientedDigraph.mem_gapSet]
    refine ⟨?_, ?_, ?_⟩
    · intro heq; subst heq; exact hQF (s + 1) (by omega) (by omega) k hwk
    · intro hik
      have := heq_len 1 (s + 1) (by omega) (by omega) (by omega) (by omega) i k
        (D.walkLen_step_right (OrientedDigraph.WalkLen.zero i) hik) hwk
      omega
    · intro hki
      exact hQF (s + 2) (by omega) (by omega) i (D.walkLen_step_right hwk hki)
  have hO_disj : ∀ i : V, ∀ s1 s2 : ℕ, 1 ≤ s1 → s1 < s2 → s2 ≤ h →
      Disjoint (D.out (σ^[s1] i)) (D.out (σ^[s2] i)) := fun i s1 s2 h1 h12 h2 =>
    Finset.disjoint_left.mpr fun k hk1 hk2 => by
      have hw1 : D.WalkLen (s1 + 1) i k :=
        D.walkLen_step_right (D.walkLen_of_iter hσ_adj s1 i) (OrientedDigraph.mem_out_mp hk1)
      have hw2 : D.WalkLen (s2 + 1) i k :=
        D.walkLen_step_right (D.walkLen_of_iter hσ_adj s2 i) (OrientedDigraph.mem_out_mp hk2)
      have := heq_len (s1 + 1) (s2 + 1) (by omega) (by omega) (by omega) (by omega) i k hw1 hw2
      omega
  -- Define uniform shipment `M i j = (1 / h) * |{s ∈ 1..h | σ^s i = j}|`
  have hiter_inj : ∀ i : V, Set.InjOn (fun s => σ^[s] i) (Finset.Icc 1 h) := fun i s1 hs1 s2 hs2 heq => by
    have ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hs1
    have ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hs2
    exact heq_len s1 s2 h1a (by omega) h2a (by omega) i (σ^[s1] i)
      (D.walkLen_of_iter hσ_adj s1 i) (by rw [show σ^[s1] i = σ^[s2] i from heq]; exact D.walkLen_of_iter hσ_adj s2 i)
  let M : V → V → ℝ := fun i j =>
    ((Finset.Icc 1 h).filter (fun s => σ^[s] i = j)).card / (h : ℝ)
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => div_nonneg (Nat.cast_nonneg _) hh_rpos.le
  have hM_row : ∀ i : V, ∑ j : V, M i j = 1 := fun i => by
    dsimp only [M]; rw [← Finset.sum_div]
    have hsum : ∑ j : V, ((Finset.Icc 1 h).filter (fun s => σ^[s] i = j)).card = h := by
      have := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.Icc 1 h) (t := Finset.univ)
        (g := fun s => σ^[s] i)
      simpa [Nat.card_Icc, show h + 1 - 1 = h by omega] using this
    rw [show ∑ j : V, (((Finset.Icc 1 h).filter (fun s => σ^[s] i = j)).card : ℝ) = (h : ℝ)
      by exact_mod_cast hsum, div_self hh_rpos.ne']
  have hM_supp : ∀ i j, 0 < M i j → D.ReachWithin h i j := fun i j hp => by
    dsimp only [M] at hp
    have hc : 0 < ((Finset.Icc 1 h).filter (fun s => σ^[s] i = j)).card := by
      by_contra h0; push Not at h0
      have : ((Finset.Icc 1 h).filter (fun s => σ^[s] i = j)).card = 0 := by omega
      simp [this] at hp
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hc
    have ⟨hsI, hseq⟩ := Finset.mem_filter.mp hs
    exact ⟨s, (Finset.mem_Icc.mp hsI).2, hseq ▸ D.walkLen_of_iter hσ_adj s i⟩
  refine stochastic_shipment_implies_radius_r hq D h hx hx_sum M hM_nn hM_row hM_supp ?_ hv
  set w : V → ℝ := fun j => ∑ i : V, x i * M i j
  let w_s (s : ℕ) (j : V) : ℝ := ∑ i ∈ Finset.univ.filter (fun i => σ^[s] i = j), x i
  have hw_avg : ∀ j : V, w j = (∑ s ∈ Finset.Icc 1 h, w_s s j) / (h : ℝ) := fun j => by
    dsimp only [w, M, w_s]
    calc ∑ i : V, x i * ((((Finset.Icc 1 h).filter (fun s => σ^[s] i = j)).card : ℝ) / (h : ℝ))
        = (∑ i : V, ∑ s ∈ Finset.Icc 1 h, if σ^[s] i = j then x i else 0) / (h : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      _ = _ := by
          congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => (Finset.sum_filter _ _).symm
  -- Unused set `U_i = F_i \ ⋃_{s=1..h} O_{σ^s i}` and `E_* = ∑_i x_i x(U_i)`
  let U (i : V) : Finset V := D.gapSet i \ (Finset.Icc 1 h).biUnion (fun s => D.out (σ^[s] i))
  set Estar : ℝ := ∑ i : V, x i * ∑ k ∈ U i, x k
  have hG_split : (h : ℝ) * ∑ j : V, w j * D.outSum x j = G - Estar := by
    have hrow : ∀ i : V, ∑ s ∈ Finset.Icc 1 h, D.outSum x (σ^[s] i) =
        D.gapSum x i - ∑ k ∈ U i, x k := fun i => by
      have hpw : Set.PairwiseDisjoint (Finset.Icc 1 h : Set ℕ) (fun s => D.out (σ^[s] i)) := by
        intro s1 hs1 s2 hs2 hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hO_disj i s1 s2 (Finset.mem_Icc.mp hs1).1 hlt (Finset.mem_Icc.mp hs2).2
        · exact (hO_disj i s2 s1 (Finset.mem_Icc.mp hs2).1 hgt (Finset.mem_Icc.mp hs1).2).symm
      have hsub : (Finset.Icc 1 h).biUnion (fun s => D.out (σ^[s] i)) ⊆ D.gapSet i :=
        Finset.biUnion_subset.mpr fun s hs => hO_sub_F i s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
      have hsp := Finset.sum_sdiff hsub (f := x)
      rw [Finset.sum_biUnion hpw] at hsp
      dsimp only [OrientedDigraph.outSum, OrientedDigraph.gapSum, U]; linarith
    calc (h : ℝ) * ∑ j : V, w j * D.outSum x j
        = ∑ j : V, (∑ s ∈ Finset.Icc 1 h, w_s s j) * D.outSum x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [hw_avg j]; field_simp [hh_rpos.ne']
      _ = ∑ s ∈ Finset.Icc 1 h, ∑ i : V, x i * D.outSum x (σ^[s] i) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [w_s]
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun i => σ^[s] i) (f := fun i => x i * D.outSum x (σ^[s] i)) fun _ _ => Finset.mem_univ _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i : V, x i * ∑ s ∈ Finset.Icc 1 h, D.outSum x (σ^[s] i) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = G - Estar := by
          simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]; rw [hG_eq]
  -- Equal-length key lemma: distinct `i, k` with `σ^s i = σ^s k` satisfy `k ∈ U_i`!
  have hcol_in_U : ∀ s : ℕ, 1 ≤ s → s ≤ h → ∀ i k : V, i ≠ k → σ^[s] i = σ^[s] k → k ∈ U i :=
    fun s hs1 hsh i k hne heq => by
      have hw_i : D.WalkLen s i (σ^[s] i) := D.walkLen_of_iter hσ_adj s i
      have hw_k : D.WalkLen s k (σ^[s] i) := heq ▸ D.walkLen_of_iter hσ_adj s k
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [OrientedDigraph.mem_gapSet]; refine ⟨hne.symm, ?_, ?_⟩
        · intro hik
          have := heq_len s (s + 1) (by omega) (by omega) (by omega) (by omega) i (σ^[s] i) hw_i
            (OrientedDigraph.WalkLen.step hik hw_k)
          omega
        · intro hki
          have := heq_len s (s + 1) (by omega) (by omega) (by omega) (by omega) k (σ^[s] i) hw_k
            (OrientedDigraph.WalkLen.step hki hw_i)
          omega
      · intro hmem
        obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp hmem
        have ⟨ha1, hah⟩ := Finset.mem_Icc.mp ha
        have hwk' : D.WalkLen (a + 1) i k :=
          D.walkLen_step_right (D.walkLen_of_iter hσ_adj a i) (OrientedDigraph.mem_out_mp hka)
        by_cases hlt : a < s
        · have hw_a1 : D.WalkLen (s - a) (σ^[a] i) (σ^[s] i) := by
            have := D.walkLen_of_iter hσ_adj (s - a) (σ^[a] i)
            rwa [← Function.iterate_add_apply, show s - a + a = s by omega] at this
          have hw_a2 : D.WalkLen (s + 1) (σ^[a] i) (σ^[s] i) :=
            OrientedDigraph.WalkLen.step (OrientedDigraph.mem_out_mp hka) hw_k
          have := heq_len (s - a) (s + 1) (by omega) (by omega) (by omega) (by omega)
            (σ^[a] i) (σ^[s] i) hw_a1 hw_a2
          omega
        · have hge : s ≤ a := by omega
          have hw_a_k : D.WalkLen (a + 1) i k := hwk'
          -- Wait: `σ^a i → k` and `σ^s k = σ^s i`!
          -- Take the walk `σ^s i →^(a-s) σ^a i → k →^s σ^s k = σ^s i` of length `a + 1 ≤ q - 1`!
          have hw_mid : D.WalkLen (a - s) (σ^[s] i) (σ^[a] i) := by
            have := D.walkLen_of_iter hσ_adj (a - s) (σ^[s] i)
            rwa [← Function.iterate_add_apply, show a - s + s = a by omega] at this
          exact hQF (a + 1) (by omega) (by omega) (σ^[s] i)
            (by simpa [show (a - s) + 1 + s = a + 1 by omega] using
              D.walkLen_trans (D.walkLen_step_right hw_mid (OrientedDigraph.mem_out_mp hka)) hw_k)
  have hws_norm : ∀ s ∈ Finset.Icc 1 h, (∑ j : V, (w_s s j) ^ 2) - ρ ≤ Estar := fun s hs => by
    have ⟨hs1, hsh⟩ := Finset.mem_Icc.mp hs
    have hsq : ∑ j : V, (w_s s j) ^ 2 =
        ∑ i : V, ∑ k : V, if σ^[s] i = σ^[s] k then x i * x k else 0 := by
      dsimp only [w_s]
      calc ∑ j : V, (∑ i ∈ Finset.univ.filter (fun i => σ^[s] i = j), x i) ^ 2
          = ∑ j : V, ∑ i ∈ Finset.univ.filter (fun i => σ^[s] i = j),
              ∑ k : V, if σ^[s] i = σ^[s] k then x i * x k else 0 :=
            Finset.sum_congr rfl fun j _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mul_sum, show Finset.univ.filter (fun k => σ^[s] k = j) =
                Finset.univ.filter (fun k => σ^[s] i = σ^[s] k) by
                ext k; simp [(Finset.mem_filter.mp hi).2, eq_comm], Finset.sum_filter]
        _ = _ := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun i => σ^[s] i)
            (f := fun i => ∑ k : V, if σ^[s] i = σ^[s] k then x i * x k else 0)
            (fun _ _ => Finset.mem_univ _)
    have hd : ρ = ∑ i : V, ∑ k : V, if i = k then x i * x k else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp [sq]
    rw [hsq, hd, ← Finset.sum_sub_distrib]
    calc ∑ i : V, ((∑ k : V, if σ^[s] i = σ^[s] k then x i * x k else 0) -
            ∑ k : V, if i = k then x i * x k else 0)
        = ∑ i : V, ∑ k : V, if i ≠ k ∧ σ^[s] i = σ^[s] k then x i * x k else 0 :=
          Finset.sum_congr rfl fun i _ => by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases heq : i = k
            · subst heq; simp
            · by_cases hs' : σ^[s] i = σ^[s] k <;> simp [heq, hs']
      _ ≤ ∑ i : V, ∑ k : V, if k ∈ U i then x i * x k else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
            split_ifs with h1 h2
            · exact le_rfl
            · exact (h2 (hcol_in_U s hs1 hsh i k h1.1 h1.2)).elim
            · exact mul_nonneg (hx i) (hx k)
            · exact le_rfl
      _ = Estar := Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_filter, show Finset.univ.filter (fun k => k ∈ U i) = U i by ext k; simp,
              Finset.mul_sum]
  have hw_norm : (h : ℝ) * ((∑ j : V, (w j) ^ 2) - ρ) ≤ (q : ℝ) * Estar := by
    have hconv : ∑ j : V, (w j) ^ 2 ≤ (∑ s ∈ Finset.Icc 1 h, ∑ j : V, (w_s s j) ^ 2) / (h : ℝ) := by
      have h1 : ∀ j : V, (w j) ^ 2 ≤ (∑ s ∈ Finset.Icc 1 h, (w_s s j) ^ 2) / (h : ℝ) := fun j => by
        rw [hw_avg j, div_pow]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 h) (fun _ => (1 : ℝ)) (fun s => w_s s j)
        simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc,
          show h + 1 - 1 = h by omega, nsmul_eq_mul, mul_one] at hcs
        rw [div_le_div_iff₀ (by positivity) hh_rpos]; nlinarith
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
      rw [← Finset.sum_div, Finset.sum_comm] at hs; exact hs
    have hsum_le : ∑ s ∈ Finset.Icc 1 h, ((∑ j : V, (w_s s j) ^ 2) - ρ) ≤ (h : ℝ) * Estar := by
      calc _ ≤ ∑ _s ∈ Finset.Icc 1 h, Estar := Finset.sum_le_sum hws_norm
        _ = (h : ℝ) * Estar := by
            rw [Finset.sum_const, Nat.card_Icc, show h + 1 - 1 = h by omega, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show h + 1 - 1 = h by omega, nsmul_eq_mul] at hsum_le
    have hE_nn : 0 ≤ Estar := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)
    have hle1 : (∑ j : V, (w j) ^ 2) - ρ ≤ Estar := by
      rw [sub_le_iff_le_add]
      have := (div_le_iff₀ hh_rpos).mpr (by linarith : ∑ s ∈ Finset.Icc 1 h, ∑ j : V, (w_s s j) ^ 2 ≤ (Estar + ρ) * (h : ℝ))
      linarith
    have hhq : (h : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : h ≤ q)
    nlinarith
  -- Final closing inequality `(27)`: `q (G - E_*)^2 ≤ h G (1 - ‖w‖^2)`!
  have hE_nn : 0 ≤ Estar := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)
  have hGE_nn : 0 ≤ G - Estar := by
    rw [← hG_split]; exact mul_nonneg hh_rpos.le
      (Finset.sum_nonneg fun j _ => mul_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hM_nn i j))
        (Finset.sum_nonneg fun _ _ => hx _))
  have hGE_le : G - Estar ≤ G := by linarith
  have hG_nn : 0 ≤ G := by dsimp only [G]; linarith
  have hkey : (q : ℝ) * (G - Estar) ^ 2 ≤ (h : ℝ) * G * (1 - ∑ j : V, (w j) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hGE_le hGE_nn]
  have h_eq : 2 / ((q : ℝ) * ((q : ℝ) - 2)) * T = G / ((q : ℝ) * (h : ℝ)) := by
    rw [← hh_eq]; dsimp only [G]; field_simp [hq_rpos.ne', hh_rpos.ne']
  rw [h_eq]
  have hsq : (h : ℝ) ^ 2 * (∑ j : V, w j * D.outSum x j) ^ 2 = (G - Estar) ^ 2 := by
    rw [← mul_pow, hG_split]
  have hmul : (q : ℝ) * (h : ℝ) ^ 2 * (∑ j : V, w j * D.outSum x j) ^ 2 ≤
      (h : ℝ) * G * (1 - ∑ j : V, (w j) ^ 2) := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ (q : ℝ) * (h : ℝ) ^ 2 by positivity)
  have hl : (q : ℝ) * (h : ℝ) ^ 2 * (∑ j : V, w j * D.outSum x j) ^ 2 / ((q : ℝ) * (h : ℝ) ^ 2) =
      (∑ j : V, w j * D.outSum x j) ^ 2 := by field_simp [hq_rpos.ne', hh_rpos.ne']
  have hr : (h : ℝ) * G * (1 - ∑ j : V, (w j) ^ 2) / ((q : ℝ) * (h : ℝ) ^ 2) =
      G / ((q : ℝ) * (h : ℝ)) * (1 - ∑ j : V, (w j) ^ 2) := by field_simp [hq_rpos.ne', hh_rpos.ne']
  linarith

/-- **Turn 27 Theorem 8 (`q = 4`): No 2- or 3-Step Shortcut Over an Arc!**
At `q = 4` on a sinkless 4-free oriented digraph, if no arc `u → v` is parallel to a directed
path of length 2 or 3 (allowing arbitrarily many parallel 2-paths!), then `D_{4, 2} ≥ 0` holds
for ALL weights and prices (and hence `V_D ≥ b^2`, `Q_D ≥ 1`, and `CH(4)`!). -/
theorem no_two_three_shortcut_q4
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (hQF : QFree 4 D)
    (hsinkless : ∀ i : V, (D.out i).Nonempty)
    (hno2 : ∀ u v : V, D.adj u v → ¬ D.WalkLen 2 u v)
    (hno3 : ∀ u v : V, D.adj u v → ¬ D.WalkLen 3 u v) :
    RadiusHolds 4 D 2 := by
  choose σ hσ using fun i : V => hsinkless i
  have hσ_adj : ∀ i : V, D.adj i (σ i) := fun i => OrientedDigraph.mem_out_mp (hσ i)
  refine radiusHolds_of_unit (by omega) fun x v hx hx_sum hv => ?_
  set ρ : ℝ := ∑ i : V, (x i) ^ 2
  set T : ℝ := D.Tform x
  set G : ℝ := 2 * T
  have hT_nn : 0 ≤ T := D.Tform_nonneg hx
  have hG_eq : G = ∑ i : V, x i * D.gapSum x i := by dsimp only [G, T, OrientedDigraph.Tform]; ring
  by_cases hhold : 2 * (1 - ρ) ≤ 4 * G
  · exact holding_shipment_sufficient (by omega) D 2 hx hx_sum
      (by norm_num; dsimp only [G] at hhold; linarith) hv
  push Not at hhold
  -- `O_{σ i}, O_{σ^2 i}` are disjoint subsets of `F_i`!
  have hO1_sub : ∀ i : V, D.out (σ i) ⊆ D.gapSet i := fun i k hk => by
    have h2 : D.WalkLen 2 i k :=
      OrientedDigraph.WalkLen.step (hσ_adj i) (OrientedDigraph.WalkLen.step (OrientedDigraph.mem_out_mp hk) (OrientedDigraph.WalkLen.zero k))
    rw [OrientedDigraph.mem_gapSet]
    refine ⟨fun heq => ?_, fun h1 => hno2 i k h1 h2, fun hki => qfree_no_triangle hQF (by omega) (hσ_adj i) (OrientedDigraph.mem_out_mp hk) hki⟩
    subst heq; exact D.oriented k (σ k) (hσ_adj k) (OrientedDigraph.mem_out_mp hk)
  have hO2_sub : ∀ i : V, D.out (σ (σ i)) ⊆ D.gapSet i := fun i k hk => by
    have h3 : D.WalkLen 3 i k :=
      OrientedDigraph.WalkLen.step (hσ_adj i)
        (OrientedDigraph.WalkLen.step (hσ_adj (σ i))
          (OrientedDigraph.WalkLen.step (OrientedDigraph.mem_out_mp hk) (OrientedDigraph.WalkLen.zero k)))
    rw [OrientedDigraph.mem_gapSet]
    refine ⟨fun heq => ?_, fun h1 => hno3 i k h1 h3,
      fun hki => qfree_no_four_cycle hQF (by omega) (hσ_adj i) (hσ_adj (σ i)) (OrientedDigraph.mem_out_mp hk) hki⟩
    subst heq; exact qfree_no_triangle hQF (by omega) (hσ_adj k) (hσ_adj (σ k)) (OrientedDigraph.mem_out_mp hk)
  have hO_disj : ∀ i : V, Disjoint (D.out (σ i)) (D.out (σ (σ i))) := fun i =>
    Finset.disjoint_left.mpr fun k hk1 hk2 =>
      hno2 (σ i) k (OrientedDigraph.mem_out_mp hk1)
        (OrientedDigraph.WalkLen.step (hσ_adj (σ i))
          (OrientedDigraph.WalkLen.step (OrientedDigraph.mem_out_mp hk2) (OrientedDigraph.WalkLen.zero k)))
  let M : V → V → ℝ := fun i j =>
    (if j = σ i then (1 : ℝ) / 2 else 0) + (if j = σ (σ i) then (1 : ℝ) / 2 else 0)
  refine stochastic_shipment_implies_radius_r (by omega) D 2 hx hx_sum M
    (fun i j => by dsimp only [M]; split_ifs <;> norm_num)
    (fun i => by dsimp only [M]; rw [Finset.sum_add_distrib]; simp; norm_num)
    (fun i j h => by
      dsimp only [M] at h; by_cases h1 : j = σ i
      · exact h1 ▸ D.reachWithin_of_adj (by omega) (hσ_adj i)
      · by_cases h2 : j = σ (σ i)
        · exact h2 ▸ ⟨2, le_rfl, OrientedDigraph.WalkLen.step (hσ_adj i)
            (OrientedDigraph.WalkLen.step (hσ_adj (σ i)) (OrientedDigraph.WalkLen.zero _))⟩
        · simp [h1, h2] at h)
    ?_ hv
  let p : V → ℝ := fun z => ∑ i ∈ Finset.univ.filter (fun i => σ i = z), x i
  let r : V → ℝ := fun z => ∑ i ∈ Finset.univ.filter (fun i => σ (σ i) = z), x i
  let w : V → ℝ := fun j => ∑ i : V, x i * M i j
  have hw_eq : ∀ j : V, w j = (p j + r j) / 2 := fun j => by
    dsimp only [w, M, p, r]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_filter]
    have h1 : ∑ i : V, x i * (if j = σ i then (1 : ℝ) / 2 else 0) =
        (∑ i : V, if σ i = j then x i else 0) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by
        by_cases h : σ i = j
        · simp only [h, ↓reduceIte]; ring
        · simp only [h, Ne.symm h, ↓reduceIte]; ring
    have h2 : ∑ i : V, x i * (if j = σ (σ i) then (1 : ℝ) / 2 else 0) =
        (∑ i : V, if σ (σ i) = j then x i else 0) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by
        by_cases h : σ (σ i) = j
        · simp only [h, ↓reduceIte]; ring
        · simp only [h, Ne.symm h, ↓reduceIte]; ring
    linarith
  let U (i : V) : Finset V := D.gapSet i \ (D.out (σ i) ∪ D.out (σ (σ i)))
  set Estar : ℝ := ∑ i : V, x i * ∑ k ∈ U i, x k
  have hG_split : 2 * ∑ j : V, w j * D.outSum x j = G - Estar := by
    have hrow : ∀ i : V, D.outSum x (σ i) + D.outSum x (σ (σ i)) =
        D.gapSum x i - ∑ k ∈ U i, x k := fun i => by
      have hsub : D.out (σ i) ∪ D.out (σ (σ i)) ⊆ D.gapSet i :=
        Finset.union_subset (hO1_sub i) (hO2_sub i)
      have hsp := Finset.sum_sdiff hsub (f := x)
      rw [Finset.sum_union (hO_disj i)] at hsp
      dsimp only [OrientedDigraph.outSum, OrientedDigraph.gapSum, U]; linarith
    have h1 : 2 * ∑ j : V, w j * D.outSum x j =
        (∑ j : V, p j * D.outSum x j) + ∑ j : V, r j * D.outSum x j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hw_eq j]; ring
    have hp_eq : ∑ j : V, p j * D.outSum x j = ∑ i : V, x i * D.outSum x (σ i) := by
      dsimp only [p]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := σ) (f := fun i => x i * D.outSum x (σ i)) fun _ _ => Finset.mem_univ _]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    have hr_eq : ∑ j : V, r j * D.outSum x j = ∑ i : V, x i * D.outSum x (σ (σ i)) := by
      dsimp only [r]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun i => σ (σ i)) (f := fun i => x i * D.outSum x (σ (σ i))) fun _ _ => Finset.mem_univ _]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [h1, hp_eq, hr_eq, ← Finset.sum_add_distrib]
    have : ∑ i : V, (x i * D.outSum x (σ i) + x i * D.outSum x (σ (σ i))) =
        ∑ i : V, x i * (D.gapSum x i - ∑ k ∈ U i, x k) :=
      Finset.sum_congr rfl fun i _ => by rw [← mul_add, hrow i]
    rw [this]; simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hG_eq]
  -- Partition by `C_z = {i | σ^2 i = z}` and `P_z = {l | σ l = z}`!
  let Cz (z : V) : Finset V := Finset.univ.filter (fun i => σ (σ i) = z)
  let Pz (z : V) : Finset V := Finset.univ.filter (fun l => σ l = z)
  have hPz_disj_Cz : ∀ z : V, Disjoint (Pz z) (Cz z) := fun z =>
    Finset.disjoint_left.mpr fun u huP huC => by
      have h1 : σ u = z := (Finset.mem_filter.mp huP).2
      have h2 : σ (σ u) = z := (Finset.mem_filter.mp huC).2
      rw [h1] at h2; exact D.loopless z (by simpa [h2] using hσ_adj z)
  -- Helper: gap pairs in `C_z` are in each other's `U`!
  have hCz_gap_U : ∀ z : V, ∀ i ∈ Cz z, ∀ k ∈ Cz z, k ∈ D.gapSet i → k ∈ U i :=
    fun z i hi k hk hgap => by
      have hiz : σ (σ i) = z := (Finset.mem_filter.mp hi).2
      have hkz : σ (σ k) = z := (Finset.mem_filter.mp hk).2
      refine Finset.mem_sdiff.mpr ⟨hgap, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hno3 (σ i) z
          (hiz ▸ hσ_adj (σ i))
          (OrientedDigraph.WalkLen.step (OrientedDigraph.mem_out_mp h1)
            (OrientedDigraph.WalkLen.step (hσ_adj k)
              (OrientedDigraph.WalkLen.step (hkz ▸ hσ_adj (σ k)) (OrientedDigraph.WalkLen.zero z))))
      · rw [hiz] at h2
        exact qfree_no_triangle hQF (by omega) (OrientedDigraph.mem_out_mp h2)
          (hσ_adj k) (hkz ▸ hσ_adj (σ k))
  -- Helper: for `l ∈ P_z`, the non-senders `K_l = {i ∈ C_z | ¬ D.adj i l}` have `l ∈ U_i` and form a vertex cover of `C_z`!
  have hCz_non_U : ∀ z : V, ∀ l ∈ Pz z, ∀ i ∈ Cz z, ¬ D.adj i l → l ∈ U i :=
    fun z l hl i hi hnil => by
      have hlz : σ l = z := (Finset.mem_filter.mp hl).2
      have hiz : σ (σ i) = z := (Finset.mem_filter.mp hi).2
      have hne : l ≠ i := fun heq => Finset.disjoint_left.mp (hPz_disj_Cz z) hl (heq ▸ hi)
      have hnli : ¬ D.adj l i := fun hli =>
        hno3 l z (hlz ▸ hσ_adj l)
          (OrientedDigraph.WalkLen.step hli
            (OrientedDigraph.WalkLen.step (hσ_adj i)
              (OrientedDigraph.WalkLen.step (hiz ▸ hσ_adj (σ i)) (OrientedDigraph.WalkLen.zero z))))
      refine Finset.mem_sdiff.mpr ⟨OrientedDigraph.mem_gapSet_mpr ⟨hne, hnil, hnli⟩, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hno2 (σ i) z (hiz ▸ hσ_adj (σ i))
          (OrientedDigraph.WalkLen.step (OrientedDigraph.mem_out_mp h1)
            (OrientedDigraph.WalkLen.step (hlz ▸ hσ_adj l) (OrientedDigraph.WalkLen.zero z)))
      · rw [hiz] at h2
        exact D.oriented z l (OrientedDigraph.mem_out_mp h2) (hlz ▸ hσ_adj l)
  -- Vertex-cover weight `β_z` = minimum over all vertex covers of `C_z`!
  let isVC (z : V) (W : Finset V) : Prop :=
    W ⊆ Cz z ∧ ∀ a ∈ Cz z, ∀ b ∈ Cz z, D.adj a b → a ∈ W ∨ b ∈ W
  let : ∀ z : V, DecidablePred (isVC z) := fun z W => by
    dsimp only [isVC]; exact inferInstance
  have hvc_ne : ∀ z : V, (Finset.univ.filter (isVC z)).Nonempty := fun z =>
    ⟨Cz z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_rfl, fun _ ha _ _ _ => Or.inl ha⟩⟩
  let β (z : V) : ℝ :=
    ((Finset.univ.filter (isVC z)).image (fun W => ∑ u ∈ W, x u)).min'
      ((hvc_ne z).image _)
  have hβ_le : ∀ z : V, ∀ W : Finset V, isVC z W → β z ≤ ∑ u ∈ W, x u := fun z W hW =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩))
  have hβ_nn : ∀ z : V, 0 ≤ β z := fun z => by
    obtain ⟨W, _, hW⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((Finset.univ.filter (isVC z)).image (fun W => ∑ u ∈ W, x u))
        ((hvc_ne z).image _))
    dsimp only [β]; rw [← hW]; exact Finset.sum_nonneg fun _ _ => hx _
  -- `E_* ≥ 2 ∑ G_z + ∑ p_z β_z`!
  let Gz (z : V) : ℝ := (∑ i ∈ Cz z, ∑ k ∈ D.gapSet i ∩ Cz z, x i * x k) / 2
  let Az (z : V) : ℝ := (∑ i ∈ Cz z, ∑ k ∈ Cz z, if D.adj i k then x i * x k else 0)
  have hEstar_ge : 2 * (∑ z : V, Gz z) + ∑ z : V, p z * β z ≤ Estar := by
    have hrew : Estar = ∑ z : V, ∑ i ∈ Cz z, x i * ∑ k ∈ U i, x k := by
      dsimp only [Estar, Cz]
      exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun i => σ (σ i)) (f := fun i => x i * ∑ k ∈ U i, x k) fun _ _ => Finset.mem_univ _).symm
    have hrow : ∀ z : V, 2 * Gz z + p z * β z ≤ ∑ i ∈ Cz z, x i * ∑ k ∈ U i, x k := fun z => by
      have hsub1 : ∀ i ∈ Cz z, D.gapSet i ∩ Cz z ⊆ U i := fun i hi k hk =>
        hCz_gap_U z i hi k (Finset.mem_inter.mp hk).2 (Finset.mem_inter.mp hk).1
      have hsub2 : ∀ i ∈ Cz z, (Pz z).filter (fun l => ¬ D.adj i l) ⊆ U i := fun i hi l hl =>
        hCz_non_U z l (Finset.mem_filter.mp hl).1 i hi (Finset.mem_filter.mp hl).2
      have hdisj : ∀ i ∈ Cz z, Disjoint (D.gapSet i ∩ Cz z) ((Pz z).filter (fun l => ¬ D.adj i l)) :=
        fun i _ => Finset.disjoint_left.mpr fun u h1 h2 =>
          Finset.disjoint_left.mp (hPz_disj_Cz z) (Finset.mem_filter.mp h2).1 (Finset.mem_inter.mp h1).2
      have hsplit : ∀ i ∈ Cz z,
          (∑ k ∈ D.gapSet i ∩ Cz z, x k) + (∑ l ∈ Pz z, if ¬ D.adj i l then x l else 0) ≤
            ∑ k ∈ U i, x k := fun i hi => by
        rw [← Finset.sum_filter, ← Finset.sum_union (hdisj i hi)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (hsub1 i hi) (hsub2 i hi))
          fun _ _ _ => hx _
      have hs := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsplit i hi) (hx i)
      simp_rw [mul_add, Finset.sum_add_distrib] at hs
      have hG2 : ∑ i ∈ Cz z, x i * ∑ k ∈ D.gapSet i ∩ Cz z, x k = 2 * Gz z := by
        dsimp only [Gz]
        calc ∑ i ∈ Cz z, x i * ∑ k ∈ D.gapSet i ∩ Cz z, x k
            = ∑ i ∈ Cz z, ∑ k ∈ D.gapSet i ∩ Cz z, x i * x k :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = _ := by ring
      have hPβ : p z * β z ≤ ∑ i ∈ Cz z, x i * ∑ l ∈ Pz z, if ¬ D.adj i l then x l else 0 := by
        have hswap : ∑ i ∈ Cz z, x i * ∑ l ∈ Pz z, (if ¬ D.adj i l then x l else 0) =
            ∑ l ∈ Pz z, x l * ∑ i ∈ (Cz z).filter (fun i => ¬ D.adj i l), x i := by
          calc _ = ∑ i ∈ Cz z, ∑ l ∈ Pz z, if ¬ D.adj i l then x i * x l else 0 :=
                Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
            _ = ∑ l ∈ Pz z, ∑ i ∈ Cz z, if ¬ D.adj i l then x i * x l else 0 := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun l _ => by
                rw [Finset.mul_sum, ← Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hswap]; dsimp only [p, Pz]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hx l)
        refine hβ_le z ((Cz z).filter (fun i => ¬ D.adj i l)) ⟨Finset.filter_subset _ _, ?_⟩
        intro a ha b hb hab
        by_contra hcon; push Not at hcon
        have hal : D.adj a l := by
          by_contra hna; exact hcon.1 (Finset.mem_filter.mpr ⟨ha, hna⟩)
        have hbl : D.adj b l := by
          by_contra hnb; exact hcon.2 (Finset.mem_filter.mpr ⟨hb, hnb⟩)
        -- `a → b → l` vs `a → l` is a 2-step shortcut over `a → l`!!
        exact hno2 a l hal (OrientedDigraph.WalkLen.step hab
          (OrientedDigraph.WalkLen.step hbl (OrientedDigraph.WalkLen.zero l)))
      linarith
    rw [hrew, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => hrow z
  -- `C_z` is undirected triangle-free, so `A_z ≤ r_z^2 / 4` AND `A_z ≤ r_z * β_z`!
  have hAz_bounds : ∀ z : V, Az z ≤ r z * β z ∧ Az z ≤ (r z) ^ 2 / 4 := fun z => by
    constructor
    · obtain ⟨W, hWm, hWeq⟩ := Finset.mem_image.mp
        (Finset.min'_mem ((Finset.univ.filter (isVC z)).image (fun W => ∑ u ∈ W, x u))
          ((hvc_ne z).image _))
      have ⟨hWsub, hWvc⟩ := (Finset.mem_filter.mp hWm).2
      dsimp only [β, Az, r]; rw [← hWeq]
      have hle : ∑ a ∈ Cz z, ∑ b ∈ Cz z, (if D.adj a b then x a * x b else 0) ≤
          ∑ a ∈ Cz z, ∑ b ∈ Cz z, ((if a ∈ W then x a * x b else 0) + (if b ∈ W then x a * x b else 0)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => by
          by_cases hab : D.adj a b
          · rcases hWvc a ha b hb hab with h1 | h2
            · simp [hab, h1]; split_ifs <;> [exact mul_nonneg (hx a) (hx b); exact le_rfl]
            · simp [hab, h2]; split_ifs <;> [exact mul_nonneg (hx a) (hx b); exact le_rfl]
          · simp only [hab, ↓reduceIte]
            exact add_nonneg (by split_ifs <;> [exact mul_nonneg (hx a) (hx b); exact le_rfl])
              (by split_ifs <;> [exact mul_nonneg (hx a) (hx b); exact le_rfl])
      -- Wait: `Az ≤ ∑_a ∈ W, x_a * r_z`... we got `2 * r_z * β_z`!
      -- Charge each arc `a → b` ONLY ONCE (if `a ∈ W`, charge to `a`; else `b ∈ W`, charge to `b`)!
      have hle1 : ∑ a ∈ Cz z, ∑ b ∈ Cz z, (if D.adj a b then x a * x b else 0) ≤
          ∑ u ∈ W, x u * ∑ t ∈ Cz z, x t := by
        -- Rewrite RHS = `∑ a ∈ Cz, ∑ b ∈ Cz, (if a ∈ W ∧ D.adj a b then x a * x b else 0) + (if b ∈ W ∧ D.adj a b then ...)`
        have : ∀ a ∈ Cz z, ∀ b ∈ Cz z, (if D.adj a b then x a * x b else 0) ≤
            (if a ∈ W ∧ D.adj a b then x a * x b else 0) +
            (if b ∈ W ∧ D.adj a b then x a * x b else 0) := fun a ha b hb => by
          by_cases hab : D.adj a b
          · rcases hWvc a ha b hb hab with h1 | h2
            · simp [hab, h1]; split_ifs <;> [exact mul_nonneg (hx a) (hx b); exact le_rfl]
            · simp [hab, h2]; split_ifs <;> [exact mul_nonneg (hx a) (hx b); exact le_rfl]
          · simp [hab]
        have hs := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => this a ha b hb
        simp_rw [Finset.sum_add_distrib] at hs
        have h1 : (∑ a ∈ Cz z, ∑ b ∈ Cz z, if a ∈ W ∧ D.adj a b then x a * x b else 0) =
            ∑ u ∈ W, x u * ∑ t ∈ Cz z, if D.adj u t then x t else 0 := by
          calc _ = ∑ a ∈ W, ∑ b ∈ Cz z, if D.adj a b then x a * x b else 0 := by
                have hW_rw : ∀ a ∈ W, (∑ b ∈ Cz z, if a ∈ W ∧ D.adj a b then x a * x b else 0) =
                    ∑ b ∈ Cz z, if D.adj a b then x a * x b else 0 := fun a ha =>
                  Finset.sum_congr rfl fun b _ => by simp only [ha, true_and]
                rw [← Finset.sum_congr rfl hW_rw]
                symm; refine Finset.sum_subset hWsub fun a _ hna =>
                  Finset.sum_eq_zero fun b _ => by simp only [hna, false_and, ↓reduceIte]
            _ = _ := Finset.sum_congr rfl fun u _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        have h2 : (∑ a ∈ Cz z, ∑ b ∈ Cz z, if b ∈ W ∧ D.adj a b then x a * x b else 0) =
            ∑ u ∈ W, x u * ∑ t ∈ Cz z, if D.adj t u then x t else 0 := by
          rw [Finset.sum_comm]
          calc _ = ∑ b ∈ W, ∑ a ∈ Cz z, if D.adj a b then x a * x b else 0 := by
                have hW_rw : ∀ b ∈ W, (∑ a ∈ Cz z, if b ∈ W ∧ D.adj a b then x a * x b else 0) =
                    ∑ a ∈ Cz z, if D.adj a b then x a * x b else 0 := fun b hb =>
                  Finset.sum_congr rfl fun a _ => by simp only [hb, true_and]
                rw [← Finset.sum_congr rfl hW_rw]
                symm; refine Finset.sum_subset hWsub fun b _ hnb =>
                  Finset.sum_eq_zero fun a _ => by simp only [hnb, false_and, ↓reduceIte]
            _ = _ := Finset.sum_congr rfl fun u _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        rw [h1, h2, ← Finset.sum_add_distrib] at hs
        refine le_trans hs (Finset.sum_le_sum fun u _ => ?_)
        rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hx u)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun t _ => by
          by_cases h1 : D.adj u t
          · simp [h1, D.oriented u t h1]
          · by_cases h2 : D.adj t u <;> simp [h1, h2, hx t]
      calc _ ≤ ∑ u ∈ W, x u * ∑ t ∈ Cz z, x t := hle1
        _ = (∑ t ∈ Cz z, x t) * ∑ u ∈ W, x u := by rw [← Finset.sum_mul, mul_comm]
    · exact triangle_free_edge_le_sq_div_four D.adj D.loopless D.oriented (Cz z)
        (fun a _ b _ c _ hab hbc h => by
          rcases h with hac | hca
          · exact hno2 a c hac (OrientedDigraph.WalkLen.step hab
              (OrientedDigraph.WalkLen.step hbc (OrientedDigraph.WalkLen.zero c)))
          · exact qfree_no_triangle hQF (by omega) hab hbc hca)
        x (fun _ _ => hx _)
  -- `D_1 ≤ ∑ G_z`, `D_2 = ∑ (G_z + A_z)`, and `‖w‖^2 - ρ = D_1 + D_2 - ‖p - r‖^2 / 4 ≤ 2 E_*`!
  have hD1_le : ((∑ z : V, (p z) ^ 2) - ρ) / 2 ≤ ∑ z : V, Gz z := by
    have hsq : ∑ z : V, (p z) ^ 2 = ∑ i : V, ∑ k : V, if σ i = σ k then x i * x k else 0 := by
      dsimp only [p]
      calc ∑ z : V, (∑ i ∈ Finset.univ.filter (fun i => σ i = z), x i) ^ 2
          = ∑ z : V, ∑ i ∈ Finset.univ.filter (fun i => σ i = z),
              ∑ k : V, if σ i = σ k then x i * x k else 0 :=
            Finset.sum_congr rfl fun z _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mul_sum, show Finset.univ.filter (fun k => σ k = z) =
                Finset.univ.filter (fun k => σ i = σ k) by
                ext k; simp [(Finset.mem_filter.mp hi).2, eq_comm], Finset.sum_filter]
        _ = _ := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := σ)
            (f := fun i => ∑ k : V, if σ i = σ k then x i * x k else 0)
            (fun _ _ => Finset.mem_univ _)
    have hd : ρ = ∑ i : V, ∑ k : V, if i = k then x i * x k else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp [sq]
    have h2G : 2 * ∑ z : V, Gz z = ∑ i : V, ∑ k : V, if σ (σ i) = σ (σ k) ∧ k ∈ D.gapSet i then x i * x k else 0 := by
      dsimp only [Gz, Cz]
      calc 2 * ∑ z : V, (∑ i ∈ Finset.univ.filter (fun i => σ (σ i) = z),
              ∑ k ∈ D.gapSet i ∩ Finset.univ.filter (fun i => σ (σ i) = z), x i * x k) / 2
          = ∑ z : V, ∑ i ∈ Finset.univ.filter (fun i => σ (σ i) = z),
              ∑ k : V, if σ (σ i) = σ (σ k) ∧ k ∈ D.gapSet i then x i * x k else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [mul_div_cancel₀ _ (by norm_num)]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [show D.gapSet i ∩ Finset.univ.filter (fun i => σ (σ i) = z) =
              Finset.univ.filter (fun k => σ (σ i) = σ (σ k) ∧ k ∈ D.gapSet i) by
              ext k; simp [(Finset.mem_filter.mp hi).2, eq_comm, and_comm], Finset.sum_filter]
        _ = _ := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun i => σ (σ i))
            (f := fun i => ∑ k : V, if σ (σ i) = σ (σ k) ∧ k ∈ D.gapSet i then x i * x k else 0)
            (fun _ _ => Finset.mem_univ _)
    rw [hsq, hd, ← Finset.sum_sub_distrib]
    suffices hle : ∑ i : V, ((∑ k : V, if σ i = σ k then x i * x k else 0) -
        ∑ k : V, if i = k then x i * x k else 0) ≤ 2 * ∑ z : V, Gz z by linarith
    rw [h2G]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases heq : i = k
    · subst heq; simp [D.not_mem_gapSet_self]
    · by_cases hs : σ i = σ k
      · have hs2 : σ (σ i) = σ (σ k) := congrArg σ hs
        have hgap : k ∈ D.gapSet i := by
          rw [OrientedDigraph.mem_gapSet]; refine ⟨Ne.symm heq, ?_, ?_⟩
          · intro hik; exact hno2 i (σ i) (hσ_adj i)
              (OrientedDigraph.WalkLen.step hik (OrientedDigraph.WalkLen.step (hs ▸ hσ_adj k) (OrientedDigraph.WalkLen.zero _)))
          · intro hki; exact hno2 k (σ k) (hσ_adj k)
              (OrientedDigraph.WalkLen.step hki (OrientedDigraph.WalkLen.step (hs.symm ▸ hσ_adj i) (OrientedDigraph.WalkLen.zero _)))
        simp [heq, hs, hgap]
      · simp only [heq, hs, ↓reduceIte, sub_zero]
        split_ifs <;> [exact mul_nonneg (hx i) (hx k); exact le_rfl]
  have hD2_eq : ((∑ z : V, (r z) ^ 2) - ρ) / 2 = ∑ z : V, (Gz z + Az z) := by
    have hsq : ∑ z : V, (r z) ^ 2 = ∑ i : V, ∑ k : V, if σ (σ i) = σ (σ k) then x i * x k else 0 := by
      dsimp only [r]
      calc ∑ z : V, (∑ i ∈ Finset.univ.filter (fun i => σ (σ i) = z), x i) ^ 2
          = ∑ z : V, ∑ i ∈ Finset.univ.filter (fun i => σ (σ i) = z),
              ∑ k : V, if σ (σ i) = σ (σ k) then x i * x k else 0 :=
            Finset.sum_congr rfl fun z _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mul_sum, show Finset.univ.filter (fun k => σ (σ k) = z) =
                Finset.univ.filter (fun k => σ (σ i) = σ (σ k)) by
                ext k; simp [(Finset.mem_filter.mp hi).2, eq_comm], Finset.sum_filter]
        _ = _ := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun i => σ (σ i))
            (f := fun i => ∑ k : V, if σ (σ i) = σ (σ k) then x i * x k else 0)
            (fun _ _ => Finset.mem_univ _)
    have hd : ρ = ∑ i : V, ∑ k : V, if i = k then x i * x k else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp [sq]
    have h2R : 2 * ∑ z : V, (Gz z + Az z) =
        ∑ z : V, ∑ i ∈ Cz z, ∑ k ∈ Cz z, if i ≠ k then x i * x k else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
      have hAsym : Az z = ∑ i ∈ Cz z, ∑ k ∈ Cz z, if D.adj k i then x i * x k else 0 := by
        dsimp only [Az]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      have h2G : 2 * Gz z = ∑ i ∈ Cz z, ∑ k ∈ Cz z, if k ∈ D.gapSet i then x i * x k else 0 := by
        dsimp only [Gz]; rw [mul_div_cancel₀ _ (by norm_num)]
        exact Finset.sum_congr rfl fun i _ => by
          rw [show D.gapSet i ∩ Cz z = (Cz z).filter (· ∈ D.gapSet i) by ext k; simp [and_comm], Finset.sum_filter]
      rw [show 2 * (Gz z + Az z) = 2 * Gz z + (Az z + Az z) by ring, h2G,
          show Az z + Az z = (∑ i ∈ Cz z, ∑ k ∈ Cz z, if D.adj i k then x i * x k else 0) +
            ∑ i ∈ Cz z, ∑ k ∈ Cz z, if D.adj k i then x i * x k else 0 from congrArg₂ (· + ·) rfl hAsym]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases heq : i = k
      · subst heq; simp [D.loopless, D.not_mem_gapSet_self]
      · by_cases h1 : D.adj i k
        · have h2 : ¬ D.adj k i := D.oriented i k h1
          have h3 : k ∉ D.gapSet i := fun h => (OrientedDigraph.mem_gapSet_mp h).2.1 h1
          simp [heq, h1, h2, h3]
        · by_cases h2 : D.adj k i
          · have h3 : k ∉ D.gapSet i := fun h => (OrientedDigraph.mem_gapSet_mp h).2.2 h2
            simp [heq, h1, h2, h3]
          · have h3 : k ∈ D.gapSet i := OrientedDigraph.mem_gapSet_mpr ⟨Ne.symm heq, h1, h2⟩
            simp [heq, h1, h2, h3]
    have hRHS : ∑ z : V, ∑ i ∈ Cz z, ∑ k ∈ Cz z, (if i ≠ k then x i * x k else 0) =
        (∑ z : V, (r z) ^ 2) - ρ := by
      rw [hsq, hd, ← Finset.sum_sub_distrib]
      dsimp only [Cz]
      calc _ = ∑ z : V, ∑ i ∈ Finset.univ.filter (fun i => σ (σ i) = z),
              ∑ k : V, if σ (σ i) = σ (σ k) ∧ i ≠ k then x i * x k else 0 :=
            Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i hi => by
              rw [show Finset.univ.filter (fun k => σ (σ k) = z) =
                Finset.univ.filter (fun k => σ (σ i) = σ (σ k)) by
                ext k; simp [(Finset.mem_filter.mp hi).2, eq_comm], ← Finset.sum_filter,
                Finset.filter_filter, Finset.sum_filter]
        _ = ∑ i : V, ∑ k : V, if σ (σ i) = σ (σ k) ∧ i ≠ k then x i * x k else 0 :=
            Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := fun i => σ (σ i)) (f := fun i => ∑ k : V, if σ (σ i) = σ (σ k) ∧ i ≠ k then x i * x k else 0)
              (fun _ _ => Finset.mem_univ _)
        _ = _ := Finset.sum_congr rfl fun i _ => by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
            by_cases heq : i = k
            · subst heq; simp
            · by_cases hs : σ (σ i) = σ (σ k) <;> simp [heq, hs]
    linarith
  have hw_norm_le : (∑ j : V, (w j) ^ 2) - ρ ≤ 2 * Estar := by
    have hident : (∑ j : V, (w j) ^ 2) - ρ =
        ((∑ z : V, (p z) ^ 2) - ρ) / 2 + ((∑ z : V, (r z) ^ 2) - ρ) / 2 -
        (∑ z : V, (p z - r z) ^ 2) / 4 := by
      have hw2 : ∑ j : V, (w j) ^ 2 = (∑ j : V, ((p j) ^ 2 + (r j) ^ 2) / 2) -
          (∑ j : V, (p j - r j) ^ 2) / 4 := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hw_eq j]; ring
      rw [hw2]
      have : ∑ j : V, ((p j) ^ 2 + (r j) ^ 2) / 2 =
          ((∑ z : V, (p z) ^ 2) + ∑ z : V, (r z) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [this]; ring
    have hAz_comb : ∀ z : V, Az z - (p z - r z) ^ 2 / 4 ≤ 2 * p z * β z := fun z => by
      have ⟨h1, h2⟩ := hAz_bounds z
      have hp_nn : 0 ≤ p z := Finset.sum_nonneg fun _ _ => hx _
      have hr_nn : 0 ≤ r z := Finset.sum_nonneg fun _ _ => hx _
      have hβz_nn : 0 ≤ β z := hβ_nn z
      by_cases hpr : r z ≤ 2 * p z
      · nlinarith [sq_nonneg (p z - r z)]
      · push Not at hpr
        have hr_pos : 0 < r z := by linarith
        have hstep : Az z - 2 * p z * β z ≤ (1 - 2 * p z / r z) * Az z := by
          have : 2 * p z / r z * Az z ≤ 2 * p z * β z := by
            have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * p z / r z by positivity)
            have heq : 2 * p z / r z * (r z * β z) = 2 * p z * β z := by field_simp [hr_pos.ne']
            linarith
          linarith
        have h2' : (1 - 2 * p z / r z) * Az z ≤ (1 - 2 * p z / r z) * ((r z) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left h2 (by rw [sub_nonneg, div_le_one hr_pos]; linarith)
        have heq : (1 - 2 * p z / r z) * ((r z) ^ 2 / 4) = (r z) ^ 2 / 4 - p z * r z / 2 := by
          field_simp [hr_pos.ne']; ring
        nlinarith [sq_nonneg (p z)]
    have hsum_Az : (∑ z : V, Az z) - (∑ z : V, (p z - r z) ^ 2) / 4 ≤ 2 * ∑ z : V, p z * β z := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => by linarith [hAz_comb z]
    rw [hident, hD2_eq, Finset.sum_add_distrib]
    have h2G_sum : ∑ z : V, Gz z + ∑ z : V, Gz z = 2 * ∑ z : V, Gz z := by ring
    have hGz_nn : 0 ≤ ∑ z : V, Gz z := Finset.sum_nonneg fun z _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hx _) (hx _)) (by norm_num)
    linarith [hD1_le, hsum_Az, hEstar_ge, h2G_sum, hGz_nn]
  -- Final closing inequality `4 * (G - E_*)^2 ≤ 2 * G * (1 - ‖w‖^2)`!
  have hE_nn : 0 ≤ Estar := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)
  have hGE_nn : 0 ≤ G - Estar := by
    rw [← hG_split]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (by dsimp only [M]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => hx _))
  have hG_nn : 0 ≤ G := by dsimp only [G]; linarith
  have hkey : 4 * (G - Estar) ^ 2 ≤ 2 * G * (1 - ∑ j : V, (w j) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left (show G - Estar ≤ G by linarith) hGE_nn]
  have hsq : 4 * (∑ j : V, w j * D.outSum x j) ^ 2 = (G - Estar) ^ 2 := by
    rw [← hG_split]; ring
  have h4 : (2 / (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 2))) * T = G / 8 := by dsimp only [G]; norm_num; ring
  rw [h4]; linarith

/-! ## Section 4: Conditioning & Bare-Column Theorems (Turn 25 Thm 2, Turn 27 Thms 3–4) -/

/-- **Turn 25 Theorem 2 (`dag_turn25_trackA.md` §2 `(3)–(4)`): Terminal-Subgraph Price at `q = 3`.**
For any probability `a` supported on `C` and any signed vector `w` satisfying `(3)`:
- `4 (Aᵀ a)_j + (A a)_j + a_j - 1 ≤ (F w)_j` for all `j`, and
- `a_j + (A a)_j + (A w)_j ≤ 1` for all `j`,
every bare `V` stationary column (`x, y, s ≥ 0`, `F x = Aᵀ y`, `A x + y = 1 + s`) satisfies `∑ y ≥ 1`!
Also includes the local version `(4)` with `w = θ e_i` for any nonempty terminal `C ⊆ O_i`. -/
theorem terminal_subgraph_price_q3
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V)
    (a : V → ℝ) (ha_nn : ∀ j, 0 ≤ a j) (ha_sum : ∑ j : V, a j = 1)
    (w : V → ℝ)
    (h1 : ∀ j : V, 4 * D.inSum a j + D.outSum a j + a j - 1 ≤ D.gapSum w j)
    (h2 : ∀ j : V, a j + D.outSum a j + D.outSum w j ≤ 1)
    {x y s : V → ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) (hs : ∀ j, 0 ≤ s j)
    (hf : ∀ j : V, D.gapSum x j = D.inSum y j)
    (hrow : ∀ j : V, D.outSum x j + y j = 1 + s j) :
    1 ≤ ∑ j : V, y j := by
  have hcov : 1 ≤ ∑ j : V, a j * (D.outSum x j + y j) := by
    rw [← ha_sum]; exact Finset.sum_le_sum fun j _ => by
      nlinarith [hrow j, ha_nn j, hs j]
  have hzero : 0 = ∑ j : V, a j * (D.inSum y j - D.gapSum x j) := by
    simp [hf]
  have hstep : ∑ j : V, a j * (D.outSum x j + y j) +
      ∑ j : V, a j * (D.inSum y j - D.gapSum x j) ≤
      (∑ j : V, x j * (D.inSum a j - D.gapSum a j)) +
        ∑ j : V, y j * (a j + D.outSum a j) := by
    have heq : (∑ j : V, a j * (D.outSum x j + y j)) +
        (∑ j : V, a j * (D.inSum y j - D.gapSum x j)) =
        (∑ j : V, x j * (D.inSum a j - D.gapSum a j)) +
          ∑ j : V, y j * (a j + D.outSum a j) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA := D.sum_mul_outSum_eq_sum_mul_inSum x a
      have hAt := D.sum_mul_outSum_eq_sum_mul_inSum y a
      have hF := D.sum_mul_gapSum_symm x a
      have hya : ∑ j : V, a j * y j = ∑ j : V, y j * a j := Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hAt' : ∑ j : V, a j * D.inSum y j = ∑ j : V, y j * D.outSum a j := by
        rw [← D.sum_mul_outSum_eq_sum_mul_inSum]
      linarith
    rw [heq]
  have h3a : 3 * ∑ j : V, a j * (D.outSum x j + y j) - 3 =
      3 * ∑ j : V, a j * (D.outSum x j + y j - 1) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ha_sum]; ring
  -- Direct Turn 25 `(3)` accounting: `1 ≤ 3 Dᵀ x + aᵀ y + aᵀ (Aᵀ y - F x)`!
  -- Wait: check `∑ a_j (D.inSum x j)`! `hcov` gives `∑ a_j (A x + y)_j ≥ 1`, so:
  -- `∑ a_j (3 A x + y)_j = 3 ∑ a_j (A x + y)_j - 2 ∑ a_j y_j ≥ 3 - 2 ∑ a_j y_j`!
  -- Actually `hcov` is `1 ≤ aᵀ (A x + y)` AND `1 ≤ ∑ a_j * 1 = aᵀ (A x + y - s) ≤ Dᵀ x + aᵀ y`!
  -- Note `D = Aᵀ a`, `H = A a`! So `3 Dᵀ x + aᵀ y + aᵀ (Aᵀ y - F x) = (4 D - (1 - H - a))ᵀ x + (a + H)ᵀ y`?
  -- Wait: `Dᵀ x = aᵀ A x`! And `aᵀ F x = (F a)ᵀ x = (1 - a - H - D)ᵀ x`!
  -- So `3 Dᵀ x - (F a)ᵀ x = (4 D + H + a - 1)ᵀ x`!!
  have hacc : (∑ j : V, a j * (3 * D.outSum x j + y j)) +
      ∑ j : V, a j * (D.inSum y j - D.gapSum x j) =
      (∑ j : V, (4 * D.inSum a j + D.outSum a j + a j - 1) * x j) +
        ∑ j : V, (a j + D.outSum a j) * y j := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : ∑ j : V, a j * (3 * D.outSum x j) = 3 * ∑ j : V, D.inSum a j * x j := by
      calc _ = 3 * ∑ j : V, a j * D.outSum x j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = 3 * ∑ j : V, x j * D.inSum a j := by rw [D.sum_mul_outSum_eq_sum_mul_inSum]
        _ = _ := by congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hAt : ∑ j : V, a j * D.inSum y j = ∑ j : V, D.outSum a j * y j := by
      have := (D.sum_mul_outSum_eq_sum_mul_inSum a y).symm
      rw [this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hF : ∑ j : V, a j * D.gapSum x j =
        ∑ j : V, (1 - a j - D.outSum a j - D.inSum a j) * x j := by
      rw [D.sum_mul_gapSum_symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp := D.partition_sum a j; rw [ha_sum] at hp
      have : D.gapSum a j = 1 - a j - D.outSum a j - D.inSum a j := by linarith
      rw [this]; ring
    have hya : ∑ j : V, a j * y j = ∑ j : V, a j * y j := rfl
    rw [hA, hAt, hF]
    have : ∑ j : V, (4 * D.inSum a j + D.outSum a j + a j - 1) * x j =
        3 * (∑ j : V, D.inSum a j * x j) - ∑ j : V, (1 - a j - D.outSum a j - D.inSum a j) * x j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2' : ∑ j : V, (a j + D.outSum a j) * y j =
        (∑ j : V, a j * y j) + ∑ j : V, D.outSum a j * y j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hw_pair : ∑ j : V, D.gapSum w j * x j = ∑ j : V, D.outSum w j * y j := by
    calc ∑ j : V, D.gapSum w j * x j
        = ∑ j : V, x j * D.gapSum w j := Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = ∑ j : V, w j * D.gapSum x j := D.sum_mul_gapSum_symm w x
      _ = ∑ j : V, w j * D.inSum y j := Finset.sum_congr rfl fun j _ => by rw [hf j]
      _ = ∑ j : V, y j * D.outSum w j := (D.sum_mul_outSum_eq_sum_mul_inSum w y).symm
      _ = ∑ j : V, D.outSum w j * y j := Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hbound1 : ∑ j : V, (4 * D.inSum a j + D.outSum a j + a j - 1) * x j ≤
      ∑ j : V, D.gapSum w j * x j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h1 j) (hx j)
  have hbound2 : (∑ j : V, (a j + D.outSum a j) * y j) + ∑ j : V, D.outSum w j * y j ≤
      ∑ j : V, y j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by nlinarith [h2 j, hy j]
  -- Wait: `hcov` gives `∑ a_j (A x + y)_j ≥ 1`, NOT `∑ a_j (3 A x + y)_j ≥ 1` unless `3 * (1 - y_j) + y_j ≥ 1`!
  -- Yes!! `3 (A x)_j + y_j = (A x + y)_j + 2 (A x)_j ≥ (A x + y)_j ≥ 1`!!
  have hcov3 : 1 ≤ ∑ j : V, a j * (3 * D.outSum x j + y j) := by
    refine le_trans hcov (Finset.sum_le_sum fun j _ => ?_)
    have : 0 ≤ D.outSum x j := Finset.sum_nonneg fun _ _ => hx _
    nlinarith [ha_nn j]
  linarith

/-- **Turn 25 `(5)`: Two-Price Bare-Column Certificates Without Double Packing.**
Nonnegative token vectors `X, Y'` with `∑ Y' = N > 0` certifying:
- `X + q A X ≤ N`, `F X ≥ h Aᵀ Y'` ⇒ every bare `V` column has `∑ y ≥ 1`, and
- `X + q A X ≤ N`, `h X + q F X ≥ h (Y' + q Aᵀ Y')` ⇒ every bare `Q` column has `∑ μ ≥ 1`! -/
theorem two_price_bare_cert
    {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {X Y' : V → ℝ} {N : ℝ} (hN_pos : 0 < N)
    (_hX_nn : ∀ i, 0 ≤ X i) (hY'_nn : ∀ i, 0 ≤ Y' i) (hY'_sum : ∑ i : V, Y' i = N)
    (hpack : ∀ i : V, X i + (q : ℝ) * D.outSum X i ≤ N)
    (hpackY : ∀ i : V, Y' i + (q : ℝ) * D.outSum X i ≤ N) :
    let h : ℝ := (q : ℝ) - 2
    ((∀ i : V, h * D.inSum Y' i ≤ D.gapSum X i) →
      ∀ t y s : V → ℝ, (∀ i, 0 ≤ t i) → (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ s i) →
        (∀ i, D.gapSum t i = (q : ℝ) * h * D.inSum y i) →
        (∀ i, D.outSum t i + y i = 1 + s i) →
        1 ≤ ∑ i : V, y i) ∧
    ((∀ i : V, h * (Y' i + (q : ℝ) * D.inSum Y' i) ≤ h * X i + (q : ℝ) * D.gapSum X i) →
      ∀ z μ s : V → ℝ, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ μ i) → (∀ i, 0 ≤ s i) →
        (∀ i, h * z i + (q : ℝ) * D.gapSum z i = h * (μ i + (q : ℝ) * D.inSum μ i)) →
        (∀ i, z i + (q : ℝ) * D.outSum z i = 1 + s i) →
        1 ≤ ∑ i : V, μ i) := by
  intro h
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  constructor
  · intro hF t y s ht hy hs hf hrow
    have h1 : N ≤ ∑ i : V, Y' i * (D.outSum t i + y i) := by
      rw [← hY'_sum]; exact Finset.sum_le_sum fun i _ => by nlinarith [hrow i, hY'_nn i, hs i]
    have h2 : h * ∑ i : V, Y' i * D.outSum t i ≤ (q : ℝ) * h * ∑ i : V, y i * D.outSum X i := by
      calc h * ∑ i : V, Y' i * D.outSum t i
          = ∑ i : V, t i * (h * D.inSum Y' i) := by
            rw [D.sum_mul_outSum_eq_sum_mul_inSum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : V, t i * D.gapSum X i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hF i) (ht i)
        _ = ∑ i : V, X i * D.gapSum t i := D.sum_mul_gapSum_symm X t
        _ = ∑ i : V, X i * ((q : ℝ) * h * D.inSum y i) := Finset.sum_congr rfl fun i _ => by rw [hf i]
        _ = (q : ℝ) * h * ∑ i : V, y i * D.outSum X i := by
            have := (D.sum_mul_outSum_eq_sum_mul_inSum X y).symm
            rw [← this, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i : V, y i * (Y' i + (q : ℝ) * D.outSum X i) ≤ N * ∑ i : V, y i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by nlinarith [hpackY i, hy i]
    simp_rw [mul_add, Finset.sum_add_distrib] at h1 h3
    have hya : ∑ i : V, Y' i * y i = ∑ i : V, y i * Y' i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2' : ∑ i : V, Y' i * D.outSum t i ≤ ∑ i : V, y i * ((q : ℝ) * D.outSum X i) := by
      have : h * ∑ i : V, y i * ((q : ℝ) * D.outSum X i) = (q : ℝ) * h * ∑ i : V, y i * D.outSum X i := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      nlinarith
    nlinarith
  · intro hL z μ s hz hμ hs hf hrow
    have h1 : N ≤ ∑ i : V, Y' i * (z i + (q : ℝ) * D.outSum z i) := by
      rw [← hY'_sum]; exact Finset.sum_le_sum fun i _ => by nlinarith [hrow i, hY'_nn i, hs i]
    have h2 : ∑ i : V, Y' i * (z i + (q : ℝ) * D.outSum z i) =
        ∑ i : V, z i * (Y' i + (q : ℝ) * D.inSum Y' i) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · calc ∑ i : V, Y' i * ((q : ℝ) * D.outSum z i)
            = (q : ℝ) * ∑ i : V, Y' i * D.outSum z i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = (q : ℝ) * ∑ i : V, z i * D.inSum Y' i := by rw [D.sum_mul_outSum_eq_sum_mul_inSum]
          _ = ∑ i : V, z i * ((q : ℝ) * D.inSum Y' i) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : h * ∑ i : V, z i * (Y' i + (q : ℝ) * D.inSum Y' i) ≤
        h * ∑ i : V, μ i * (X i + (q : ℝ) * D.outSum X i) := by
      calc h * ∑ i : V, z i * (Y' i + (q : ℝ) * D.inSum Y' i)
          = ∑ i : V, z i * (h * (Y' i + (q : ℝ) * D.inSum Y' i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : V, z i * (h * X i + (q : ℝ) * D.gapSum X i) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) (hz i)
        _ = ∑ i : V, X i * (h * z i + (q : ℝ) * D.gapSum z i) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun i _ => by ring
            · calc ∑ i : V, z i * ((q : ℝ) * D.gapSum X i)
                  = (q : ℝ) * ∑ i : V, z i * D.gapSum X i := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
                _ = (q : ℝ) * ∑ i : V, X i * D.gapSum z i := by rw [D.sum_mul_gapSum_symm]
                _ = ∑ i : V, X i * ((q : ℝ) * D.gapSum z i) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : V, X i * (h * (μ i + (q : ℝ) * D.inSum μ i)) :=
            Finset.sum_congr rfl fun i _ => by rw [hf i]
        _ = h * ∑ i : V, μ i * (X i + (q : ℝ) * D.outSum X i) := by
            have : ∀ i : V, X i * (h * (μ i + (q : ℝ) * D.inSum μ i)) =
                h * (μ i * X i + (q : ℝ) * (X i * D.inSum μ i)) := fun i => by ring
            simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            rw [← Finset.mul_sum, ← D.sum_mul_outSum_eq_sum_mul_inSum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
    have h4 : ∑ j : V, μ j * (X j + (q : ℝ) * D.outSum X j) ≤ N * ∑ j : V, μ j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => by nlinarith [hpack j, hμ j]
    have h23 : h * ∑ i : V, Y' i * (z i + (q : ℝ) * D.outSum z i) ≤
        h * ∑ j : V, μ j * (X j + (q : ℝ) * D.outSum X j) := by rw [h2]; exact h3
    have h1' : h * N ≤ h * ∑ i : V, Y' i * (z i + (q : ℝ) * D.outSum z i) :=
      mul_le_mul_of_nonneg_left h1 hh_pos.le
    have h4' : h * ∑ j : V, μ j * (X j + (q : ℝ) * D.outSum X j) ≤ h * (N * ∑ j : V, μ j) :=
      mul_le_mul_of_nonneg_left h4 hh_pos.le
    nlinarith [mul_pos hh_pos hN_pos]

/-- **Turn 27 `(5)`: Two-Column Pairing Identity.**
For ANY two normalized (`b = 1`) stationary columns `(t, y, s)` and `(t', y', s')`,
`∑ y + yᵀ s' = ∑ y' + (y')ᵀ s` holds for BOTH `V` and `Q` (even for signed solutions!). -/
theorem two_column_pairing_identity
    {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) :
    let h : ℝ := (q : ℝ) - 2
    (∀ t y s t' y' s' : V → ℝ,
      (∀ i, D.outSum t i + y i = 1 + s i) → (∀ i, D.gapSum t i = (q : ℝ) * h * D.inSum y i) →
      (∀ i, D.outSum t' i + y' i = 1 + s' i) → (∀ i, D.gapSum t' i = (q : ℝ) * h * D.inSum y' i) →
      (∑ i : V, y i) + ∑ i : V, y i * s' i = (∑ i : V, y' i) + ∑ i : V, y' i * s i) ∧
    (∀ t y s t' y' s' : V → ℝ,
      (∀ i, t i + (q : ℝ) * D.outSum t i = 1 + s i) →
      (∀ i, h * t i + (q : ℝ) * D.gapSum t i = h * (y i + (q : ℝ) * D.inSum y i)) →
      (∀ i, t' i + (q : ℝ) * D.outSum t' i = 1 + s' i) →
      (∀ i, h * t' i + (q : ℝ) * D.gapSum t' i = h * (y' i + (q : ℝ) * D.inSum y' i)) →
      (∑ i : V, y i) + ∑ i : V, y i * s' i = (∑ i : V, y' i) + ∑ i : V, y' i * s i) := by
  intro h
  have hh_ne : h ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hqh_ne : (q : ℝ) * h ≠ 0 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    exact mul_ne_zero hq_pos.ne' hh_ne
  constructor
  · intro t y s t' y' s' hr1 hf1 hr2 hf2
    have h1 : (∑ i : V, y i) + ∑ i : V, y i * s' i =
        (∑ i : V, y i * D.outSum t' i) + ∑ i : V, y i * y' i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linarith [congrArg (y i * ·) (hr2 i)]
    have h2 : (∑ i : V, y' i) + ∑ i : V, y' i * s i =
        (∑ i : V, y' i * D.outSum t i) + ∑ i : V, y i * y' i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linarith [congrArg (y' i * ·) (hr1 i)]
    have hsym : (q : ℝ) * h * ∑ i : V, y i * D.outSum t' i =
        (q : ℝ) * h * ∑ i : V, y' i * D.outSum t i := by
      calc (q : ℝ) * h * ∑ i : V, y i * D.outSum t' i
          = ∑ i : V, t' i * ((q : ℝ) * h * D.inSum y i) := by
            rw [D.sum_mul_outSum_eq_sum_mul_inSum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : V, t' i * D.gapSum t i := Finset.sum_congr rfl fun i _ => by rw [hf1 i]
        _ = ∑ i : V, t i * D.gapSum t' i := D.sum_mul_gapSum_symm t t'
        _ = ∑ i : V, t i * ((q : ℝ) * h * D.inSum y' i) := Finset.sum_congr rfl fun i _ => by rw [hf2 i]
        _ = (q : ℝ) * h * ∑ i : V, y' i * D.outSum t i := by
            rw [D.sum_mul_outSum_eq_sum_mul_inSum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
    have := mul_left_cancel₀ hqh_ne hsym
    linarith
  · intro t y s t' y' s' hr1 hf1 hr2 hf2
    have h1 : (∑ i : V, y i) + ∑ i : V, y i * s' i =
        ∑ i : V, y i * (t' i + (q : ℝ) * D.outSum t' i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linarith [congrArg (y i * ·) (hr2 i)]
    have h2 : (∑ i : V, y' i) + ∑ i : V, y' i * s i =
        ∑ i : V, y' i * (t i + (q : ℝ) * D.outSum t i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linarith [congrArg (y' i * ·) (hr1 i)]
    have hsym : h * ∑ i : V, y i * (t' i + (q : ℝ) * D.outSum t' i) =
        h * ∑ i : V, y' i * (t i + (q : ℝ) * D.outSum t i) := by
      calc h * ∑ i : V, y i * (t' i + (q : ℝ) * D.outSum t' i)
          = ∑ i : V, t' i * (h * (y i + (q : ℝ) * D.inSum y i)) := by
            rw [Finset.mul_sum]; simp_rw [mul_add, Finset.sum_add_distrib]
            have hA : ∑ i : V, h * (y i * ((q : ℝ) * D.outSum t' i)) =
                ∑ i : V, t' i * (h * ((q : ℝ) * D.inSum y i)) := by
              have h0 := D.sum_mul_outSum_eq_sum_mul_inSum t' y
              have h1 := congrArg (fun u => h * (q : ℝ) * u) h0
              simp_rw [Finset.mul_sum] at h1
              convert h1 using 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
            have hB : ∑ i : V, h * (y i * t' i) = ∑ i : V, t' i * (h * y i) :=
              Finset.sum_congr rfl fun i _ => by ring
            rw [hB, hA, ← Finset.sum_add_distrib]
        _ = ∑ i : V, t' i * (h * t i + (q : ℝ) * D.gapSum t i) :=
            Finset.sum_congr rfl fun i _ => by rw [← hf1 i]
        _ = ∑ i : V, t i * (h * t' i + (q : ℝ) * D.gapSum t' i) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun i _ => by ring
            · have h0 := D.sum_mul_gapSum_symm t t'
              have h1 := congrArg ((q : ℝ) * ·) h0
              simp_rw [Finset.mul_sum] at h1
              convert h1 using 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : V, t i * (h * (y' i + (q : ℝ) * D.inSum y' i)) :=
            Finset.sum_congr rfl fun i _ => by rw [hf2 i]
        _ = h * ∑ i : V, y' i * (t i + (q : ℝ) * D.outSum t i) := by
            rw [Finset.mul_sum]; simp_rw [mul_add, Finset.sum_add_distrib]
            have hA : ∑ i : V, t i * (h * ((q : ℝ) * D.inSum y' i)) =
                ∑ i : V, h * (y' i * ((q : ℝ) * D.outSum t i)) := by
              have h0 := (D.sum_mul_outSum_eq_sum_mul_inSum t y').symm
              have h1 := congrArg (fun u => h * (q : ℝ) * u) h0
              simp_rw [Finset.mul_sum] at h1
              convert h1 using 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
            have hB : ∑ i : V, t i * (h * y' i) = ∑ i : V, h * (y' i * t i) :=
              Finset.sum_congr rfl fun i _ => by ring
            rw [hB, hA, ← Finset.sum_add_distrib]
        _ = _ := rfl
    have := mul_left_cancel₀ hh_ne hsym
    linarith

/-- **Turn 27 Theorem 3 (`dag_turn27_trackA.md` §2 `(6)–(7)`): One-Round Packing Elimination & Dual Pricing.**
1. For `V`, any `ξ ≥ 0, a ≥ 0` with `Aᵀ ξ ≤ A_{i,:}ᵀ`, `ξ_j - [j = i] ≤ a` (`j ∈ P`), `∑ ξ > 1 + a`
   forces `y_i = 0` on any capped complementary column (`t ≤ 1`, `s_i y_i = 0`, `∑ y ≤ 1`, `y_k = 0` for `k ∉ P`).
2. For `Q`, any `ξ ≥ 0` with `Bᵀ ξ ≤ B_{i,:}ᵀ`, `∑ ξ > 1` forces `y_i = 0`.
3. Post-round dual pricing `(7)` on the surviving price set `P` certifies `∑ y ≥ 1` for both `V` and `Q`! -/
theorem one_round_packing_elimination_and_dual
    {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (P : Finset V) :
    let h : ℝ := (q : ℝ) - 2
    -- (1) Packing elimination for `V`
    (∀ i : V, ∀ ξ : V → ℝ, ∀ a : ℝ, (∀ j, 0 ≤ ξ j) → 0 ≤ a →
      (∀ k : V, D.inSum ξ k ≤ D.adjInd i k) →
      (∀ j ∈ P, ξ j - (if j = i then 1 else 0) ≤ a) →
      1 + a < ∑ j : V, ξ j →
      ∀ t y s : V → ℝ, (∀ j, 0 ≤ t j) → (∀ j, t j ≤ 1) → (∀ j, 0 ≤ y j) →
        (∀ j, 0 ≤ s j) → (∀ j, D.outSum t j + y j = 1 + s j) →
        (∀ j, y j * s j = 0) → (∀ j ∉ P, y j = 0) → ∑ j : V, y j ≤ 1 →
        y i = 0) ∧
    -- (2) Packing elimination for `Q`
    (∀ i : V, ∀ ξ : V → ℝ, (∀ j, 0 ≤ ξ j) →
      (∀ k : V, ξ k + (q : ℝ) * D.inSum ξ k ≤ (if k = i then 1 else 0) + (q : ℝ) * D.adjInd i k) →
      1 < ∑ j : V, ξ j →
      ∀ t y s : V → ℝ, (∀ j, 0 ≤ t j) → (∀ j, t j ≤ 1) → (∀ j, 0 ≤ y j) →
        (∀ j, 0 ≤ s j) → (∀ j, t j + (q : ℝ) * D.outSum t j = 1 + s j) →
        (∀ j, y j * s j = 0) →
        y i = 0) ∧
    -- (3) Post-round dual pricing `(7)` for `V` and `Q`
    (∀ X D_tok : V → ℝ, ∀ N : ℝ, 0 < N → (∀ j, 0 ≤ X j) → (∀ j, 0 ≤ D_tok j) →
      ∑ j : V, D_tok j = N →
      (∀ j, h * D.inSum D_tok j ≤ D.gapSum X j) →
      (∀ j ∈ P, (q : ℝ) * D.outSum X j + D_tok j ≤ N) →
      ∀ t y s : V → ℝ, (∀ j, 0 ≤ t j) → (∀ j, 0 ≤ y j) → (∀ j, 0 ≤ s j) →
        (∀ j, D.outSum t j + y j = 1 + s j) →
        (∀ j, D.gapSum t j = (q : ℝ) * h * D.inSum y j) →
        (∀ j ∉ P, y j = 0) → 1 ≤ ∑ j : V, y j) ∧
    (∀ X D_tok : V → ℝ, ∀ N : ℝ, 0 < N → (∀ j, 0 ≤ D_tok j) →
      ∑ j : V, D_tok j = N →
      (∀ j, h * (D_tok j + (q : ℝ) * D.inSum D_tok j) ≤ h * X j + (q : ℝ) * D.gapSum X j) →
      (∀ j ∈ P, X j + (q : ℝ) * D.outSum X j ≤ N) →
      ∀ t y s : V → ℝ, (∀ j, 0 ≤ t j) → (∀ j, 0 ≤ y j) → (∀ j, 0 ≤ s j) →
        (∀ j, t j + (q : ℝ) * D.outSum t j = 1 + s j) →
        (∀ j, h * t j + (q : ℝ) * D.gapSum t j = h * (y j + (q : ℝ) * D.inSum y j)) →
        (∀ j ∉ P, y j = 0) → 1 ≤ ∑ j : V, y j) := by
  intro h
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `V` elimination
    intro i ξ a hξ ha hAT hcap hsum t y s ht ht1 hy hs hrow hcs hyP hY1
    by_contra hyi_ne
    have hyi_pos : 0 < y i := lt_of_le_of_ne (hy i) (Ne.symm hyi_ne)
    have hsi0 : s i = 0 := by nlinarith [hcs i]
    have hrowi : D.outSum t i + y i = 1 := by linarith [hrow i]
    have h1 : ∑ j : V, ξ j ≤ ∑ j : V, ξ j * (D.outSum t j + y j) := by
      exact Finset.sum_le_sum fun j _ => by nlinarith [hrow j, hξ j, hs j]
    have h2 : ∑ j : V, ξ j * D.outSum t j ≤ D.outSum t i := by
      rw [D.sum_mul_outSum_eq_sum_mul_inSum, D.outSum_eq_sum_adjInd]
      exact Finset.sum_le_sum fun k _ => by
        dsimp only [OrientedDigraph.inSum]
        have hk := hAT k; dsimp only [OrientedDigraph.adjInd] at hk ⊢
        have hsum_eq : (∑ j ∈ D.inn k, ξ j) = ∑ j : V, (if D.adj j k then (1 : ℝ) else 0) * ξ j := by
          rw [show D.inn k = Finset.univ.filter (fun j => D.adj j k) by ext j; simp [OrientedDigraph.mem_inn],
              Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have := mul_le_mul_of_nonneg_left hk (ht k)
        dsimp only [OrientedDigraph.inSum] at this
        have hswap : t k * (if D.adj i k then (1 : ℝ) else 0) = (if D.adj i k then (1 : ℝ) else 0) * t k := mul_comm _ _
        rw [hswap] at this; exact this
    have h3 : ∑ j : V, ξ j * y j ≤ y i + a * ∑ j : V, y j := by
      calc ∑ j : V, ξ j * y j
          ≤ ∑ j : V, ((if j = i then 1 else 0) + a) * y j :=
            Finset.sum_le_sum fun j _ => by
              by_cases hjP : j ∈ P
              · nlinarith [hcap j hjP, hy j]
              · rw [hyP j hjP]; simp
        _ = y i + a * ∑ j : V, y j := by
            simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq']
            rw [ite_eq_left (Finset.mem_univ i)]
            exact congrArg (y i + ·) (Finset.mul_sum _ _ _).symm
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    nlinarith
  · -- (2) `Q` elimination
    intro i ξ hξ hBT hsum t y s ht ht1 hy hs hrow hcs
    by_contra hyi_ne
    have hyi_pos : 0 < y i := lt_of_le_of_ne (hy i) (Ne.symm hyi_ne)
    have hsi0 : s i = 0 := by nlinarith [hcs i]
    have hrowi : t i + (q : ℝ) * D.outSum t i = 1 := by linarith [hrow i]
    have h1 : ∑ j : V, ξ j ≤ ∑ j : V, ξ j * (t j + (q : ℝ) * D.outSum t j) :=
      Finset.sum_le_sum fun j _ => by nlinarith [hrow j, hξ j, hs j]
    have h2 : ∑ j : V, ξ j * (t j + (q : ℝ) * D.outSum t j) =
        ∑ k : V, t k * (ξ k + (q : ℝ) * D.inSum ξ k) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      · calc ∑ j : V, ξ j * ((q : ℝ) * D.outSum t j)
            = (q : ℝ) * ∑ j : V, ξ j * D.outSum t j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = (q : ℝ) * ∑ k : V, t k * D.inSum ξ k := by rw [D.sum_mul_outSum_eq_sum_mul_inSum]
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have h3 : ∑ k : V, t k * (ξ k + (q : ℝ) * D.inSum ξ k) ≤ t i + (q : ℝ) * D.outSum t i := by
      rw [D.outSum_eq_sum_adjInd, Finset.mul_sum]
      calc ∑ k : V, t k * (ξ k + (q : ℝ) * D.inSum ξ k)
          ≤ ∑ k : V, t k * ((if k = i then 1 else 0) + (q : ℝ) * D.adjInd i k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hBT k) (ht k)
        _ = t i + ∑ k : V, (q : ℝ) * (D.adjInd i k * t k) := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  · -- (3a) `V` dual pricing `(7)`
    intro X D_tok N hN_pos hX hD hDsum hF hP t y s ht hy hs hrow hf hyP
    have h1 : N ≤ ∑ j : V, D_tok j * (D.outSum t j + y j) := by
      rw [← hDsum]; exact Finset.sum_le_sum fun j _ => by nlinarith [hrow j, hD j, hs j]
    have h2 : h * ∑ j : V, D_tok j * D.outSum t j ≤ (q : ℝ) * h * ∑ j : V, y j * D.outSum X j := by
      calc h * ∑ j : V, D_tok j * D.outSum t j
          = ∑ j : V, t j * (h * D.inSum D_tok j) := by
            rw [D.sum_mul_outSum_eq_sum_mul_inSum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : V, t j * D.gapSum X j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hF j) (ht j)
        _ = ∑ j : V, X j * D.gapSum t j := D.sum_mul_gapSum_symm X t
        _ = ∑ j : V, X j * ((q : ℝ) * h * D.inSum y j) := Finset.sum_congr rfl fun j _ => by rw [hf j]
        _ = (q : ℝ) * h * ∑ j : V, y j * D.outSum X j := by
            have := (D.sum_mul_outSum_eq_sum_mul_inSum X y).symm
            rw [← this, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ j : V, y j * ((q : ℝ) * D.outSum X j + D_tok j) ≤ N * ∑ j : V, y j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => by
        by_cases hjP : j ∈ P
        · nlinarith [hP j hjP, hy j]
        · rw [hyP j hjP]; simp
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    have h2' : ∑ j : V, D_tok j * D.outSum t j ≤ ∑ j : V, y j * ((q : ℝ) * D.outSum X j) := by
      have : h * ∑ j : V, y j * ((q : ℝ) * D.outSum X j) = (q : ℝ) * h * ∑ j : V, y j * D.outSum X j := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      nlinarith
    have hya : ∑ j : V, D_tok j * y j = ∑ j : V, y j * D_tok j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [mul_add, Finset.sum_add_distrib] at h3
    nlinarith
  · -- (3b) `Q` dual pricing `(7)`
    intro X D_tok N hN_pos hD hDsum hL hP t y s ht hy hs hrow hf hyP
    have h1 : N ≤ ∑ j : V, D_tok j * (t j + (q : ℝ) * D.outSum t j) := by
      rw [← hDsum]; exact Finset.sum_le_sum fun j _ => by nlinarith [hrow j, hD j, hs j]
    have h2 : ∑ j : V, D_tok j * (t j + (q : ℝ) * D.outSum t j) =
        ∑ j : V, t j * (D_tok j + (q : ℝ) * D.inSum D_tok j) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · calc ∑ j : V, D_tok j * ((q : ℝ) * D.outSum t j)
            = (q : ℝ) * ∑ j : V, D_tok j * D.outSum t j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = (q : ℝ) * ∑ j : V, t j * D.inSum D_tok j := by rw [D.sum_mul_outSum_eq_sum_mul_inSum]
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : h * ∑ j : V, t j * (D_tok j + (q : ℝ) * D.inSum D_tok j) ≤
        h * ∑ j : V, y j * (X j + (q : ℝ) * D.outSum X j) := by
      calc h * ∑ j : V, t j * (D_tok j + (q : ℝ) * D.inSum D_tok j)
          = ∑ j : V, t j * (h * (D_tok j + (q : ℝ) * D.inSum D_tok j)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : V, t j * (h * X j + (q : ℝ) * D.gapSum X j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hL j) (ht j)
        _ = ∑ j : V, X j * (h * t j + (q : ℝ) * D.gapSum t j) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun j _ => by ring
            · have h0 := D.sum_mul_gapSum_symm X t
              have h1' := congrArg ((q : ℝ) * ·) h0
              simp_rw [Finset.mul_sum] at h1'
              convert h1' using 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : V, X j * (h * (y j + (q : ℝ) * D.inSum y j)) :=
            Finset.sum_congr rfl fun j _ => by rw [hf j]
        _ = h * ∑ j : V, y j * (X j + (q : ℝ) * D.outSum X j) := by
            have : ∀ j : V, X j * (h * (y j + (q : ℝ) * D.inSum y j)) =
                h * (y j * X j + (q : ℝ) * (X j * D.inSum y j)) := fun j => by ring
            simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            rw [← Finset.mul_sum, ← D.sum_mul_outSum_eq_sum_mul_inSum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
    have h4 : ∑ j : V, y j * (X j + (q : ℝ) * D.outSum X j) ≤ N * ∑ j : V, y j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => by
        by_cases hjP : j ∈ P
        · nlinarith [hP j hjP, hy j]
        · rw [hyP j hjP]; simp
    have h1' : h * N ≤ h * ∑ j : V, y j * (X j + (q : ℝ) * D.outSum X j) :=
      le_trans (mul_le_mul_of_nonneg_left h1 hh_pos.le) (by rw [h2]; exact h3)
    have h4' : h * ∑ j : V, y j * (X j + (q : ℝ) * D.outSum X j) ≤ h * (N * ∑ j : V, y j) :=
      mul_le_mul_of_nonneg_left h4 hh_pos.le
    have hcomb : h * N ≤ h * (N * ∑ j : V, y j) := le_trans h1' h4'
    have hmul : 1 ≤ ∑ j : V, y j := by nlinarith [mul_pos hh_pos hN_pos]
    exact hmul

/-- **Turn 27 Theorem 4 (`dag_turn27_trackA.md` §2 `(9)–(10)`): False-Stall Two-Coordinate Obstruction.**
On a parameterized sign system `c + M u ≥ 0` (`0 ≤ u ≤ b`) where every single slack-zero face
`u_j = 0` (`j ∈ R_0`) has a feasible witness:
1. For every `α ≥ 0` with `αᵀ c < 0`, `-αᵀ c ≤ ∑_j b_j (αᵀ M)_j^+ - max_j b_j (αᵀ M)_j^+`,
   so `αᵀ M` must be strictly positive in at least TWO distinct coordinates of `R_0`!
2. Consequently, NO false stall exists with `|R_0| ≤ 1`! -/
theorem false_stall_two_coordinate_obstruction
    {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R] [Nonempty R]
    (c : ι → ℝ) (M : ι → R → ℝ) (b : R → ℝ) (_hb : ∀ j : R, 0 ≤ b j)
    (hwitness : ∀ j : R, ∃ u : R → ℝ, u j = 0 ∧ (∀ k, 0 ≤ u k) ∧ (∀ k, u k ≤ b k) ∧
      ∀ i : ι, 0 ≤ c i + ∑ k : R, M i k * u k) :
    (∀ α : ι → ℝ, (∀ i, 0 ≤ α i) → ∑ i : ι, α i * c i < 0 →
      let pos (j : R) : ℝ := b j * max 0 (∑ i : ι, α i * M i j)
      (∀ j : R, -(∑ i : ι, α i * c i) ≤ (∑ k : R, pos k) - pos j) ∧
      ∃ j1 j2 : R, j1 ≠ j2 ∧ 0 < ∑ i : ι, α i * M i j1 ∧ 0 < ∑ i : ι, α i * M i j2) ∧
    (Fintype.card R ≤ 1 → ∀ i : ι, 0 ≤ c i) := by
  constructor
  · intro α hα hneg pos
    have hbound : ∀ j : R, -(∑ i : ι, α i * c i) ≤ (∑ k : R, pos k) - pos j := fun j => by
      obtain ⟨u, huj, hu0, hub, hfeas⟩ := hwitness j
      have h0 : 0 ≤ ∑ i : ι, α i * (c i + ∑ k : R, M i k * u k) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hα i) (hfeas i)
      simp_rw [mul_add, Finset.sum_add_distrib] at h0
      have hswap : ∑ i : ι, α i * ∑ k : R, M i k * u k = ∑ k : R, (∑ i : ι, α i * M i k) * u k := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hswap] at h0
      have hle : ∑ k : R, (∑ i : ι, α i * M i k) * u k ≤ (∑ k : R, pos k) - pos j := by
        have hpj : (∑ i : ι, α i * M i j) * u j = 0 := by rw [huj, mul_zero]
        have hpos_j : pos j = ∑ k : R, if k = j then pos k else 0 := by simp
        rw [hpos_j, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj; rw [huj, mul_zero, ite_eq_left rfl, sub_self]
        · rw [ite_eq_right hkj, sub_zero]; dsimp only [pos]
          have h1 : (∑ i : ι, α i * M i k) * u k ≤ max 0 (∑ i : ι, α i * M i k) * u k :=
            mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (∑ i : ι, α i * M i k)) (hu0 k)
          have h2 : max 0 (∑ i : ι, α i * M i k) * u k ≤ max 0 (∑ i : ι, α i * M i k) * b k :=
            mul_le_mul_of_nonneg_left (hub k) (le_max_left (0 : ℝ) (∑ i : ι, α i * M i k))
          linarith
      linarith
    refine ⟨hbound, ?_⟩
    by_contra hcon; push Not at hcon
    by_cases hex : ∃ j : R, 0 < ∑ i : ι, α i * M i j
    · obtain ⟨j1, hj1⟩ := hex
      have hsum_eq : ∑ k : R, pos k = pos j1 := by
        rw [← Finset.sum_singleton pos j1]
        symm; refine Finset.sum_subset (Finset.subset_univ {j1}) fun k _ hk => ?_
        have hne : j1 ≠ k := fun h => hk (Finset.mem_singleton.mpr h.symm)
        dsimp only [pos]; rw [max_eq_left (hcon j1 k hne hj1), mul_zero]
      have := hbound j1; rw [hsum_eq, sub_self] at this; linarith
    · push Not at hex
      have hsum0 : ∑ k : R, pos k = 0 := Finset.sum_eq_zero fun k _ => by
        dsimp only [pos]; rw [max_eq_left (hex k), mul_zero]
      by_cases hneR : Nonempty R
      · obtain ⟨j0⟩ := hneR
        have hj0 : pos j0 = 0 := by dsimp only [pos]; rw [max_eq_left (hex j0), mul_zero]
        have := hbound j0; rw [hsum0, hj0, sub_self] at this; linarith
      · obtain ⟨j0⟩ := ‹Nonempty R›
        have hj0 : pos j0 = 0 := by dsimp only [pos]; rw [max_eq_left (hex j0), mul_zero]
        have := hbound j0; rw [hsum0, hj0, sub_self] at this; linarith
  · intro hcard i
    obtain ⟨j0⟩ := ‹Nonempty R›
    obtain ⟨u, huj0, _, _, hfeas⟩ := hwitness j0
    have hu0 : ∀ k : R, u k = 0 := fun k => by
      have heq : k = j0 := Fintype.card_le_one_iff.mp hcard k j0
      exact heq ▸ huj0
    simpa [hu0] using hfeas i

/-! ## Section 5: Paired Rayleigh Laws (Turn 25 Thms 5–6, Turn 27 Thm 7) -/

/-- Fractional adjacency matrix `0 ≤ D ≤ A` on a binary oriented digraph `A`. -/
structure FractionalSub {V : Type*} [Fintype V] [DecidableEq V] (A : OrientedDigraph V) where
  val : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ val i j
  le_adj : ∀ i j, val i j ≤ A.adjInd i j

namespace FractionalSub

variable {V : Type*} [Fintype V] [DecidableEq V] {A : OrientedDigraph V} (D : FractionalSub A)

def outSum (x : V → ℝ) (i : V) : ℝ := ∑ j : V, D.val i j * x j
def inSum (x : V → ℝ) (i : V) : ℝ := ∑ j : V, D.val j i * x j
def gapInd (i j : V) : ℝ := if i = j then 0 else 1 - D.val i j - D.val j i
def gapSum (x : V → ℝ) (i : V) : ℝ := ∑ j : V, D.gapInd i j * x j

noncomputable def threshV (q : ℕ) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) +
    ((q : ℝ) / ((q : ℝ) - 2)) * ∑ i : V, x i * D.gapSum x i

lemma gapInd_ge_adj (i j : V) : A.gapInd i j ≤ D.gapInd i j := by
  dsimp only [OrientedDigraph.gapInd, gapInd]
  by_cases hij : i = j
  · subst hij; simp [OrientedDigraph.mem_gapSet]
  · simp only [hij, ↓reduceIte, OrientedDigraph.mem_gapSet]
    by_cases h1 : A.adj i j
    · have h2 : ¬ A.adj j i := A.oriented i j h1
      simp only [h1, h2, not_true_eq_false, false_and, and_false, ↓reduceIte]
      have hl1 : D.val i j ≤ 1 := by simpa [OrientedDigraph.adjInd, h1] using D.le_adj i j
      have hl2 : D.val j i ≤ 0 := by simpa [OrientedDigraph.adjInd, h2] using D.le_adj j i
      linarith
    · by_cases h2 : A.adj j i
      · simp only [h1, h2, not_true_eq_false, and_false, ↓reduceIte]
        have hl1 : D.val i j ≤ 0 := by simpa [OrientedDigraph.adjInd, h1] using D.le_adj i j
        have hl2 : D.val j i ≤ 1 := by simpa [OrientedDigraph.adjInd, h2] using D.le_adj j i
        linarith
      · simp only [h1, h2, not_false_eq_true, and_self]
        have hl1 : D.val i j ≤ 0 := by simpa [OrientedDigraph.adjInd, h1] using D.le_adj i j
        have hl2 : D.val j i ≤ 0 := by simpa [OrientedDigraph.adjInd, h2] using D.le_adj j i
        rw [ite_eq_left ⟨Ne.symm hij, trivial⟩]; linarith

lemma outSum_le_adj {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) :
    D.outSum x i ≤ A.outSum x i := by
  rw [A.outSum_eq_sum_adjInd]; exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (D.le_adj i j) (hx j)

lemma gapSum_ge_adj {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) :
    A.gapSum x i ≤ D.gapSum x i := by
  rw [A.gapSum_eq_sum_gapInd]; exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (D.gapInd_ge_adj i j) (hx j)

end FractionalSub

/-- **Turn 25 §4 `(12)`: Fractional-Box Arc Filling Monotonicity.**
At any paired Rayleigh solution `D u + c p = 1`, `Dᵀ v + c p' = 1` (`0 < c < 1`, `b1 b2 = 1 + q h c`,
`u = p + b1 p'`, `v = p' + b2 p`, `∑ p = ∑ p' = 1`):
`V_D(u/q; 1) = c - (1 - c) ‖u‖² / (q h) < 1`, and filling `D` up to the binary support `A`
ONLY lowers `V`: `V_A(u/q; 1) ≤ V_D(u/q; 1) < 1`! -/
theorem fractional_box_arc_filling_mono
    {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (A : OrientedDigraph V) (D : FractionalSub A)
    {p p' : V → ℝ} {c b1 b2 : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hp_sum : ∑ i : V, p i = 1) (hp'_sum : ∑ i : V, p' i = 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hb1 : 0 < b1) (_hb2 : 0 < b2)
    (hb_prod : b1 * b2 = 1 + (q : ℝ) * ((q : ℝ) - 2) * c)
    (hrow1 : ∀ i, D.outSum (fun j => p j + b1 * p' j) i + c * p i = 1)
    (hrow2 : ∀ i, D.inSum (fun j => p' j + b2 * p j) i + c * p' i = 1) :
    let u : V → ℝ := fun j => p j + b1 * p' j
    let h : ℝ := (q : ℝ) - 2
    D.threshV q (fun j => u j / (q : ℝ)) 1 = c - (1 - c) * (∑ i : V, (u i) ^ 2) / ((q : ℝ) * h) ∧
    thresholdV q A (fun j => u j / (q : ℝ)) 1 ≤ D.threshV q (fun j => u j / (q : ℝ)) 1 ∧
    thresholdV q A (fun j => u j / (q : ℝ)) 1 < 1 := by
  intro u h
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hu_nn : ∀ i, 0 ≤ u i := fun i => add_nonneg (hp i) (mul_nonneg hb1.le (hp' i))
  have hu_sum : ∑ i : V, u i = 1 + b1 := by
    dsimp only [u]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hp'_sum]; ring
  have hb1v : ∀ j, b1 * (p' j + b2 * p j) = u j + (q : ℝ) * h * (c * p j) := fun j => by
    dsimp only [u, h]
    calc b1 * (p' j + b2 * p j) = b1 * p' j + (b1 * b2) * p j := by ring
      _ = b1 * p' j + (1 + (q : ℝ) * ((q : ℝ) - 2) * c) * p j := by rw [hb_prod]
      _ = (p j + b1 * p' j) + (q : ℝ) * ((q : ℝ) - 2) * (c * p j) := by ring
  have hF_eq : ∀ i, D.gapSum u i + (1 - c) * u i = (q : ℝ) * h * D.inSum (fun j => c * p j) i :=
    fun i => by
      have hpart : D.gapSum u i = (1 + b1) - u i - D.outSum u i - D.inSum u i := by
        rw [← hu_sum]
        dsimp only [FractionalSub.gapSum, FractionalSub.gapInd, FractionalSub.outSum, FractionalSub.inSum]
        calc ∑ j : V, (if i = j then 0 else 1 - D.val i j - D.val j i) * u j
            = ∑ j : V, (u j - (if i = j then u j else 0) - D.val i j * u j - D.val j i * u j) :=
              Finset.sum_congr rfl fun j _ => by
                by_cases h : i = j
                · subst h
                  have hli : D.val i i = 0 := le_antisymm (by simpa [OrientedDigraph.adjInd, A.loopless i] using D.le_adj i i) (D.nonneg i i)
                  simp only [↓reduceIte, hli, zero_mul, sub_self]
                · simp only [h, ↓reduceIte]; ring
          _ = _ := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
              simp only [Finset.mem_univ, ↓reduceIte]
      have h2' : D.inSum (fun j => b1 * (p' j + b2 * p j)) i = b1 * (1 - c * p' i) := by
        dsimp only [FractionalSub.inSum]
        have : ∑ j : V, D.val j i * (b1 * (p' j + b2 * p j)) =
            b1 * ∑ j : V, D.val j i * (p' j + b2 * p j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        have hr : D.inSum (fun j => p' j + b2 * p j) i = 1 - c * p' i := by linarith [hrow2 i]
        exact congrArg (b1 * ·) hr
      have h3' : D.inSum (fun j => b1 * (p' j + b2 * p j)) i =
          D.inSum u i + (q : ℝ) * h * D.inSum (fun j => c * p j) i := by
        dsimp only [FractionalSub.inSum]
        simp_rw [hb1v, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      have h1' : D.outSum u i = 1 - c * p i := by linarith [hrow1 i]
      dsimp only [u] at *; linarith
  have hVD_eq : D.threshV q (fun j => u j / (q : ℝ)) 1 =
      c - (1 - c) * (∑ i : V, (u i) ^ 2) / ((q : ℝ) * h) := by
    have hres : ∀ i : V, max 0 (1 - (q : ℝ) * D.outSum (fun j => u j / (q : ℝ)) i) = c * p i :=
      fun i => by
        have ho : (q : ℝ) * D.outSum (fun j => u j / (q : ℝ)) i = D.outSum u i := by
          dsimp only [FractionalSub.outSum]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by field_simp [hq_pos.ne']
        rw [ho, show 1 - D.outSum u i = c * p i by linarith [hrow1 i],
            max_eq_right (mul_nonneg hc0.le (hp i))]
    have hG : (q : ℝ) / h * ∑ i : V, (u i / (q : ℝ)) * D.gapSum (fun j => u j / (q : ℝ)) i =
        (∑ i : V, u i * D.gapSum u i) / ((q : ℝ) * h) := by
      have hg : ∀ i, D.gapSum (fun j => u j / (q : ℝ)) i = D.gapSum u i / (q : ℝ) := fun i => by
        dsimp only [FractionalSub.gapSum]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hg]
      have : ∑ i : V, u i / (q : ℝ) * (D.gapSum u i / (q : ℝ)) =
          (∑ i : V, u i * D.gapSum u i) / (q : ℝ) ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; field_simp [hq_pos.ne', hh_pos.ne']
    have hpair : ∑ i : V, u i * D.gapSum u i =
        (q : ℝ) * h * (c - ∑ i : V, (c * p i) ^ 2) - (1 - c) * ∑ i : V, (u i) ^ 2 := by
      have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
        congrArg (u i * ·) (hF_eq i)
      simp_rw [mul_add, Finset.sum_add_distrib] at hs
      have hRHS : ∑ i : V, u i * ((q : ℝ) * h * D.inSum (fun j => c * p j) i) =
          (q : ℝ) * h * (c - ∑ i : V, (c * p i) ^ 2) := by
        have hsw : ∑ i : V, u i * D.inSum (fun j => c * p j) i =
            ∑ j : V, (c * p j) * D.outSum u j := by
          dsimp only [FractionalSub.inSum, FractionalSub.outSum]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        calc _ = (q : ℝ) * h * ∑ i : V, u i * D.inSum (fun j => c * p j) i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = (q : ℝ) * h * ∑ j : V, (c * p j) * (1 - c * p j) := by
              rw [hsw]; congr 1; exact Finset.sum_congr rfl fun j _ => by
                congr 1; have := hrow1 j; dsimp only [u] at this ⊢; linarith
          _ = _ := by
              congr 1; simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
      have hsq : ∑ i : V, u i * ((1 - c) * u i) = (1 - c) * ∑ i : V, (u i) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    dsimp only [FractionalSub.threshV]; simp_rw [hres]; rw [hG, hpair]
    field_simp [hq_pos.ne', hh_pos.ne']; ring
  have hmono : thresholdV q A (fun j => u j / (q : ℝ)) 1 ≤ D.threshV q (fun j => u j / (q : ℝ)) 1 := by
    dsimp only [thresholdV, FractionalSub.threshV]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max_left 0 (by nlinarith [D.outSum_le_adj (fun j => div_nonneg (hu_nn j) hq_pos.le) i])) 2
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (D.gapSum_ge_adj (fun j => div_nonneg (hu_nn j) hq_pos.le) i)
          (div_nonneg (hu_nn i) hq_pos.le)) (div_nonneg hq_pos.le hh_pos.le)
  have hlt1 : D.threshV q (fun j => u j / (q : ℝ)) 1 < 1 := by
    rw [hVD_eq]
    have : 0 ≤ (1 - c) * (∑ i : V, (u i) ^ 2) / ((q : ℝ) * h) :=
      div_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    linarith
  exact ⟨hVD_eq, hmono, lt_of_le_of_lt hmono hlt1⟩

/-- **Turn 25 Theorem 5 (`dag_turn25_trackA.md` §4 `(13)–(14)`): Linear Filter for an Entire Fractional Box.**
At any paired law with `b1 ≤ √(1 + q h c)`, setting `y = c p`, `ε = 1 - c`, `s = A u + y - 1`,
`s' = Aᵀ v + c p' - 1`, `f = F u - q h Aᵀ y`, we have the exact identity `f + s = -ε u - b1 s'`
and all linear signs `(14)` including `2 (q - 1) (q - ∑ u) ≥ q h ε` and `∑ (-f - s) ≥ ε`! -/
theorem fractional_box_linear_filter
    {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (A : OrientedDigraph V) (D : FractionalSub A)
    {p p' : V → ℝ} {c b1 b2 : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hp_sum : ∑ i : V, p i = 1) (hp'_sum : ∑ i : V, p' i = 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hb_prod : b1 * b2 = 1 + (q : ℝ) * ((q : ℝ) - 2) * c)
    (hb_ord : b1 ≤ b2)
    (hrow1 : ∀ i, D.outSum (fun j => p j + b1 * p' j) i + c * p i = 1)
    (hrow2 : ∀ i, D.inSum (fun j => p' j + b2 * p j) i + c * p' i = 1) :
    let h : ℝ := (q : ℝ) - 2
    let u : V → ℝ := fun j => p j + b1 * p' j
    let v : V → ℝ := fun j => p' j + b2 * p j
    let y : V → ℝ := fun j => c * p j
    let ε : ℝ := 1 - c
    let s : V → ℝ := fun i => A.outSum u i + y i - 1
    let s' : V → ℝ := fun i => A.inSum v i + c * p' i - 1
    let f : V → ℝ := fun i => A.gapSum u i - (q : ℝ) * h * A.inSum y i
    (∀ i, f i + s i = -ε * u i - b1 * s' i) ∧
    (∀ i, y i ≤ u i ∧ 0 ≤ y i ∧ 0 ≤ s i ∧ 0 ≤ -f i - s i) ∧
    0 < ε ∧ ε ≤ ∑ i : V, (-f i - s i) ∧
    (q : ℝ) * h * ε ≤ 2 * ((q : ℝ) - 1) * ((q : ℝ) - ∑ i : V, u i) := by
  intro h u v y ε s s' f
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hu_nn : ∀ i, 0 ≤ u i := fun i => add_nonneg (hp i) (mul_nonneg hb1.le (hp' i))
  have hv_nn : ∀ i, 0 ≤ v i := fun i => add_nonneg (hp' i) (mul_nonneg hb2.le (hp i))
  have hu_sum : ∑ i : V, u i = 1 + b1 := by
    dsimp only [u]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hp'_sum]; ring
  have hb1v : ∀ j, b1 * v j = u j + (q : ℝ) * h * y j := fun j => by
    dsimp only [u, v, y, h]
    calc b1 * (p' j + b2 * p j) = b1 * p' j + (b1 * b2) * p j := by ring
      _ = b1 * p' j + (1 + (q : ℝ) * ((q : ℝ) - 2) * c) * p j := by rw [hb_prod]
      _ = (p j + b1 * p' j) + (q : ℝ) * ((q : ℝ) - 2) * (c * p j) := by ring
  have hid : ∀ i : V, f i + s i = -ε * u i - b1 * s' i := fun i => by
    have hpart := A.partition_sum u i; rw [hu_sum] at hpart
    have hb1in : b1 * A.inSum v i = A.inSum u i + (q : ℝ) * h * A.inSum y i := by
      dsimp only [OrientedDigraph.inSum, OrientedDigraph.inn]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by linarith [hb1v j]
    have hrow2' : b1 * (c * p' i) = b1 - b1 * D.inSum v i := by linarith [congrArg (b1 * ·) (hrow2 i)]
    -- Wait: `f + s = F u + A u + y - 1 - q h Aᵀ y = (1 + b1 - u - Aᵀ u) + y - 1 - q h Aᵀ y = b1 - u - b1 Aᵀ v + y = -ε u - b1 (Aᵀ v + c p' - 1)`!
    dsimp only [f, s, s', ε, u, y] at *; linarith [hpart, hb1in]
  have hs_nn : ∀ i : V, 0 ≤ s i := fun i => by
    dsimp only [s]; linarith [hrow1 i, D.outSum_le_adj hu_nn i]
  have hs'_nn : ∀ i : V, 0 ≤ s' i := fun i => by
    have hin : D.inSum v i ≤ A.inSum v i := by
      rw [A.inSum_eq_sum_adjInd]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (D.le_adj j i) (hv_nn j)
    dsimp only [s']; linarith [hrow2 i]
  have hsum_neg : ε ≤ ∑ i : V, (-f i - s i) := by
    have h1 : ∀ i, ε * u i ≤ -f i - s i := fun i => by
      have := hid i; nlinarith [hs'_nn i, hb1]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [← Finset.mul_sum, hu_sum] at hs
    nlinarith
  have hrat : (q : ℝ) * h * ε ≤ 2 * ((q : ℝ) - 1) * ((q : ℝ) - ∑ i : V, u i) := by
    have hb1_sq : b1 ^ 2 ≤ 1 + (q : ℝ) * h * c := by nlinarith
    have hb1_lt : b1 ≤ (q : ℝ) - 1 := by
      have : 1 + (q : ℝ) * h * c ≤ ((q : ℝ) - 1) ^ 2 := by
        have hqh_nn : 0 ≤ (q : ℝ) * h := mul_nonneg hq_pos.le hh_pos.le
        have hfac : ((q : ℝ) - 1) ^ 2 - (1 + (q : ℝ) * h * c) = (q : ℝ) * h * (1 - c) := by
          dsimp only [h]; ring
        nlinarith
      nlinarith
    rw [hu_sum]
    have : (q : ℝ) * h * ε = ((q : ℝ) - 1) ^ 2 - (1 + (q : ℝ) * h * c) := by dsimp only [h, ε]; ring
    nlinarith
  exact ⟨hid, fun i => ⟨by dsimp only [y, u]; nlinarith [hp i, hp' i, hc1, hb1],
      mul_nonneg hc0.le (hp i), hs_nn i, by have := hid i; nlinarith [hu_nn i, hs'_nn i, hc1, hb1]⟩,
    by dsimp only [ε]; linarith, hsum_neg, hrat⟩

/-- **Turn 25 Theorem 6 (`dag_turn25_trackA.md` §4 `(16)`): Exact Fractional Arc-Variance Identities.**
For any fractional `q`-free subgraph `D` (`0 ≤ D ≤ A`) and any weights `X : V → ℝ`,
with `o = D X`, `i = Dᵀ X`, `d = i - o`, `m = q o + X - (∑ X) 1`:
- `S_D(X) = ∑ X_j (d_j^2 + i_j m_j)`, and
- `S_D^*(X) = ∑ X_j (d_j^2 + o_j m_j)`. -/
theorem joint_two_orientation_arc_variance_laws
    {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (A : OrientedDigraph V) (hQF : QFree q A) (D : FractionalSub A)
    (X : V → ℝ) :
    let o : V → ℝ := D.outSum X
    let i : V → ℝ := D.inSum X
    let d : V → ℝ := fun j => i j - o j
    let m : V → ℝ := fun j => (q : ℝ) * o j + X j - (∑ k : V, X k)
    let U (a b : V) : ℝ := ∑ j : V, D.val a j * D.val b j * X j
    let E (a b : V) : ℝ := ∑ j : V, D.gapInd b j * (1 - D.val j a) * X j
    let s (a b : V) : ℝ := o a + ((q : ℝ) - 4) * o b + U a b - E a b
    (∑ a : V, ∑ b : V, D.val a b * X a * X b * s a b =
      ∑ j : V, X j * ((d j) ^ 2 + i j * m j)) ∧
    (∑ a : V, ∑ b : V, D.val a b * X a * X b * (s a b + m a - m b) =
      ∑ j : V, X j * ((d j) ^ 2 + o j * m j)) := by
  intro o i d m U E s
  have hD_or : ∀ a b : V, D.val a b * D.val b a = 0 := fun a b => by
    by_cases h1 : A.adj a b
    · have h2 : ¬ A.adj b a := A.oriented a b h1
      have : D.val b a = 0 := le_antisymm (by simpa [OrientedDigraph.adjInd, h2] using D.le_adj b a) (D.nonneg b a)
      rw [this, mul_zero]
    · have : D.val a b = 0 := le_antisymm (by simpa [OrientedDigraph.adjInd, h1] using D.le_adj a b) (D.nonneg a b)
      rw [this, zero_mul]
  have hD_no_tri : ∀ a b j : V, D.val a b * D.val b j * D.val j a = 0 := fun a b j => by
    by_cases h1 : A.adj a b
    · by_cases h2 : A.adj b j
      · have h3 : ¬ A.adj j a := fun h => qfree_no_triangle hQF hq h1 h2 h
        have : D.val j a = 0 := le_antisymm (by simpa [OrientedDigraph.adjInd, h3] using D.le_adj j a) (D.nonneg j a)
        rw [this, mul_zero]
      · have : D.val b j = 0 := le_antisymm (by simpa [OrientedDigraph.adjInd, h2] using D.le_adj b j) (D.nonneg b j)
        rw [this, mul_zero, zero_mul]
    · have : D.val a b = 0 := le_antisymm (by simpa [OrientedDigraph.adjInd, h1] using D.le_adj a b) (D.nonneg a b)
      rw [this, zero_mul, zero_mul]
  have hE_eq : ∀ a b : V, D.val a b * E a b =
      D.val a b * (D.gapSum X b - i a + ∑ j : V, D.val j a * D.val j b * X j) := fun a b => by
    have hpt : ∀ j : V, D.val a b * (D.gapInd b j * (1 - D.val j a)) =
        D.val a b * (D.gapInd b j - D.val j a + D.val j a * D.val j b) := fun j => by
      dsimp only [FractionalSub.gapInd]
      by_cases hjb : b = j
      · subst hjb; have h0 : D.val a b * D.val b a = 0 := hD_or a b
        rw [ite_eq_left rfl]; simp only [zero_mul, mul_zero]
        have hlb : D.val b b = 0 := le_antisymm (by simpa [OrientedDigraph.adjInd, A.loopless b] using D.le_adj b b) (D.nonneg b b)
        rw [hlb, mul_zero, add_zero, zero_sub, mul_neg, h0, neg_zero]
      · rw [ite_eq_right hjb]
        have h1 := hD_no_tri a b j
        ring_nf; nlinarith [hD_or a b]
    calc D.val a b * E a b
        = ∑ j : V, D.val a b * (D.gapInd b j * (1 - D.val j a)) * X j := by
          dsimp only [E]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : V, D.val a b * (D.gapInd b j - D.val j a + D.val j a * D.val j b) * X j :=
          Finset.sum_congr rfl fun j _ => by rw [hpt j]
      _ = _ := by
          dsimp only [FractionalSub.gapSum, i, FractionalSub.inSum]
          rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  have htriple : ∑ a : V, ∑ b : V, D.val a b * X a * X b * U a b =
      ∑ a : V, ∑ b : V, D.val a b * X a * X b * ∑ j : V, D.val j a * D.val j b * X j := by
    dsimp only [U]
    have hL : ∑ a : V, ∑ b : V, D.val a b * X a * X b * ∑ j : V, D.val a j * D.val b j * X j =
        ∑ a : V, ∑ b : V, ∑ j : V, D.val a b * D.val a j * D.val b j * (X a * X b * X j) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hR : ∑ a : V, ∑ b : V, D.val a b * X a * X b * ∑ j : V, D.val j a * D.val j b * X j =
        ∑ j : V, ∑ a : V, ∑ b : V, D.val j a * D.val j b * D.val a b * (X j * X a * X b) := by
      calc ∑ a : V, ∑ b : V, D.val a b * X a * X b * ∑ j : V, D.val j a * D.val j b * X j
          = ∑ a : V, ∑ b : V, ∑ j : V, D.val j a * D.val j b * D.val a b * (X j * X a * X b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ a : V, ∑ j : V, ∑ b : V, D.val j a * D.val j b * D.val a b * (X j * X a * X b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hL, hR]
  have hF_id : ∀ b : V, D.gapSum X b = ((q : ℝ) - 2) * o b - d b - m b := fun b => by
    dsimp only [FractionalSub.gapSum, FractionalSub.gapInd, o, i, d, m, FractionalSub.outSum, FractionalSub.inSum]
    calc ∑ j : V, (if b = j then 0 else 1 - D.val b j - D.val j b) * X j
        = ∑ j : V, (X j - (if b = j then X j else 0) - D.val b j * X j - D.val j b * X j) :=
          Finset.sum_congr rfl fun j _ => by
            by_cases h : b = j
            · subst h
              have hlb : D.val b b = 0 := le_antisymm (by simpa [OrientedDigraph.adjInd, A.loopless b] using D.le_adj b b) (D.nonneg b b)
              simp only [↓reduceIte, hlb, zero_mul, sub_self]
            · simp only [h, ↓reduceIte]; ring
      _ = _ := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]; ring
  have h1 : ∑ a : V, ∑ b : V, D.val a b * X a * X b * s a b =
      ∑ j : V, X j * ((d j) ^ 2 + i j * m j) := by
    have hLHS : ∑ a : V, ∑ b : V, D.val a b * X a * X b * s a b =
        ∑ a : V, ∑ b : V, D.val a b * X a * X b * (o a + i a + ((q : ℝ) - 4) * o b - D.gapSum X b) := by
      have hsub : ∑ a : V, ∑ b : V, D.val a b * X a * X b * (s a b -
            (o a + i a + ((q : ℝ) - 4) * o b - D.gapSum X b)) = 0 := by
        calc _ = (∑ a : V, ∑ b : V, D.val a b * X a * X b * U a b) -
              ∑ a : V, ∑ b : V, D.val a b * X a * X b * ∑ j : V, D.val j a * D.val j b * X j := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun b _ => ?_
                have hmul := congrArg (X a * X b * ·) (hE_eq a b); dsimp only [s]
                have hdiff_eq : D.val a b * X a * X b * (o a + ((q : ℝ) - 4) * o b + U a b - E a b -
                      (o a + i a + ((q : ℝ) - 4) * o b - D.gapSum X b)) =
                    (D.val a b * X a * X b * U a b - D.val a b * X a * X b * ∑ j, D.val j a * D.val j b * X j) +
                    (X a * X b * (D.val a b * (D.gapSum X b - i a + ∑ j, D.val j a * D.val j b * X j)) -
                     X a * X b * (D.val a b * E a b)) := by ring
                linarith [hdiff_eq, hmul]
          _ = 0 := sub_eq_zero.mpr htriple
      linarith [show (∑ a : V, ∑ b : V, D.val a b * X a * X b * s a b) -
          (∑ a : V, ∑ b : V, D.val a b * X a * X b * (o a + i a + ((q : ℝ) - 4) * o b - D.gapSum X b)) =
          ∑ a : V, ∑ b : V, D.val a b * X a * X b * (s a b -
            (o a + i a + ((q : ℝ) - 4) * o b - D.gapSum X b)) by
        simp_rw [mul_sub, Finset.sum_sub_distrib]]
    rw [hLHS]
    have hsum_a : ∀ f : V → ℝ, ∑ a : V, ∑ b : V, D.val a b * X a * X b * f a =
        ∑ a : V, X a * o a * f a := fun f =>
      Finset.sum_congr rfl fun a _ => by
        dsimp only [o, FractionalSub.outSum]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
    have hsum_b : ∀ f : V → ℝ, ∑ a : V, ∑ b : V, D.val a b * X a * X b * f b =
        ∑ b : V, X b * i b * f b := fun f => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [i, FractionalSub.inSum]; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hrew : ∑ a : V, ∑ b : V, D.val a b * X a * X b * (o a + i a + ((q : ℝ) - 4) * o b - D.gapSum X b) =
        (∑ a : V, X a * o a * (o a + i a)) +
          ∑ b : V, X b * i b * (((q : ℝ) - 4) * o b - D.gapSum X b) := by
      have : ∀ a b : V, D.val a b * X a * X b * (o a + i a + ((q : ℝ) - 4) * o b - D.gapSum X b) =
          D.val a b * X a * X b * (o a + i a) + D.val a b * X a * X b * (((q : ℝ) - 4) * o b - D.gapSum X b) :=
        fun a b => by ring
      simp_rw [this, Finset.sum_add_distrib, hsum_a, hsum_b]
    rw [hrew, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hF_id j]; dsimp only [d]; ring
  refine ⟨h1, ?_⟩
  have hdiff : ∑ a : V, ∑ b : V, D.val a b * X a * X b * (m a - m b) =
      ∑ j : V, X j * (o j - i j) * m j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1' : ∑ a : V, ∑ b : V, D.val a b * X a * X b * m a = ∑ a : V, X a * o a * m a :=
      Finset.sum_congr rfl fun a _ => by
        dsimp only [o, FractionalSub.outSum]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
    have h2' : ∑ a : V, ∑ b : V, D.val a b * X a * X b * m b = ∑ b : V, X b * i b * m b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [i, FractionalSub.inSum]; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1', h2', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have : ∑ a : V, ∑ b : V, D.val a b * X a * X b * (s a b + m a - m b) =
      (∑ a : V, ∑ b : V, D.val a b * X a * X b * s a b) +
        ∑ a : V, ∑ b : V, D.val a b * X a * X b * (m a - m b) := by
    simp_rw [show ∀ a b, s a b + m a - m b = s a b + (m a - m b) by intro a b; ring,
      mul_add, Finset.sum_add_distrib]
  rw [this, h1, hdiff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 600000 in
/-- **Turn 25 §4 Application (`dag_turn25_trackA.md` `(20)`): `K_4`-Free Paired Law `max(u, v) > 1/8`!**
On a binary `K_4`-free 3-free oriented digraph, NO paired Rayleigh law `(11)` can satisfy
`∀ j, u j ≤ 1/8 ∧ v j ≤ 1/8`! -/
theorem k4_free_paired_law_max_weight_gt_one_eighth
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (hQF : QFree 3 D)
    (hK4 : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (D.adj a b ∨ D.adj b a) → (D.adj a c ∨ D.adj c a) → (D.adj a d ∨ D.adj d a) →
      (D.adj b c ∨ D.adj c b) → (D.adj b d ∨ D.adj d b) → ¬ (D.adj c d ∨ D.adj d c))
    {p p' : V → ℝ} {c b1 b2 : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hp_sum : ∑ i : V, p i = 1) (hp'_sum : ∑ i : V, p' i = 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hb_prod : b1 * b2 = 1 + 3 * c)
    (hrow1 : ∀ i, D.outSum (fun j => p j + b1 * p' j) i + c * p i = 1)
    (hrow2 : ∀ i, D.inSum (fun j => p' j + b2 * p j) i + c * p' i = 1) :
    ∃ j : V, 1 / 8 < p j + b1 * p' j ∨ 1 / 8 < p' j + b2 * p j := by
  -- Helper: prove the result assuming `b2 ≤ b1` (then apply symmetrically to `Dᵀ` when `b1 < b2`!)
  have hmain : ∀ (A : OrientedDigraph V), QFree 3 A →
      (∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (A.adj a b ∨ A.adj b a) → (A.adj a c ∨ A.adj c a) → (A.adj a d ∨ A.adj d a) →
        (A.adj b c ∨ A.adj c b) → (A.adj b d ∨ A.adj d b) → ¬ (A.adj c d ∨ A.adj d c)) →
      ∀ (q1 q2 : V → ℝ) (d1 d2 : ℝ),
        (∀ i, 0 ≤ q1 i) → (∀ i, 0 ≤ q2 i) →
        ∑ i : V, q1 i = 1 → ∑ i : V, q2 i = 1 →
        0 < d1 → 0 < d2 → d2 ≤ d1 → d1 * d2 = 1 + 3 * c →
        (∀ i, A.outSum (fun j => q1 j + d1 * q2 j) i + c * q1 i = 1) →
        (∀ i, A.inSum (fun j => q2 j + d2 * q1 j) i + c * q2 i = 1) →
        ∃ j : V, 1 / 8 < q1 j + d1 * q2 j ∨ 1 / 8 < q2 j + d2 * q1 j := by
    intro A hQA hK4A q1 q2 d1 d2 hq1 hq2 hq1s hq2s hd1 hd2 hord hprod hr1 hr2
    by_contra hcon; push Not at hcon
    -- Helper: on any binary `K_4`-free 3-free graph, `S_A(X) ≤ 0` when `X_j + (1 - o_j) ≤ 1/4` and `o_j ≤ 1`!
    have hS_nonpos : ∀ (G : OrientedDigraph V), QFree 3 G →
        (∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (G.adj a b ∨ G.adj b a) → (G.adj a c ∨ G.adj c a) → (G.adj a d ∨ G.adj d a) →
          (G.adj b c ∨ G.adj c b) → (G.adj b d ∨ G.adj d b) → ¬ (G.adj c d ∨ G.adj d c)) →
        ∀ (X : V → ℝ), (∀ j, 0 ≤ X j) →
          (∀ j, G.outSum X j ≤ 1) →
          (∀ j, X j + (1 - G.outSum X j) ≤ 1 / 4) →
          let o : V → ℝ := G.outSum X
          let i : V → ℝ := G.inSum X
          let d : V → ℝ := fun j => i j - o j
          let m : V → ℝ := fun j => 3 * o j + X j - ∑ k : V, X k
          ∑ j : V, X j * ((d j) ^ 2 + i j * m j) ≤ 0 := by
      intro G hQG hK4G X hX ho_le hcap o i d m
      let Gb : FractionalSub G :=
        ⟨G.adjInd, fun a b => by dsimp only [OrientedDigraph.adjInd]; split_ifs <;> norm_num, fun _ _ => le_rfl⟩
      have ho_eq : Gb.outSum X = o := funext fun a => by
        dsimp only [FractionalSub.outSum, Gb, o]; exact (G.outSum_eq_sum_adjInd X a).symm
      have hi_eq : Gb.inSum X = i := funext fun a => by
        dsimp only [FractionalSub.inSum, Gb, i]; exact (G.inSum_eq_sum_adjInd X a).symm
      have hvar := (joint_two_orientation_arc_variance_laws (q := 3) (by omega) G hQG Gb X).1
      have hvar' : ∑ a : V, ∑ b : V, Gb.val a b * X a * X b *
            (o a + ((3 : ℝ) - 4) * o b + (∑ j, Gb.val a j * Gb.val b j * X j) -
              ∑ j, Gb.gapInd b j * (1 - Gb.val j a) * X j) =
          ∑ j : V, X j * ((i j - o j) ^ 2 + i j * (3 * o j + X j - ∑ k, X k)) := by
        simpa only [ho_eq, hi_eq, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] using hvar
      rw [← hvar']
      refine Finset.sum_nonpos fun a _ => ?_
      have hX_a : 0 ≤ X a := hX a
      have hgap_eq : ∀ b : V, Gb.gapInd b = G.gapInd b := fun b => funext fun k => by
        dsimp only [FractionalSub.gapInd, Gb, OrientedDigraph.gapInd, OrientedDigraph.adjInd]
        by_cases hbk : b = k
        · subst hbk; simp
        · simp only [hbk, ↓reduceIte, OrientedDigraph.mem_gapSet]
          by_cases h1 : G.adj b k
          · simp [h1, G.oriented b k h1]
          · by_cases h2 : G.adj k b <;> simp [Ne.symm hbk, h1, h2]
      have hrow_eq : ∑ b : V, Gb.val a b * X a * X b *
            (o a + ((3 : ℝ) - 4) * o b + (∑ j, Gb.val a j * Gb.val b j * X j) -
              ∑ j, Gb.gapInd b j * (1 - Gb.val j a) * X j) =
          X a * ∑ b ∈ G.out a, X b * (o a - o b + (∑ j ∈ G.out a ∩ G.out b, X j) -
            ∑ j ∈ G.gapSet b \ G.inn a, X j) := by
        rw [Finset.mul_sum]
        calc _ = ∑ b : V, if G.adj a b then X a * (X b * (o a - o b +
                (∑ j ∈ G.out a ∩ G.out b, X j) - ∑ j ∈ G.gapSet b \ G.inn a, X j)) else 0 :=
              Finset.sum_congr rfl fun b _ => by
                dsimp only [Gb, OrientedDigraph.adjInd]
                by_cases hab : G.adj a b
                · simp only [hab, ↓reduceIte, one_mul]
                  have hU : ∑ j : V, (if G.adj a j then (1 : ℝ) else 0) *
                      (if G.adj b j then (1 : ℝ) else 0) * X j = ∑ j ∈ G.out a ∩ G.out b, X j := by
                    rw [show G.out a ∩ G.out b = Finset.univ.filter (fun j => G.adj a j ∧ G.adj b j)
                      by ext j; simp, Finset.sum_filter]
                    exact Finset.sum_congr rfl fun j _ => by
                      by_cases h1 : G.adj a j <;> by_cases h2 : G.adj b j <;> simp [h1, h2]
                  have hE : ∑ j : V, Gb.gapInd b j * (1 - (if G.adj j a then (1 : ℝ) else 0)) * X j =
                      ∑ j ∈ G.gapSet b \ G.inn a, X j := by
                    simp_rw [hgap_eq]
                    rw [show G.gapSet b \ G.inn a = Finset.univ.filter (fun j => j ∈ G.gapSet b ∧ ¬ G.adj j a)
                      by ext j; simp, Finset.sum_filter]
                    exact Finset.sum_congr rfl fun j _ => by
                      dsimp only [OrientedDigraph.gapInd]
                      by_cases h1 : j ∈ G.gapSet b <;> by_cases h2 : G.adj j a <;> simp [h1, h2]
                  rw [hU, hE]; ring
                · simp [hab]
          _ = _ := by rw [← Finset.sum_filter]; rfl
      rw [hrow_eq]
      refine mul_nonpos_of_nonneg_of_nonpos hX_a ?_
      set Oa := G.out a
      set Ea : ℝ := ∑ b ∈ Oa, ∑ j ∈ Oa, if G.adj b j then X b * X j else 0
      have hEa_le : Ea ≤ (o a) ^ 2 / 4 := by
        have := triangle_free_edge_le_sq_div_four G.adj G.loopless G.oriented Oa
          (fun x hx y hy z hz hxy hyz => by
            have hx' : G.adj a x := OrientedDigraph.mem_out_mp hx
            have hy' : G.adj a y := OrientedDigraph.mem_out_mp hy
            have hz' : G.adj a z := OrientedDigraph.mem_out_mp hz
            have hax : a ≠ x := fun h => G.loopless a (h ▸ hx')
            have hay : a ≠ y := fun h => G.loopless a (h ▸ hy')
            have haz : a ≠ z := fun h => G.loopless a (h ▸ hz')
            have hxy_ne : x ≠ y := fun h => G.loopless x (h ▸ hxy)
            have hyz_ne : y ≠ z := fun h => G.loopless y (h ▸ hyz)
            have hxz_ne : x ≠ z := fun h => G.oriented x y hxy (h ▸ hyz)
            exact hK4G a y x z hay hax haz hxy_ne.symm hyz_ne hxz_ne
              (Or.inl hy') (Or.inl hx') (Or.inl hz') (Or.inr hxy) (Or.inl hyz))
          X (fun _ _ => hX _)
        exact this
      -- Apply `(20)`: `∑_{b ∈ O_a} X_b s_{ab} ≤ ∑_{b ∈ O_a} X_b^2 + 3 E_a - ∑_{b ∈ O_a} X_b o_b`
      have hsum_U : ∑ b ∈ Oa, X b * ∑ j ∈ Oa ∩ G.out b, X j = Ea :=
        Finset.sum_congr rfl fun b _ => by
          rw [show Oa ∩ G.out b = Oa.filter (G.adj b) by ext j; simp, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hsum_sq : ∑ b ∈ Oa, X b * o a = (o a) ^ 2 := by
        rw [← Finset.sum_mul]; dsimp only [o, OrientedDigraph.outSum]; rw [sq]
      have hsum_E_ge : (∑ b ∈ Oa, X b * ∑ j ∈ G.gapSet b \ G.inn a, X j) ≥
          (o a) ^ 2 - (∑ b ∈ Oa, (X b) ^ 2) - 2 * Ea := by
        have hsub : ∀ b ∈ Oa, Oa.filter (fun j => j ∈ G.gapSet b) ⊆ G.gapSet b \ G.inn a :=
          fun b _ j hj => by
            have ⟨hjO, hjb⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_sdiff.mpr ⟨hjb, fun hja =>
              qfree_no_triangle hQG le_rfl (OrientedDigraph.mem_out_mp hjO)
                (OrientedDigraph.mem_inn_mp hja) (by
                  -- Wait: `a → j → a` is a digon!
                  exact absurd (OrientedDigraph.mem_inn_mp hja) (G.oriented a j (OrientedDigraph.mem_out_mp hjO)))⟩
        have h1 : ∑ b ∈ Oa, X b * ∑ j ∈ G.gapSet b \ G.inn a, X j ≥
            ∑ b ∈ Oa, ∑ j ∈ Oa, if j ∈ G.gapSet b then X b * X j else 0 := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (hsub b hb) fun _ _ _ => mul_nonneg (hX _) (hX _)
        have hpart : ∑ b ∈ Oa, ∑ j ∈ Oa, (if j ∈ G.gapSet b then X b * X j else 0) =
            (o a) ^ 2 - (∑ b ∈ Oa, (X b) ^ 2) - 2 * Ea := by
          have hAsym : Ea = ∑ b ∈ Oa, ∑ j ∈ Oa, if G.adj j b then X b * X j else 0 := by
            dsimp only [Ea]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          have hsq : (o a) ^ 2 = ∑ b ∈ Oa, ∑ j ∈ Oa, X b * X j := by
            dsimp only [o, OrientedDigraph.outSum]; rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
          have hd : ∑ b ∈ Oa, (X b) ^ 2 = ∑ b ∈ Oa, ∑ j ∈ Oa, if b = j then X b * X j else 0 :=
            Finset.sum_congr rfl fun b hb => by rw [Finset.sum_ite_eq, ite_eq_left hb, sq]
          linarith [show ∑ b ∈ Oa, ∑ j ∈ Oa, X b * X j =
              (∑ b ∈ Oa, ∑ j ∈ Oa, if b = j then X b * X j else 0) +
              (∑ b ∈ Oa, ∑ j ∈ Oa, if G.adj b j then X b * X j else 0) +
              (∑ b ∈ Oa, ∑ j ∈ Oa, if G.adj j b then X b * X j else 0) +
              (∑ b ∈ Oa, ∑ j ∈ Oa, if j ∈ G.gapSet b then X b * X j else 0) by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hbj : b = j
            · subst hbj; simp [G.loopless, G.not_mem_gapSet_self]
            · by_cases h1 : G.adj b j
              · simp [hbj, h1, G.oriented b j h1, show j ∉ G.gapSet b from fun h => (OrientedDigraph.mem_gapSet_mp h).2.1 h1]
              · by_cases h2 : G.adj j b
                · simp [hbj, h1, h2, show j ∉ G.gapSet b from fun h => (OrientedDigraph.mem_gapSet_mp h).2.2 h2]
                · simp [hbj, h1, h2, OrientedDigraph.mem_gapSet_mpr ⟨Ne.symm hbj, h1, h2⟩]]
        linarith
      have hLHS_le : ∑ b ∈ Oa, X b * (o a - o b + (∑ j ∈ Oa ∩ G.out b, X j) -
          ∑ j ∈ G.gapSet b \ G.inn a, X j) ≤
          (∑ b ∈ Oa, X b * (X b + (1 - o b) - 1)) + 3 * Ea := by
        have hsq_eq : ∑ b ∈ Oa, (X b) ^ 2 = ∑ b ∈ Oa, X b * X b :=
          Finset.sum_congr rfl fun b _ => by ring
        have h1 : ∑ b ∈ Oa, X b * (X b + (1 - o b) - 1) =
            (∑ b ∈ Oa, X b * X b) - ∑ b ∈ Oa, X b * o b := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
        have hL_eq : ∑ b ∈ Oa, X b * (o a - o b + (∑ j ∈ Oa ∩ G.out b, X j) -
            ∑ j ∈ G.gapSet b \ G.inn a, X j) =
            (∑ b ∈ Oa, X b * o a) - (∑ b ∈ Oa, X b * o b) +
            (∑ b ∈ Oa, X b * ∑ j ∈ Oa ∩ G.out b, X j) -
            ∑ b ∈ Oa, X b * ∑ j ∈ G.gapSet b \ G.inn a, X j := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [h1, hL_eq]; linarith [hsum_U, hsum_sq, hsum_E_ge, hsq_eq]
      have hcap_sum : ∑ b ∈ Oa, X b * (X b + (1 - o b) - 1) ≤ -(3 / 4) * o a := by
        calc _ ≤ ∑ b ∈ Oa, X b * (-(3 / 4)) :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (by linarith [hcap b]) (hX b)
          _ = -(3 / 4) * o a := by rw [← Finset.sum_mul]; dsimp only [o, OrientedDigraph.outSum]; ring
      have ho_nn : 0 ≤ o a := Finset.sum_nonneg fun _ _ => hX _
      nlinarith [ho_le a, ho_nn, hEa_le, hLHS_le, hcap_sum]
    -- Apply `hS_nonpos` to both `A` (at `X = q1 + d1 q2`) and `Aᵀ` (at `Y = d1/t * (q2 + d2 q1)`)!
    set t : ℝ := Real.sqrt (1 + 3 * c)
    have ht_gt1 : 1 < t := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have ht_lt2 : t < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have ht_sq : t ^ 2 = 1 + 3 * c := Real.sq_sqrt (by linarith)
    set k : ℝ := d1 / t
    have hk_ge1 : 1 ≤ k := by
      rw [one_le_div (by linarith)]; nlinarith [hprod, hord, ht_sq]
    have hd2_eq : d2 = t / k := by
      have hk_ne : k ≠ 0 := by linarith
      dsimp only [k]; field_simp [show t ≠ 0 by linarith, hd1.ne']; linarith
    set K : ℝ := 1 + k
    set ℓ : ℝ := k - 1
    set e : ℝ := 2 - t
    set g : ℝ := 1 + t
    set f : ℝ := (t - 1) / 3
    let P : V → ℝ := q1
    let Q : V → ℝ := fun j => k * q2 j
    let X : V → ℝ := fun j => P j + t * Q j
    let Y : V → ℝ := fun j => Q j + t * P j
    let H : V → ℝ := fun j => Q j - P j
    let a : V → ℝ := fun j => P j + Q j
    have hX_eq : ∀ j, X j = q1 j + d1 * q2 j := fun j => by
      dsimp only [X, P, Q, k]; field_simp [show t ≠ 0 by linarith]
    have hY_eq : ∀ j, Y j = k * (q2 j + d2 * q1 j) := fun j => by
      dsimp only [Y, P, Q]; rw [hd2_eq]; field_simp [show k ≠ 0 by linarith]
    have ho : ∀ j, A.outSum X j = 1 - c * P j := fun j => by
      have := hr1 j; simp_rw [← hX_eq] at this; linarith
    have ho' : ∀ j, A.inSum Y j = k - c * Q j := fun j => by
      have := congrArg (k * ·) (hr2 j)
      have hin : A.inSum Y j = k * A.inSum (fun u => q2 u + d2 * q1 u) j := by
        dsimp only [OrientedDigraph.inSum]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [hY_eq u]
      dsimp only [Q]; linarith
    have hX_sum : ∑ j : V, X j = 1 + t * k := by
      dsimp only [X, P, Q]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1s, hq2s]; ring
    have hY_sum : ∑ j : V, Y j = k + t := by
      dsimp only [Y, P, Q]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1s, hq2s]; ring
    have hS1_le : ∑ j : V, X j * ((A.inSum X j - A.outSum X j) ^ 2 +
        A.inSum X j * (3 * A.outSum X j + X j - ∑ u : V, X u)) ≤ 0 :=
      hS_nonpos A hQA hK4A X
        (fun j => by rw [hX_eq]; exact add_nonneg (hq1 j) (mul_nonneg hd1.le (hq2 j)))
        (fun j => by rw [ho]; nlinarith [hq1 j, hc0])
        (fun j => by
          have hc := (hcon j).1
          rw [ho, hX_eq]; dsimp only [P] at *
          have hq1_le : q1 j ≤ 1 / 8 := by nlinarith [hq2 j, hd1]
          nlinarith [hc, hc1, hq1 j, hq1_le])
    let AT : OrientedDigraph V := ⟨fun u v => A.adj v u, fun u v => A.decAdj v u, A.loopless, fun u v h1 h2 => A.oriented v u h1 h2⟩
    have hQAT : QFree 3 AT := by
      have hwalk : ∀ (k : ℕ) (u v : V), AT.WalkLen k u v → A.WalkLen k v u := fun k u v hw => by
        induction hw with
        | zero x => exact OrientedDigraph.WalkLen.zero x
        | step h _ ih => exact A.walkLen_step_right ih h
      exact fun k hk1 hk3 u hw => hQA k hk1 hk3 u (hwalk k u u hw)
    have hK4AT : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (AT.adj a b ∨ AT.adj b a) → (AT.adj a c ∨ AT.adj c a) → (AT.adj a d ∨ AT.adj d a) →
        (AT.adj b c ∨ AT.adj c b) → (AT.adj b d ∨ AT.adj d b) → ¬ (AT.adj c d ∨ AT.adj d c) :=
      fun a b c d h1 h2 h3 h4 h5 h6 e1 e2 e3 e4 e5 e6 =>
        hK4A a b c d h1 h2 h3 h4 h5 h6 e1.symm e2.symm e3.symm e4.symm e5.symm e6.symm
    have hS2_le : ∑ j : V, (q2 j + d2 * q1 j) * ((A.outSum (fun u => q2 u + d2 * q1 u) j - A.inSum (fun u => q2 u + d2 * q1 u) j) ^ 2 +
        A.outSum (fun u => q2 u + d2 * q1 u) j * (3 * A.inSum (fun u => q2 u + d2 * q1 u) j + (q2 j + d2 * q1 j) - ∑ u : V, (q2 u + d2 * q1 u))) ≤ 0 :=
      hS_nonpos AT hQAT hK4AT (fun u => q2 u + d2 * q1 u)
        (fun j => add_nonneg (hq2 j) (mul_nonneg hd2.le (hq1 j)))
        (fun j => by have := hr2 j; change A.inSum _ j ≤ 1; nlinarith [hq2 j, hc0])
        (fun j => by
          have := hr2 j
          have hc := (hcon j).2
          have hq2_le : q2 j ≤ 1 / 8 := by nlinarith [hq1 j, hd2]
          change (q2 j + d2 * q1 j) + (1 - A.inSum _ j) ≤ 1 / 4
          nlinarith [hc, hc1, hq2 j, hq2_le])
    -- Scale `hS2_le` by `k^3 > 0`: gives `4 (S_A(X) + S_{AT}(Y)) ≤ 0`!
    have hS2_scaled : ∑ j : V, Y j * ((A.outSum Y j - A.inSum Y j) ^ 2 +
        A.outSum Y j * (3 * A.inSum Y j + Y j - ∑ u : V, Y u)) ≤ 0 := by
      have heq : ∑ j : V, Y j * ((A.outSum Y j - A.inSum Y j) ^ 2 +
            A.outSum Y j * (3 * A.inSum Y j + Y j - ∑ u : V, Y u)) =
          k ^ 3 * ∑ j : V, (q2 j + d2 * q1 j) * ((A.outSum (fun u => q2 u + d2 * q1 u) j - A.inSum (fun u => q2 u + d2 * q1 u) j) ^ 2 +
            A.outSum (fun u => q2 u + d2 * q1 u) j * (3 * A.inSum (fun u => q2 u + d2 * q1 u) j + (q2 j + d2 * q1 j) - ∑ u : V, (q2 u + d2 * q1 u))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        have ho_s : A.outSum Y j = k * A.outSum (fun u => q2 u + d2 * q1 u) j := by
          dsimp only [OrientedDigraph.outSum]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by rw [hY_eq u]
        have hi_s : A.inSum Y j = k * A.inSum (fun u => q2 u + d2 * q1 u) j := by
          dsimp only [OrientedDigraph.inSum]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by rw [hY_eq u]
        have hs_s : ∑ u : V, Y u = k * ∑ u : V, (q2 u + d2 * q1 u) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => hY_eq u
        rw [hY_eq j, ho_s, hi_s, hs_s]; ring
      rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hS2_le
    -- Cross-tests give `c ∑ a H = K ℓ`, and Cauchy gives `K ℓ^2 ≤ c^2 ∑ a H^2`!
    have haH : c * ∑ j : V, a j * H j = K * ℓ := by
      have h1 : ∑ j : V, q1 j * A.outSum X j = 1 - c * ∑ j : V, (q1 j) ^ 2 := by
        have hL : ∑ j : V, q1 j * A.outSum X j = ∑ j : V, (q1 j - c * (q1 j) ^ 2) :=
          Finset.sum_congr rfl fun j _ => by rw [ho j]; dsimp only [P]; ring
        rw [hL, Finset.sum_sub_distrib, hq1s, ← Finset.mul_sum]
      have h2 : ∑ j : V, q2 j * A.inSum (fun u => q2 u + d2 * q1 u) j = 1 - c * ∑ j : V, (q2 j) ^ 2 := by
        have hsum_eq : ∑ j : V, q2 j * (A.inSum (fun u => q2 u + d2 * q1 u) j + c * q2 j) = ∑ j : V, q2 j * 1 :=
          Finset.sum_congr rfl fun j _ => congrArg (q2 j * ·) (hr2 j)
        have hL : ∑ j : V, q2 j * (A.inSum (fun u => q2 u + d2 * q1 u) j + c * q2 j) =
            (∑ j : V, q2 j * A.inSum (fun u => q2 u + d2 * q1 u) j) + c * ∑ j : V, (q2 j) ^ 2 := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        have hR : ∑ j : V, q2 j * 1 = 1 := by simp_rw [mul_one]; exact hq2s
        linarith
      have hcr1 : ∑ j : V, q2 j * A.outSum X j = 1 - c * ∑ j : V, q2 j * q1 j := by
        have hL : ∑ j : V, q2 j * A.outSum X j = ∑ j : V, (q2 j - c * (q2 j * q1 j)) :=
          Finset.sum_congr rfl fun j _ => by rw [ho j]; dsimp only [P]; ring
        rw [hL, Finset.sum_sub_distrib, hq2s, ← Finset.mul_sum]
      have hcr2 : ∑ j : V, q1 j * A.inSum (fun u => q2 u + d2 * q1 u) j = 1 - c * ∑ j : V, q1 j * q2 j := by
        have hsum_eq : ∑ j : V, q1 j * (A.inSum (fun u => q2 u + d2 * q1 u) j + c * q2 j) = ∑ j : V, q1 j * 1 :=
          Finset.sum_congr rfl fun j _ => congrArg (q1 j * ·) (hr2 j)
        have hL : ∑ j : V, q1 j * (A.inSum (fun u => q2 u + d2 * q1 u) j + c * q2 j) =
            (∑ j : V, q1 j * A.inSum (fun u => q2 u + d2 * q1 u) j) + c * ∑ j : V, q1 j * q2 j := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        have hR : ∑ j : V, q1 j * 1 = 1 := by simp_rw [mul_one]; exact hq1s
        linarith
      have hsw1 : ∑ j : V, q2 j * A.outSum X j =
          (∑ j : V, q2 j * A.outSum q1 j) + d1 * ∑ j : V, q2 j * A.outSum q2 j := by
        have hlin : ∀ j, A.outSum X j = A.outSum q1 j + d1 * A.outSum q2 j := fun j => by
          dsimp only [OrientedDigraph.outSum]
          calc ∑ u ∈ A.out j, X u = ∑ u ∈ A.out j, (q1 u + d1 * q2 u) :=
                Finset.sum_congr rfl fun u _ => hX_eq u
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        calc _ = ∑ j : V, (q2 j * A.outSum q1 j + d1 * (q2 j * A.outSum q2 j)) :=
              Finset.sum_congr rfl fun j _ => by rw [hlin j]; ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsw2 : ∑ j : V, q1 j * A.inSum (fun u => q2 u + d2 * q1 u) j =
          (∑ j : V, q2 j * A.outSum q1 j) + d2 * ∑ j : V, q1 j * A.outSum q1 j := by
        have hlin : ∀ j, A.inSum (fun u => q2 u + d2 * q1 u) j = A.inSum q2 j + d2 * A.inSum q1 j := fun j => by
          dsimp only [OrientedDigraph.inSum]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        calc _ = ∑ j : V, (q1 j * A.inSum q2 j + d2 * (q1 j * A.inSum q1 j)) :=
              Finset.sum_congr rfl fun j _ => by rw [hlin j]; ring
          _ = (∑ j : V, q1 j * A.inSum q2 j) + d2 * ∑ j : V, q1 j * A.inSum q1 j := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = _ := congrArg₂ (· + ·) (A.sum_mul_outSum_eq_sum_mul_inSum q1 q2).symm
              (congrArg (d2 * ·) (A.sum_mul_outSum_eq_sum_mul_inSum q1 q1).symm)
      have hrel : d1 * ∑ j : V, q2 j * A.outSum q2 j = d2 * ∑ j : V, q1 j * A.outSum q1 j := by
        have hcomm : ∑ j : V, q2 j * q1 j = ∑ j : V, q1 j * q2 j :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hcr_eq : ∑ j : V, q2 j * A.outSum X j = ∑ j : V, q1 j * A.inSum (fun u => q2 u + d2 * q1 u) j := by
          rw [hcr1, hcr2, hcomm]
        linarith [hcr_eq, hsw1, hsw2]
      have hd1_exp : ∑ j : V, q1 j * A.outSum X j =
          (∑ j : V, q1 j * A.outSum q1 j) + d1 * ∑ j : V, q1 j * A.outSum q2 j := by
        have hlin : ∀ j, A.outSum X j = A.outSum q1 j + d1 * A.outSum q2 j := fun j => by
          dsimp only [OrientedDigraph.outSum]
          calc ∑ u ∈ A.out j, X u = ∑ u ∈ A.out j, (q1 u + d1 * q2 u) :=
                Finset.sum_congr rfl fun u _ => hX_eq u
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        calc _ = ∑ j : V, (q1 j * A.outSum q1 j + d1 * (q1 j * A.outSum q2 j)) :=
              Finset.sum_congr rfl fun j _ => by rw [hlin j]; ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hd2_exp : ∑ j : V, q2 j * A.inSum (fun u => q2 u + d2 * q1 u) j =
          (∑ j : V, q2 j * A.outSum q2 j) + d2 * ∑ j : V, q1 j * A.outSum q2 j := by
        have hlin : ∀ j, A.inSum (fun u => q2 u + d2 * q1 u) j = A.inSum q2 j + d2 * A.inSum q1 j := fun j => by
          dsimp only [OrientedDigraph.inSum]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        calc _ = ∑ j : V, (q2 j * A.inSum q2 j + d2 * (q2 j * A.inSum q1 j)) :=
              Finset.sum_congr rfl fun j _ => by rw [hlin j]; ring
          _ = (∑ j : V, q2 j * A.inSum q2 j) + d2 * ∑ j : V, q2 j * A.inSum q1 j := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = _ := congrArg₂ (· + ·) (A.sum_mul_outSum_eq_sum_mul_inSum q2 q2).symm
              (congrArg (d2 * ·) (A.sum_mul_outSum_eq_sum_mul_inSum q2 q1).symm)
      have hbal : d2 * (1 - c * ∑ j : V, (q1 j) ^ 2) = d1 * (1 - c * ∑ j : V, (q2 j) ^ 2) := by
        rw [← h1, ← h2, hd1_exp, hd2_exp]; linarith [hrel]
      have hbal_k : k ^ 2 * (1 - c * ∑ j : V, (q2 j) ^ 2) = 1 - c * ∑ j : V, (q1 j) ^ 2 := by
        rw [hd2_eq] at hbal
        have := congrArg (k * ·) hbal
        dsimp only [k] at this ⊢
        field_simp [show t ≠ 0 by linarith, hd1.ne'] at this ⊢; linarith
      have haH_eq : ∑ j : V, a j * H j = k ^ 2 * (∑ j : V, (q2 j) ^ 2) - ∑ j : V, (q1 j) ^ 2 := by
        dsimp only [a, H, P, Q]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [haH_eq]; dsimp only [K, ℓ]; linarith
    have ha_sum : ∑ j : V, a j = K := by
      dsimp only [a, P, Q, K]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq1s, hq2s]; ring
    have ha_nn : ∀ j, 0 ≤ a j := fun j => add_nonneg (hq1 j) (mul_nonneg (by linarith) (hq2 j))
    have hcauchy : K * ℓ ^ 2 ≤ c ^ 2 * ∑ j : V, a j * (H j) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => Real.sqrt (a j)) (fun j => Real.sqrt (a j) * H j)
      have h1 : ∑ j : V, Real.sqrt (a j) * (Real.sqrt (a j) * H j) = ∑ j : V, a j * H j :=
        Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← sq, Real.sq_sqrt (ha_nn j)]
      have h2 : ∑ j : V, (Real.sqrt (a j)) ^ 2 = K := by
        rw [← ha_sum]; exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (ha_nn j)
      have h3 : ∑ j : V, (Real.sqrt (a j) * H j) ^ 2 = ∑ j : V, a j * (H j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (ha_nn j)]
      rw [h1, h2, h3] at hcs
      have hK_pos : 0 < K := by dsimp only [K]; linarith
      have hsq : c ^ 2 * (∑ j : V, a j * H j) ^ 2 = (K * ℓ) ^ 2 := by
        rw [← mul_pow, haH]
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
      rw [hsq] at hmul
      have : K * (K * ℓ ^ 2) ≤ K * (c ^ 2 * ∑ j : V, a j * (H j) ^ 2) := by
        calc K * (K * ℓ ^ 2) = (K * ℓ) ^ 2 := by ring
          _ ≤ c ^ 2 * (K * ∑ j : V, a j * (H j) ^ 2) := hmul
          _ = K * (c ^ 2 * ∑ j : V, a j * (H j) ^ 2) := by ring
      exact le_of_mul_le_mul_left this hK_pos
    -- Turn 25 `(18)–(19)` exact strict positivity: `4 (S_A(X) + S_{AT}(Y)) > 0`!
    let m : V → ℝ := fun j => 3 * A.outSum X j + X j - ∑ u : V, X u
    let m' : V → ℝ := fun j => 3 * A.inSum Y j + Y j - ∑ u : V, Y u
    have hm_eq : ∀ j, m j = e * (1 + g * P j) + t * (H j - ℓ) := fun j => by
      have hc_eq : c = (t ^ 2 - 1) / 3 := by linarith [ht_sq]
      change 3 * A.outSum X j + X j - ∑ u : V, X u = (2 - t) * (1 + (1 + t) * P j) + t * (Q j - P j - (k - 1))
      rw [ho j, hX_sum, hc_eq]; change 3 * (1 - (t ^ 2 - 1) / 3 * P j) + (P j + t * Q j) - (1 + t * k) = _; ring
    have hm'_eq : ∀ j, m' j = e * (k + g * Q j) - t * (H j - ℓ) := fun j => by
      have hc_eq : c = (t ^ 2 - 1) / 3 := by linarith [ht_sq]
      change 3 * A.inSum Y j + Y j - ∑ u : V, Y u = (2 - t) * (k + (1 + t) * Q j) - t * (Q j - P j - (k - 1))
      rw [ho' j, hY_sum, hc_eq]; change 3 * (k - (t ^ 2 - 1) / 3 * Q j) + (Q j + t * P j) - (k + t) = _; ring
    have h4o_m : ∀ j, 4 * A.outSum X j - m j = t * (K - a j) + e * (1 + f * P j) := fun j => by
      have hc_eq : c = (t ^ 2 - 1) / 3 := by linarith [ht_sq]
      dsimp only [m, f, K, a, e, H, ℓ, X, P, Q]; rw [ho j, hX_sum, hc_eq]; dsimp only [P]; ring
    have h4o'_m' : ∀ j, 4 * A.inSum Y j - m' j = t * (K - a j) + e * (k + f * Q j) := fun j => by
      have hc_eq : c = (t ^ 2 - 1) / 3 := by linarith [ht_sq]
      dsimp only [m', f, K, a, e, H, ℓ, Y, P, Q]; rw [ho' j, hY_sum, hc_eq]; dsimp only [Q]; ring
    have hterm1 : 0 ≤ ∑ j : V, (K - a j) * (X j * m j + Y j * m' j) := by
      have hKa_nn : ∀ j, 0 ≤ K - a j := fun j => by
        have hk0 : 0 ≤ k * q2 j := mul_nonneg (by linarith [hk_ge1]) (hq2 j)
        have ha_le : a j ≤ X j := by
          change q1 j + k * q2 j ≤ q1 j + t * (k * q2 j)
          linarith [mul_le_mul_of_nonneg_right ht_gt1.le hk0]
        have hX_le : X j ≤ 1 / 8 := by rw [hX_eq]; exact (hcon j).1
        dsimp only [K]; linarith
      have hXm : ∀ j, X j * m j + Y j * m' j =
          e * (X j * (1 + g * P j) + Y j * (k + g * Q j)) + t * (t - 1) * H j * (H j - ℓ) := fun j => by
        rw [hm_eq j, hm'_eq j]; dsimp only [X, Y, H]; ring
      have hH_sum : ∑ j : V, (K - a j) * (H j * (H j - ℓ)) =
          (∑ j : V, (K - a j) * (H j) ^ 2) + K * ℓ ^ 2 * (1 / c - 1) := by
        have hsH : ∑ j : V, H j = ℓ := by
          dsimp only [H, P, Q, ℓ]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq1s, hq2s]; ring
        have : ∑ j : V, (K - a j) * (H j * (H j - ℓ)) =
            (∑ j : V, (K - a j) * (H j) ^ 2) - ℓ * (K * ∑ j : V, H j - ∑ j : V, a j * H j) := by
          rw [Finset.mul_sum (s := Finset.univ) (a := K), ← Finset.sum_sub_distrib,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hsH, show ∑ j : V, a j * H j = K * ℓ / c by
          exact (eq_div_iff hc0.ne').mpr (by linarith [haH])]
        field_simp [hc0.ne']; ring
      have hsplit1 : ∑ j : V, (K - a j) * (X j * m j + Y j * m' j) =
          (∑ j : V, (K - a j) * (e * (X j * (1 + g * P j) + Y j * (k + g * Q j)))) +
          ∑ j : V, (K - a j) * (t * (t - 1) * H j * (H j - ℓ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hXm j]; ring
      rw [hsplit1]
      have hP_nn : ∀ j, 0 ≤ P j := hq1
      have hQ_nn : ∀ j, 0 ≤ Q j := fun j => mul_nonneg (by linarith [hk_ge1]) (hq2 j)
      have hX_nn' : ∀ j, 0 ≤ X j := fun j => add_nonneg (hP_nn j) (mul_nonneg (by linarith [ht_gt1]) (hQ_nn j))
      have hY_nn' : ∀ j, 0 ≤ Y j := fun j => add_nonneg (hQ_nn j) (mul_nonneg (by linarith [ht_gt1]) (hP_nn j))
      have he_nn : 0 ≤ e := by dsimp only [e]; linarith
      have hg_nn : 0 ≤ g := by dsimp only [g]; linarith
      refine add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hKa_nn j) (mul_nonneg he_nn
        (add_nonneg (mul_nonneg (hX_nn' j) (add_nonneg (by norm_num) (mul_nonneg hg_nn (hP_nn j))))
                    (mul_nonneg (hY_nn' j) (add_nonneg (by linarith [hk_ge1]) (mul_nonneg hg_nn (hQ_nn j))))))) ?_
      have : ∑ j : V, (K - a j) * (t * (t - 1) * H j * (H j - ℓ)) =
          t * (t - 1) * ∑ j : V, (K - a j) * (H j * (H j - ℓ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hH_sum]
      exact mul_nonneg (by nlinarith) (add_nonneg
        (Finset.sum_nonneg fun j _ => mul_nonneg (hKa_nn j) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by dsimp only [K]; linarith) (sq_nonneg _))
          (by rw [sub_nonneg, le_div_iff₀ hc0]; linarith)))
    have hJf_pos : 0 < ∑ j : V, (X j * (1 + f * P j) * m j + Y j * (k + f * Q j) * m' j) := by
      have h19 : ∑ j : V, (X j * (1 + f * P j) * m j + Y j * (k + f * Q j) * m' j) =
          e * (∑ j : V, (X j * (1 + f * P j) * (1 + g * P j) + Y j * (k + f * Q j) * (k + g * Q j))) +
          t * (K * (t - 1) / 2 * (∑ j : V, (H j) ^ 2) - f * (∑ j : V, a j * (H j) ^ 2) +
            K * (1 + (f - (t + 1) / 2) / c) * ℓ ^ 2) := by
        have hdiff : ∀ j, X j * (1 + f * P j) - Y j * (k + f * Q j) = (t - 1 - f * a j) * H j - ℓ * Y j := fun j => by
          dsimp only [X, Y, a, H, ℓ]; ring
        have h2Y : ∀ j, 2 * Y j = (1 + t) * a j - (t - 1) * H j := fun j => by
          dsimp only [Y, a, H]; ring
        have hsH : ∑ j : V, H j = ℓ := by
          dsimp only [H, P, Q, ℓ]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq1s, hq2s]; ring
        have hpt : ∑ j : V, (X j * (1 + f * P j) - Y j * (k + f * Q j)) * (H j - ℓ) =
            K * (t - 1) / 2 * (∑ j : V, (H j) ^ 2) - f * (∑ j : V, a j * (H j) ^ 2) +
            K * (1 + (f - (t + 1) / 2) / c) * ℓ ^ 2 := by
          have hlin : ∀ j, (X j * (1 + f * P j) - Y j * (k + f * Q j)) * (H j - ℓ) =
              K * (t - 1) / 2 * (H j) ^ 2 - f * (a j * (H j) ^ 2) +
              (f - (t + 1) / 2) * ℓ * (a j * H j) +
              (t + 1) / 2 * ℓ ^ 2 * a j -
              K * (t - 1) / 2 * ℓ * H j := fun j => by
            rw [hdiff j]; dsimp only [X, Y, a, H, ℓ, K, f]; ring
          have hs_eq : ∑ j : V, (X j * (1 + f * P j) - Y j * (k + f * Q j)) * (H j - ℓ) =
              K * (t - 1) / 2 * (∑ j : V, (H j) ^ 2) - f * (∑ j : V, a j * (H j) ^ 2) +
              (f - (t + 1) / 2) * ℓ * (∑ j : V, a j * H j) +
              (t + 1) / 2 * ℓ ^ 2 * (∑ j : V, a j) -
              K * (t - 1) / 2 * ℓ * (∑ j : V, H j) := by
            simp_rw [hlin]
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hs_eq, hsH, ha_sum, show ∑ j : V, a j * H j = K * ℓ / c by
            exact (eq_div_iff hc0.ne').mpr (by linarith [haH])]
          dsimp only [K, ℓ]; field_simp [hc0.ne']; ring
        have hsplit : ∑ j : V, (X j * (1 + f * P j) * m j + Y j * (k + f * Q j) * m' j) =
            e * (∑ j : V, (X j * (1 + f * P j) * (1 + g * P j) + Y j * (k + f * Q j) * (k + g * Q j))) +
            t * ∑ j : V, (X j * (1 + f * P j) - Y j * (k + f * Q j)) * (H j - ℓ) := by
          simp_rw [hm_eq, hm'_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, hpt]
      rw [h19]
      have hfirst_pos : 0 < e * ∑ j : V, (X j * (1 + f * P j) * (1 + g * P j) + Y j * (k + f * Q j) * (k + g * Q j)) := by
        have hP_nn : ∀ j, 0 ≤ P j := hq1
        have hQ_nn : ∀ j, 0 ≤ Q j := fun j => mul_nonneg (by linarith [hk_ge1]) (hq2 j)
        have hX_nn' : ∀ j, 0 ≤ X j := fun j => add_nonneg (hP_nn j) (mul_nonneg (by linarith [ht_gt1]) (hQ_nn j))
        have hY_nn' : ∀ j, 0 ≤ Y j := fun j => add_nonneg (hQ_nn j) (mul_nonneg (by linarith [ht_gt1]) (hP_nn j))
        have hf_nn : 0 ≤ f := by dsimp only [f]; linarith
        have hg_nn : 0 ≤ g := by dsimp only [g]; linarith
        refine mul_pos (by dsimp only [e]; linarith) ?_
        obtain ⟨j0, hj0⟩ : ∃ j : V, 0 < q1 j := by
          by_contra hc; push Not at hc
          have h0 : ∑ j : V, q1 j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hc j) (hq1 j)
          linarith only [h0, hq1s]
        exact Finset.sum_pos' (fun j _ => add_nonneg
          (mul_nonneg (mul_nonneg (hX_nn' j) (add_nonneg (by norm_num) (mul_nonneg hf_nn (hP_nn j))))
                      (add_nonneg (by norm_num) (mul_nonneg hg_nn (hP_nn j))))
          (mul_nonneg (mul_nonneg (hY_nn' j) (add_nonneg (by linarith [hk_ge1]) (mul_nonneg hf_nn (hQ_nn j))))
                      (add_nonneg (by linarith [hk_ge1]) (mul_nonneg hg_nn (hQ_nn j)))))
          ⟨j0, Finset.mem_univ j0, add_pos_of_pos_of_nonneg
            (mul_pos (mul_pos (add_pos_of_pos_of_nonneg hj0 (mul_nonneg (by linarith [ht_gt1]) (hQ_nn j0)))
                              (by linarith [mul_nonneg hf_nn (hP_nn j0)]))
                     (by linarith [mul_nonneg hg_nn (hP_nn j0)]))
            (mul_nonneg (mul_nonneg (hY_nn' j0) (add_nonneg (by linarith [hk_ge1]) (mul_nonneg hf_nn (hQ_nn j0))))
                        (add_nonneg (by linarith [hk_ge1]) (mul_nonneg hg_nn (hQ_nn j0))))⟩
      have hbrack_nn : 0 ≤ K * (t - 1) / 2 * (∑ j : V, (H j) ^ 2) - f * (∑ j : V, a j * (H j) ^ 2) +
          K * (1 + (f - (t + 1) / 2) / c) * ℓ ^ 2 := by
        set z : ℝ := (7 + t - 2 * t ^ 2) / 6
        have hz_pos : 0 < z := by dsimp only [z]; nlinarith only [ht_gt1, ht_lt2]
        have hz_eq : 1 + (f - (t + 1) / 2) / c = -z / c := by
          have hc_eq : c = (t ^ 2 - 1) / 3 := by linarith only [ht_sq]
          dsimp only [f, z]; field_simp [hc0.ne']; linarith only [hc_eq]
        have hfcz : f + c * z ≤ t - 1 := by
          have hc_eq : c = (t ^ 2 - 1) / 3 := by linarith only [ht_sq]
          have hfrac_nn : 0 ≤ (t - 1) ^ 2 * (2 * t + 5) / (6 * (t + 1)) := by
            refine div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [ht_gt1])) (by linarith only [ht_gt1])
          have h1 : 2 * f - c * z = c * (2 / (t + 1) - z) := by
            dsimp only [f]; rw [hc_eq]; field_simp [show t + 1 ≠ 0 by linarith only [ht_gt1]]; ring
          have h2 : 2 / (t + 1) - z = (t - 1) ^ 2 * (2 * t + 5) / (6 * (t + 1)) := by
            dsimp only [z]; field_simp [show t + 1 ≠ 0 by linarith only [ht_gt1]]; ring
          have h3 : 0 ≤ c * (2 / (t + 1) - z) := mul_nonneg hc0.le (by linarith only [h2, hfrac_nn])
          dsimp only [f] at h1 ⊢; linarith only [h1, h3]
        have ha_le_K2 : ∑ j : V, a j * (H j) ^ 2 ≤ (K / 2) * ∑ j : V, (H j) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          have h1 : a j ≤ 1 / 8 := by
            have hle : a j ≤ X j := by
              change q1 j + k * q2 j ≤ q1 j + t * (k * q2 j)
              linarith only [mul_le_mul_of_nonneg_right ht_gt1.le (mul_nonneg (by linarith only [hk_ge1]) (hq2 j))]
            rw [hX_eq] at hle; linarith only [hle, (hcon j).1]
          have h2 : (1 / 8 : ℝ) ≤ K / 2 := by dsimp only [K]; linarith only [hk_ge1]
          exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (sq_nonneg (H j))
        have hstep1 : K * (1 + (f - (t + 1) / 2) / c) * ℓ ^ 2 ≥ -c * z * ∑ j : V, a j * (H j) ^ 2 := by
          rw [hz_eq]
          have hmul := mul_le_mul_of_nonneg_left hcauchy (div_nonneg hz_pos.le hc0.le)
          have hl : z / c * (K * ℓ ^ 2) = -K * (-z / c) * ℓ ^ 2 := by ring
          have hr : z / c * (c ^ 2 * ∑ j : V, a j * (H j) ^ 2) = c * z * ∑ j : V, a j * (H j) ^ 2 := by
            field_simp [hc0.ne']
          linarith only [hmul, hl, hr]
        have hfcz_nn : 0 ≤ f + c * z :=
          add_nonneg (by dsimp only [f]; linarith only [ht_gt1]) (mul_nonneg hc0.le hz_pos.le)
        have hm1 : (f + c * z) * ∑ j : V, a j * (H j) ^ 2 ≤
            (f + c * z) * ((K / 2) * ∑ j : V, (H j) ^ 2) :=
          mul_le_mul_of_nonneg_left ha_le_K2 hfcz_nn
        have hm2 : (f + c * z) * ((K / 2) * ∑ j : V, (H j) ^ 2) ≤
            (t - 1) * ((K / 2) * ∑ j : V, (H j) ^ 2) :=
          mul_le_mul_of_nonneg_right hfcz (mul_nonneg (by dsimp only [K]; linarith only [hk_ge1])
            (Finset.sum_nonneg fun j _ => sq_nonneg (H j)))
        linarith only [hstep1, hm1, hm2]
      have ht_nn : 0 ≤ t := by linarith only [ht_gt1]
      linarith only [hfirst_pos, mul_nonneg ht_nn hbrack_nn]
    have hcomp : 4 * (∑ j : V, X j * ((A.inSum X j - A.outSum X j) ^ 2 + A.inSum X j * m j) +
        ∑ j : V, Y j * ((A.outSum Y j - A.inSum Y j) ^ 2 + A.outSum Y j * m' j)) =
        (∑ j : V, (X j * (2 * (A.inSum X j - A.outSum X j) + m j) ^ 2 +
          Y j * (2 * (A.outSum Y j - A.inSum Y j) + m' j) ^ 2)) +
        t * (∑ j : V, (K - a j) * (X j * m j + Y j * m' j)) +
        e * ∑ j : V, (X j * (1 + f * P j) * m j + Y j * (k + f * Q j) * m' j) := by
      have h1 : ∀ j, 4 * (X j * ((A.inSum X j - A.outSum X j) ^ 2 + A.inSum X j * m j)) =
          X j * (2 * (A.inSum X j - A.outSum X j) + m j) ^ 2 + X j * m j * (4 * A.outSum X j - m j) :=
        fun j => by ring
      have h2 : ∀ j, 4 * (Y j * ((A.outSum Y j - A.inSum Y j) ^ 2 + A.outSum Y j * m' j)) =
          Y j * (2 * (A.outSum Y j - A.inSum Y j) + m' j) ^ 2 + Y j * m' j * (4 * A.inSum Y j - m' j) :=
        fun j => by ring
      calc 4 * (∑ j : V, X j * ((A.inSum X j - A.outSum X j) ^ 2 + A.inSum X j * m j) +
            ∑ j : V, Y j * ((A.outSum Y j - A.inSum Y j) ^ 2 + A.outSum Y j * m' j))
          = ∑ j : V, (4 * (X j * ((A.inSum X j - A.outSum X j) ^ 2 + A.inSum X j * m j)) +
              4 * (Y j * ((A.outSum Y j - A.inSum Y j) ^ 2 + A.outSum Y j * m' j))) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = ∑ j : V, ((X j * (2 * (A.inSum X j - A.outSum X j) + m j) ^ 2 +
              Y j * (2 * (A.outSum Y j - A.inSum Y j) + m' j) ^ 2) +
              t * ((K - a j) * (X j * m j + Y j * m' j)) +
              e * (X j * (1 + f * P j) * m j + Y j * (k + f * Q j) * m' j)) :=
            Finset.sum_congr rfl fun j _ => by rw [h1 j, h2 j, h4o_m j, h4o'_m' j]; ring
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsq_nn : 0 ≤ ∑ j : V, (X j * (2 * (A.inSum X j - A.outSum X j) + m j) ^ 2 +
        Y j * (2 * (A.outSum Y j - A.inSum Y j) + m' j) ^ 2) :=
      Finset.sum_nonneg fun j _ => add_nonneg
        (mul_nonneg (by rw [hX_eq]; exact add_nonneg (hq1 j) (mul_nonneg hd1.le (hq2 j))) (sq_nonneg _))
        (mul_nonneg (by rw [hY_eq]; exact mul_nonneg (by linarith [hk_ge1]) (add_nonneg (hq2 j) (mul_nonneg hd2.le (hq1 j)))) (sq_nonneg _))
    have hsum_pos : 0 < 4 * (∑ j : V, X j * ((A.inSum X j - A.outSum X j) ^ 2 + A.inSum X j * m j) +
        ∑ j : V, Y j * ((A.outSum Y j - A.inSum Y j) ^ 2 + A.outSum Y j * m' j)) := by
      rw [hcomp]
      have ht1 : 0 ≤ t * ∑ j : V, (K - a j) * (X j * m j + Y j * m' j) :=
        mul_nonneg (by linarith only [ht_gt1]) hterm1
      have he1 : 0 < e * ∑ j : V, (X j * (1 + f * P j) * m j + Y j * (k + f * Q j) * m' j) :=
        mul_pos (by dsimp only [e]; linarith only [ht_lt2]) hJf_pos
      linarith only [hsq_nn, ht1, he1]
    linarith only [hsum_pos, hS1_le, hS2_scaled]
  rcases le_total b2 b1 with hle | hle
  · exact hmain D hQF hK4 p p' b1 b2 hp hp' hp_sum hp'_sum hb1 hb2 hle hb_prod hrow1 hrow2
  · let DT : OrientedDigraph V := ⟨fun u v => D.adj v u, fun u v => D.decAdj v u, D.loopless, fun u v h1 h2 => D.oriented v u h1 h2⟩
    have hQDT : QFree 3 DT := fun k hk1 hk2 u hw =>
      hQF k hk1 hk2 u (by
        have hsnoc : ∀ r x y z, D.WalkLen r x y → D.adj y z → D.WalkLen (r + 1) x z := by
          intro r; induction r with
          | zero => intro x y z h1 h2; cases h1; exact OrientedDigraph.WalkLen.step h2 (OrientedDigraph.WalkLen.zero _)
          | succ r ihr => intro x y z h1 h2; cases h1 with
            | step ha hw' => exact OrientedDigraph.WalkLen.step ha (ihr _ _ _ hw' h2)
        have hrev : ∀ r x y, DT.WalkLen r x y → D.WalkLen r y x := by
          intro r; induction r with
          | zero => intro x y h; cases h; exact OrientedDigraph.WalkLen.zero _
          | succ r ihr => intro x y h; cases h with
            | step ha hw' => exact hsnoc r y _ x (ihr _ y hw') ha
        exact hrev k u u hw)
    have hK4DT : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (DT.adj a b ∨ DT.adj b a) → (DT.adj a c ∨ DT.adj c a) → (DT.adj a d ∨ DT.adj d a) →
        (DT.adj b c ∨ DT.adj c b) → (DT.adj b d ∨ DT.adj d b) → ¬ (DT.adj c d ∨ DT.adj d c) :=
      fun a b c d h1 h2 h3 h4 h5 h6 e1 e2 e3 e4 e5 e6 =>
        hK4 a b c d h1 h2 h3 h4 h5 h6 e1.symm e2.symm e3.symm e4.symm e5.symm e6.symm
    have hres := hmain DT hQDT hK4DT p' p b2 b1 hp' hp hp'_sum hp_sum hb2 hb1 hle
      (by linarith only [hb_prod]) hrow2 hrow1
    exact hres.imp fun j hj => hj.symm

/-- **Turn 27 Theorem 7 (`dag_turn27_trackA.md` §4 `(25)–(26)`): Sink-Price Paired-Law Certificate.**
For ANY binary oriented digraph `A` with probability `a` and nonnegative parent weights `π`
satisfying `D_0 = F π - Aᵀ a ≥ 0` and `a + q h A π - D_0 ≤ 1`, NO fractional paired law
`(23)` can exist on ANY subgraph `0 ≤ D ≤ A`! -/
theorem sink_price_paired_law_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (A : OrientedDigraph V) (D : FractionalSub A)
    (a π : V → ℝ) (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : ∑ i : V, a i = 1) (hπ_nn : ∀ i, 0 ≤ π i)
    (hD0_nn : ∀ i : V, 0 ≤ A.gapSum π i - A.inSum a i)
    (hcap : ∀ i : V, a i + (q : ℝ) * ((q : ℝ) - 2) * A.outSum π i - (A.gapSum π i - A.inSum a i) ≤ 1)
    {p p' : V → ℝ} {c b1 b2 : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hp_sum : ∑ i : V, p i = 1) (hp'_sum : ∑ i : V, p' i = 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hb_prod : b1 * b2 = 1 + (q : ℝ) * ((q : ℝ) - 2) * c)
    (hrow1 : ∀ i, D.outSum (fun j => p j + b1 * p' j) i + c * p i = 1)
    (hrow2 : ∀ i, D.inSum (fun j => p' j + b2 * p j) i + c * p' i = 1) :
    False := by
  set h : ℝ := (q : ℝ) - 2
  set u : V → ℝ := fun j => p j + b1 * p' j
  set v : V → ℝ := fun j => p' j + b2 * p j
  set y : V → ℝ := fun j => c * p j
  set ε : ℝ := 1 - c
  set s : V → ℝ := fun i => A.outSum u i + y i - 1
  set s' : V → ℝ := fun i => A.inSum v i + c * p' i - 1
  set f : V → ℝ := fun i => A.gapSum u i - (q : ℝ) * h * A.inSum y i
  set D0 : V → ℝ := fun i => A.gapSum π i - A.inSum a i
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hu_nn : ∀ i, 0 ≤ u i := fun i => add_nonneg (hp i) (mul_nonneg hb1.le (hp' i))
  have hv_nn : ∀ i, 0 ≤ v i := fun i => add_nonneg (hp' i) (mul_nonneg hb2.le (hp i))
  have hs_nn : ∀ i, 0 ≤ s i := fun i => by
    dsimp only [s]; linarith [hrow1 i, D.outSum_le_adj hu_nn i]
  have hs'_nn : ∀ i, 0 ≤ s' i := fun i => by
    have hin : D.inSum v i ≤ A.inSum v i := by
      rw [A.inSum_eq_sum_adjInd]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (D.le_adj j i) (hv_nn j)
    dsimp only [s']; linarith [hrow2 i]
  have hu_sum : ∑ i : V, u i = 1 + b1 := by
    dsimp only [u]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hp'_sum]; ring
  have hb1v : ∀ j, b1 * v j = u j + (q : ℝ) * h * y j := fun j => by
    dsimp only [u, v, y, h]
    calc b1 * (p' j + b2 * p j) = b1 * p' j + (b1 * b2) * p j := by ring
      _ = b1 * p' j + (1 + (q : ℝ) * ((q : ℝ) - 2) * c) * p j := by rw [hb_prod]
      _ = (p j + b1 * p' j) + (q : ℝ) * ((q : ℝ) - 2) * (c * p j) := by ring
  have hid : ∀ i : V, f i + s i = -ε * u i - b1 * s' i := fun i => by
    have hpart := A.partition_sum u i; rw [hu_sum] at hpart
    have hb1in : b1 * A.inSum v i = A.inSum u i + (q : ℝ) * h * A.inSum y i := by
      dsimp only [OrientedDigraph.inSum, OrientedDigraph.inn]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by linarith [hb1v j]
    dsimp only [f, s, s', ε, u, y] at *; linarith [hpart, hb1in]
  -- Exact accounting `(26)`:
  -- `1 = ∑ (a + q h A π - D_0) * y - ∑ D_0 * (u - y) - ∑ (a + π) * s - b1 * ∑ π * s' - ε * ∑ π * u`
  have hacc : (1 : ℝ) =
      (∑ i : V, (a i + (q : ℝ) * h * A.outSum π i - D0 i) * y i) -
      (∑ i : V, D0 i * (u i - y i)) -
      (∑ i : V, (a i + π i) * s i) -
      b1 * (∑ i : V, π i * s' i) -
      ε * (∑ i : V, π i * u i) := by
    have h1 : (1 : ℝ) = (∑ i : V, a i * y i) + (∑ i : V, a i * A.outSum u i) - ∑ i : V, a i * s i := by
      have : ∀ i : V, a i = a i * y i + a i * A.outSum u i - a i * s i := fun i => by
        dsimp only [s]; ring
      rw [← ha_sum, Finset.sum_congr rfl fun i _ => this i]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2 : ∑ i : V, π i * (f i + s i) = -ε * (∑ i : V, π i * u i) - b1 * ∑ i : V, π i * s' i := by
      calc _ = ∑ i : V, π i * (-ε * u i - b1 * s' i) := Finset.sum_congr rfl fun i _ => by rw [hid i]
        _ = _ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i : V, π i * f i = (∑ i : V, A.gapSum π i * u i) -
        (q : ℝ) * h * ∑ i : V, A.outSum π i * y i := by
      dsimp only [f]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [A.sum_mul_gapSum_symm]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · calc ∑ i : V, π i * ((q : ℝ) * h * A.inSum y i)
            = (q : ℝ) * h * ∑ i : V, π i * A.inSum y i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = (q : ℝ) * h * ∑ i : V, y i * A.outSum π i := by rw [← A.sum_mul_outSum_eq_sum_mul_inSum]
          _ = (q : ℝ) * h * ∑ i : V, A.outSum π i * y i := by
              congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h4 : ∑ i : V, a i * A.outSum u i = ∑ i : V, A.inSum a i * u i := by
      rw [A.sum_mul_outSum_eq_sum_mul_inSum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h5 : (∑ i : V, A.inSum a i * u i) - ∑ i : V, A.gapSum π i * u i =
        -(∑ i : V, D0 i * y i) - ∑ i : V, D0 i * (u i - y i) := by
      rw [← Finset.sum_sub_distrib]
      have : -(∑ i : V, D0 i * y i) - ∑ i : V, D0 i * (u i - y i) =
          -(∑ i : V, (D0 i * y i + D0 i * (u i - y i))) := by
        rw [Finset.sum_add_distrib]; ring
      rw [this, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [D0]; ring
    have h6 : ∑ i : V, (a i + (q : ℝ) * h * A.outSum π i - D0 i) * y i =
        (∑ i : V, a i * y i) + (q : ℝ) * h * (∑ i : V, A.outSum π i * y i) - ∑ i : V, D0 i * y i := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    have h7 : ∑ i : V, (a i + π i) * s i = (∑ i : V, a i * s i) + ∑ i : V, π i * s i := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have h8 : ∑ i : V, π i * (f i + s i) = (∑ i : V, π i * f i) + ∑ i : V, π i * s i := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  have hRHS_le : ∑ i : V, (a i + (q : ℝ) * h * A.outSum π i - D0 i) * y i ≤ c := by
    calc _ ≤ ∑ i : V, y i := Finset.sum_le_sum fun i _ => by nlinarith [hcap i, mul_nonneg hc0.le (hp i)]
      _ = c := by dsimp only [y]; rw [← Finset.mul_sum, hp_sum, mul_one]
  have hsub1 : 0 ≤ ∑ i : V, D0 i * (u i - y i) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hD0_nn i) (by dsimp only [u, y]; nlinarith [hp i, hp' i, hc1, hb1])
  have hsub2 : 0 ≤ ∑ i : V, (a i + π i) * s i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (add_nonneg (ha_nn i) (hπ_nn i)) (hs_nn i)
  have hsub3 : 0 ≤ b1 * ∑ i : V, π i * s' i := mul_nonneg hb1.le
    (Finset.sum_nonneg fun i _ => mul_nonneg (hπ_nn i) (hs'_nn i))
  have hsub4 : 0 ≤ ε * ∑ i : V, π i * u i := mul_nonneg (by dsimp only [ε]; linarith)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hπ_nn i) (hu_nn i))
  linarith

end DATG.Turn25_27
