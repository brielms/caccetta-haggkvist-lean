/-
  LeanCH/DATG/SpectralAntiExpanderAndArcHall.lean
  Standalone Lean 4.35 formalization of DATG Batch 5 — Module 12:
  Turn 24 (`research/dag_ch/dag_turn24_uhp_datg.md`, §§1, 2, 4, 5, 7):
    1. Turn 24 §7 (`(17)–(18)`) + Pure-Graph Spectral Anti-Expander Theorem:
       - Signed boundary test `(17)` at any threshold failure with valid proper deletions
         (and singleton corollary with only vertex deletions, including inactive rows `s ≠ 0`).
       - Strict positive definiteness of `L = (q/h) F + q² Aᵀ A` (`∀ z ≠ 0, 0 < zᵀ L z`).
       - Exact spectral identity on `1⊥`: `zᵀ L z = (1/h²)(‖(qhA - I)z‖₂² - (qh+1)‖z‖₂²)`.
       - Spectral expansion floor `‖(qhA - I)z‖₂ > √(qh + 1) ‖z‖₂` (`q = 3`: `> 2 ‖z‖₂`),
         singular-value floor `‖Az‖₂ > ((√(qh+1)-1)/(qh)) ‖z‖₂` (`q = 3`: `> (1/3) ‖z‖₂`),
         and anti-expander cut inequality for every nonempty proper `S ⊂ V`.
       - Proper principal PSD property of `G_mat = [[L, -qv], [-qvᵀ, n-1]]` and `S < 0 ⇒ a > 0`.
    2. Turn 24 Theorem 1 (`§1 (1)–(4)`): Exact non-regular arc-variance identity and
       unbounded-degree CH(3) WITHOUT outregularity whenever every nonempty `U_e = O_i ∩ O_j`
       has a vertex `k` with `d⁺_{U_e}(k) ≤ 1 + (d_k⁺ - r)` (plus all-`q` corollary under `(4)`).
    3. Turn 24 Theorem 2 (`§2 (5)–(6)`): Exact all-`q` level-set Hall deficiency identity `(5)`
       on `T(D)`, matching/expansion CH(3) criterion `(6)`, and transitive-arc-bijection CH(3).
    4. Turn 24 Theorem 4 (`§4 (8)`): Global-sink, universal-sink, host-local-sink, and
       unequal-mass `C_{3d+1}^{1..d}` transitive-tournament blowup single-cut closure at `q = 3`.
    5. Turn 24 Theorem 5 (`§5`): Pure CH minimum boundary column (`H_{ij} > 0` off-diagonal;
       `H_{jj} = 0` yields a positive balanced tight equalizer on `D - j`).

  Self-contained (`import Mathlib`), 0 `sorry`, 0 `native_decide`, 0 `admit`,
  strict axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

open scoped BigOperators Matrix
open Finset

namespace DATG.Turn24

/-! ### 0. Core Definitions -/

/-- A finite loopless oriented digraph on `V`. -/
structure OrientedDigraph (V : Type*) [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ i, i ∉ out i
  oriented : ∀ i j, j ∈ out i → i ∉ out j

namespace OrientedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def inn (D : OrientedDigraph V) (j : V) : Finset V :=
  univ.filter fun i => j ∈ D.out i

@[simp] lemma mem_inn (D : OrientedDigraph V) {i j : V} : i ∈ D.inn j ↔ j ∈ D.out i := by
  simp [inn]

def gapSet (D : OrientedDigraph V) (i : V) : Finset V :=
  univ.filter fun j => j ≠ i ∧ j ∉ D.out i ∧ i ∉ D.out j

@[simp] lemma mem_gapSet (D : OrientedDigraph V) {i j : V} :
    j ∈ D.gapSet i ↔ j ≠ i ∧ j ∉ D.out i ∧ i ∉ D.out j := by
  simp [gapSet]

lemma gapSet_symm (D : OrientedDigraph V) {i j : V} : j ∈ D.gapSet i ↔ i ∈ D.gapSet j := by
  simp [mem_gapSet, ne_comm, and_comm]

lemma gapSet_irrefl (D : OrientedDigraph V) (i : V) : i ∉ D.gapSet i := by
  simp [mem_gapSet]

inductive DirWalk (D : OrientedDigraph V) : ℕ → V → V → Prop
  | nil (u : V) : DirWalk D 0 u u
  | cons {k : ℕ} {u w v : V} : w ∈ D.out u → DirWalk D k w v → DirWalk D (k + 1) u v

omit [Fintype V] in
lemma DirWalk.trans {D : OrientedDigraph V} {m n : ℕ} {u v w : V}
    (h1 : D.DirWalk m u v) (h2 : D.DirWalk n v w) : D.DirWalk (m + n) u w := by
  induction h1 with
  | nil _ => simpa using h2
  | cons he _ ih => rw [Nat.succ_add]; exact DirWalk.cons he (ih h2)

def QFree (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ u, ¬ D.DirWalk k u u

omit [Fintype V] in
lemma qfree_no_triangle {q : ℕ} {D : OrientedDigraph V} (hQF : D.QFree q) (hq : 3 ≤ q)
    {a b c : V} (hab : b ∈ D.out a) (hbc : c ∈ D.out b) (hca : a ∈ D.out c) : False :=
  hQF 3 (by omega) hq a (DirWalk.cons hab (DirWalk.cons hbc (DirWalk.cons hca (DirWalk.nil a))))

def induced (D : OrientedDigraph V) (S : Finset V) : OrientedDigraph S where
  out i := univ.filter fun j : S => j.1 ∈ D.out i.1
  loopless i := by simp [D.loopless i.1]
  oriented i j h := by simp at h ⊢; exact D.oriented i.1 j.1 h

omit [Fintype V] in
@[simp] lemma mem_out_induced (D : OrientedDigraph V) (S : Finset V) (i j : S) :
    j ∈ (D.induced S).out i ↔ j.1 ∈ D.out i.1 := by simp [induced]

def outSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.out i, x j
def inSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.inn i, x j
def gapSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.gapSet i, x j
def gapQuad (D : OrientedDigraph V) (x : V → ℝ) : ℝ := ∑ i : V, x i * D.gapSum x i

lemma partition_sum (D : OrientedDigraph V) (x : V → ℝ) (i : V) :
    x i + D.outSum x i + D.inSum x i + D.gapSum x i = ∑ j : V, x j := by
  unfold outSum inSum gapSum
  have hd1 : Disjoint ({i} : Finset V) (D.out i) := by simp [D.loopless i]
  have hd2 : Disjoint ({i} ∪ D.out i) (D.inn i) := Finset.disjoint_left.mpr fun j h1 h2 => by
    simp only [mem_union, mem_singleton, mem_inn] at h1 h2
    rcases h1 with rfl | h1
    · exact D.loopless j h2
    · exact D.oriented i j h1 h2
  have hd3 : Disjoint ({i} ∪ D.out i ∪ D.inn i) (D.gapSet i) := Finset.disjoint_left.mpr fun j h1 h2 => by
    simp only [mem_union, mem_singleton, mem_inn, mem_gapSet] at h1 h2
    rcases h1 with (rfl | h1) | h1
    · exact h2.1 rfl
    · exact h2.2.1 h1
    · exact h2.2.2 h1
  have huniv : {i} ∪ D.out i ∪ D.inn i ∪ D.gapSet i = univ := by
    ext j; simp only [mem_union, mem_singleton, mem_inn, mem_gapSet, mem_univ, iff_true]
    by_cases h1 : j = i
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : j ∈ D.out i
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : i ∈ D.out j
        · exact Or.inl (Or.inr h3)
        · exact Or.inr ⟨h1, h2, h3⟩
  have := congrArg (fun s : Finset V => ∑ j ∈ s, x j) huniv
  rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton] at this
  exact this

lemma sum_out_eq_sum_in (D : OrientedDigraph V) (x y : V → ℝ) :
    ∑ i : V, x i * D.outSum y i = ∑ j : V, y j * D.inSum x j := by
  unfold outSum inSum
  calc ∑ i : V, x i * ∑ j ∈ D.out i, y j
      = ∑ i : V, ∑ j : V, if j ∈ D.out i then x i * y j else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, ← Finset.sum_filter]; simp
    _ = ∑ j : V, ∑ i : V, if j ∈ D.out i then x i * y j else 0 := Finset.sum_comm
    _ = ∑ j : V, y j * ∑ i ∈ D.inn j, x i :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext i; simp [mem_inn]) fun i _ => by ring

lemma sum_gap_symm (D : OrientedDigraph V) (x y : V → ℝ) :
    ∑ i : V, x i * D.gapSum y i = ∑ j : V, y j * D.gapSum x j := by
  unfold gapSum
  calc ∑ i : V, x i * ∑ j ∈ D.gapSet i, y j
      = ∑ i : V, ∑ j : V, if j ∈ D.gapSet i then x i * y j else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j; simp
    _ = ∑ j : V, ∑ i : V, if j ∈ D.gapSet i then x i * y j else 0 := Finset.sum_comm
    _ = ∑ j : V, y j * ∑ i ∈ D.gapSet j, x i :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext i; simp [D.gapSet_symm]) fun i _ => by ring

lemma gapQuad_eq_sq_sub (D : OrientedDigraph V) (x : V → ℝ) :
    D.gapQuad x = (∑ i : V, x i) ^ 2 - (∑ i : V, (x i) ^ 2) - 2 * ∑ i : V, x i * D.outSum x i := by
  unfold gapQuad
  have hpt : ∀ i : V, x i * D.gapSum x i =
      x i * (∑ j : V, x j) - (x i) ^ 2 - x i * D.outSum x i - x i * D.inSum x i := fun i => by
    have := D.partition_sum x i; rw [← this]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, D.sum_out_eq_sum_in x x]
  ring

noncomputable def thresholdV (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) +
    ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x

def SatisfiesThreshold (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ∀ b : ℝ, 0 ≤ b → b ^ 2 ≤ thresholdV q D x b

/-- The graph-only quadratic form `L_D(z) = (q / (q - 2)) zᵀ F z + q² ‖A z‖₂²`. -/
noncomputable def Lform (q : ℕ) (D : OrientedDigraph V) (z : V → ℝ) : ℝ :=
  ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad z + (q : ℝ) ^ 2 * ∑ i : V, (D.outSum z i) ^ 2

/-- The arc set `E(D) = {(i, j) | j ∈ D.out i}`. -/
def arcs (D : OrientedDigraph V) : Finset (V × V) :=
  univ.filter fun e => e.2 ∈ D.out e.1

@[simp] lemma mem_arcs (D : OrientedDigraph V) {e : V × V} : e ∈ D.arcs ↔ e.2 ∈ D.out e.1 := by
  simp [arcs]

def commonOut (D : OrientedDigraph V) (e : V × V) : Finset V := D.out e.1 ∩ D.out e.2
def commonIn (D : OrientedDigraph V) (e : V × V) : Finset V := D.inn e.1 ∩ D.inn e.2
def Eminus (D : OrientedDigraph V) (e : V × V) : Finset V := D.gapSet e.2 \ D.inn e.1

def arcS (q r : ℕ) (D : OrientedDigraph V) (e : V × V) : ℤ :=
  ((q : ℤ) - 3) * (r : ℤ) + ((D.commonOut e).card : ℤ) - ((D.Eminus e).card : ℤ) -
    (((D.out e.2).card : ℤ) - (r : ℤ))

/-- Punctured directed ball `P_k(i) = {v | ∃ 1 ≤ t ≤ k, D.DirWalk t i v}`. -/
def reachIn (D : OrientedDigraph V) : ℕ → V → Finset V
  | 0, _ => ∅
  | k + 1, i => D.out i ∪ (D.reachIn k i).biUnion D.out

/-- Adjacency matrix `A_D` over `ℝ`. -/
def adjMat (D : OrientedDigraph V) : Matrix V V ℝ :=
  Matrix.of fun i j => if j ∈ D.out i then 1 else 0

/-- Gap matrix `F_D` over `ℝ`. -/
def gapMat (D : OrientedDigraph V) : Matrix V V ℝ :=
  Matrix.of fun i j => if j ∈ D.gapSet i then 1 else 0

/-- Matrix `L = (q/h) • F + q² • Aᵀ A`. -/
noncomputable def Lmat (q : ℕ) (D : OrientedDigraph V) : Matrix V V ℝ :=
  ((q : ℝ) / ((q : ℝ) - 2)) • D.gapMat + ((q : ℝ) ^ 2) • (D.adjMatᵀ * D.adjMat)

lemma Lmat_quad_eq_Lform (q : ℕ) (D : OrientedDigraph V) (z : V → ℝ) :
    dotProduct z (D.Lmat q *ᵥ z) = D.Lform q z := by
  unfold Lmat Lform gapQuad
  have h1 : dotProduct z (D.gapMat *ᵥ z) = ∑ i : V, z i * D.gapSum z i := by
    simp only [dotProduct, Matrix.mulVec, gapMat, Matrix.of_apply, gapSum]
    refine Finset.sum_congr rfl fun i _ => congrArg (z i * ·) ?_
    calc ∑ j : V, (if j ∈ D.gapSet i then (1 : ℝ) else 0) * z j
        = ∑ j : V, if j ∈ D.gapSet i then z j else 0 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = ∑ j ∈ D.gapSet i, z j := by rw [← Finset.sum_filter]; congr 1; ext j; simp
  have h2 : dotProduct z ((D.adjMatᵀ * D.adjMat) *ᵥ z) = ∑ i : V, (D.outSum z i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec, adjMat, Matrix.of_apply, outSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j : V, (if j ∈ D.out i then (1 : ℝ) else 0) * z j = ∑ j ∈ D.out i, z j := by
      calc ∑ j : V, (if j ∈ D.out i then (1 : ℝ) else 0) * z j
          = ∑ j : V, if j ∈ D.out i then z j else 0 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        _ = ∑ j ∈ D.out i, z j := by rw [← Finset.sum_filter]; congr 1; ext j; simp
    rw [this, sq]
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1, h2]

lemma Lmat_isSymm (q : ℕ) (D : OrientedDigraph V) : (D.Lmat q).IsSymm := by
  ext i j; simp only [Lmat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  · simp [gapMat, mem_gapSet, ne_comm, and_comm]
  · congr 1
    simp [Matrix.mul_apply, mul_comm]

end OrientedDigraph

open OrientedDigraph

/-! ### 1. Turn 24 §7 (`(17)–(18)`) & Pure-Graph Spectral Anti-Expander Theorem -/

/-- Helper: when `w` vanishes on `delSet ⊆ univ`, `thresholdV q D w c` equals
`thresholdV q (D.induced (univ \ delSet)) w c + ∑ i ∈ delSet, (max 0 (c - q (Aw)_i))²`. -/
lemma thresholdV_erase_set {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : OrientedDigraph V) (delSet : Finset V) (w : V → ℝ) (c : ℝ)
    (hw_zero : ∀ i ∈ delSet, w i = 0) :
    thresholdV q (D.induced (univ \ delSet)) (fun i => w i.1) c +
      ∑ i ∈ delSet, (max 0 (c - (q : ℝ) * D.outSum w i)) ^ 2 = thresholdV q D w c := by
  let U := univ \ delSet
  have hout : ∀ i : U, (D.induced U).outSum (fun a => w a.1) i = D.outSum w i.1 := fun i => by
    unfold outSum
    have hsub : ∑ u ∈ D.out i.1 ∩ U, w u = ∑ u ∈ D.out i.1, w u :=
      Finset.sum_subset Finset.inter_subset_left fun u hu1 hu2 =>
        hw_zero u (by
          by_contra hnd; exact hu2 (Finset.mem_inter.mpr ⟨hu1, Finset.mem_sdiff.mpr ⟨mem_univ u, hnd⟩⟩))
    rw [← hsub]
    refine Finset.sum_bij (fun u _ => u.1)
      (fun u hu => Finset.mem_inter.mpr ⟨(mem_out_induced D U i u).mp hu, u.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, (Finset.mem_inter.mp hu).2⟩, (mem_out_induced D U i _).mpr (Finset.mem_inter.mp hu).1, rfl⟩)
      (fun _ _ => rfl)
  have hgap : (D.induced U).gapQuad (fun a => w a.1) = D.gapQuad w := by
    unfold gapQuad
    have hpt : ∀ i : U, (D.induced U).gapSum (fun a => w a.1) i = D.gapSum w i.1 := fun i => by
      unfold gapSum
      have hsub : ∑ u ∈ D.gapSet i.1 ∩ U, w u = ∑ u ∈ D.gapSet i.1, w u :=
        Finset.sum_subset Finset.inter_subset_left fun u hu1 hu2 =>
          hw_zero u (by
            by_contra hnd; exact hu2 (Finset.mem_inter.mpr ⟨hu1, Finset.mem_sdiff.mpr ⟨mem_univ u, hnd⟩⟩))
      rw [← hsub]
      refine Finset.sum_bij (fun u _ => u.1)
        (fun u hu => by
          have h := (mem_gapSet (D.induced U)).mp hu
          exact Finset.mem_inter.mpr ⟨(mem_gapSet D).mpr
            ⟨fun heq => h.1 (Subtype.ext heq),
             fun h1 => h.2.1 ((mem_out_induced D U _ _).mpr h1),
             fun h2 => h.2.2 ((mem_out_induced D U _ _).mpr h2)⟩, u.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => by
          have h := (mem_gapSet D).mp (Finset.mem_inter.mp hu).1
          exact ⟨⟨u, (Finset.mem_inter.mp hu).2⟩, (mem_gapSet (D.induced U)).mpr
            ⟨fun heq => h.1 (congrArg Subtype.val heq),
             fun h1 => h.2.1 ((mem_out_induced D U _ _).mp h1),
             fun h2 => h.2.2 ((mem_out_induced D U _ _).mp h2)⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_congr rfl fun i _ => congrArg (w i.1 * ·) (hpt i)]
    have hcoe_g : ∑ i : U, w i.1 * D.gapSum w i.1 = ∑ i ∈ U, w i * D.gapSum w i :=
      Finset.sum_coe_sort U (fun i => w i * D.gapSum w i)
    rw [hcoe_g]
    exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
      have : u ∈ delSet := by
        by_contra hnd; exact hu (Finset.mem_sdiff.mpr ⟨mem_univ u, hnd⟩)
      rw [hw_zero u this, zero_mul]
  unfold thresholdV
  rw [Finset.sum_congr rfl fun i _ => by rw [hout i]]
  have hcoe_o : ∑ i : U, (max 0 (c - (q : ℝ) * D.outSum w i.1)) ^ 2 =
      ∑ i ∈ U, (max 0 (c - (q : ℝ) * D.outSum w i)) ^ 2 :=
    Finset.sum_coe_sort U (fun i => (max 0 (c - (q : ℝ) * D.outSum w i)) ^ 2)
  rw [hcoe_o, hgap]
  have hsp := Finset.sum_union (s₁ := U) (s₂ := delSet)
    (f := fun i => (max 0 (c - (q : ℝ) * D.outSum w i)) ^ 2)
    (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ _)] at hsp
  linarith only [hsp]

/-- **Turn 24 §7 (`dag_turn24_uhp_datg.md`, eq. `(17)`):**
Exact signed boundary test at ANY ordinary stationary threshold failure `x > 0`
(`Fx = h Aᵀ y, y = (1 - qAx)_+, s = (qAx - 1)_+, ∑ y = 1 - δ`) for any nonempty proper
zero set `delSet` whose complement satisfies `SatisfiesThreshold q` (including inactive rows!). -/
theorem signed_boundary_test {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x y s : V → ℝ} {δ : ℝ}
    (hy_eq : ∀ i, y i = max 0 (1 - (q : ℝ) * D.outSum x i))
    (hs_eq : ∀ i, s i = max 0 ((q : ℝ) * D.outSum x i - 1))
    (hstat : ∀ i, D.gapSum x i = ((q : ℝ) - 2) * D.inSum y i)
    (hY : ∑ i : V, y i = 1 - δ)
    (z : V → ℝ) (b ρ : ℝ) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hρ_ge : ∀ i, 0 ≤ ρ * x i + z i)
    (delSet : Finset V) (hdel_sub : ∀ i ∈ delSet, ρ * x i + z i = 0)
    (hU_thr : (D.induced (univ \ delSet)).SatisfiesThreshold q) :
    let t (i : V) : ℝ := b - (q : ℝ) * D.outSum z i
    let R (i : V) : ℝ := if 0 < y i then (ρ * y i + t i) ^ 2 else (max 0 (t i)) ^ 2
    δ * (ρ ^ 2 + 2 * ρ * b) + ∑ i ∈ delSet, R i ≤
      (∑ i : V, if 0 < y i then (t i) ^ 2 else (max 0 (t i)) ^ 2) +
        ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad z - b ^ 2 := by
  intro t R
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqh_pos : 0 < (q : ℝ) / ((q : ℝ) - 2) := div_pos hq_pos hh_pos
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by rw [hy_eq i]; exact le_max_left _ _
  have hs_nn : ∀ i, 0 ≤ s i := fun i => by rw [hs_eq i]; exact le_max_left _ _
  have hqAx : ∀ i, (q : ℝ) * D.outSum x i = 1 - y i + s i := fun i => by
    rw [hy_eq i, hs_eq i]
    by_cases h1 : (q : ℝ) * D.outSum x i ≤ 1
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hys_zero : ∀ i, y i * s i = 0 := fun i => by
    rw [hy_eq i, hs_eq i]
    by_cases h1 : (q : ℝ) * D.outSum x i ≤ 1
    · rw [show max 0 ((q : ℝ) * D.outSum x i - 1) = 0 from max_eq_left (by linarith), mul_zero]
    · rw [show max 0 (1 - (q : ℝ) * D.outSum x i) = 0 from max_eq_left (by linarith), zero_mul]
  let w (i : V) : ℝ := ρ * x i + z i
  have hthr := hU_thr (fun i => w i.1) (fun i => hρ_ge i.1) (ρ + b) (add_nonneg hρ hb)
  have hsplit := thresholdV_erase_set q D delSet w (ρ + b) hdel_sub
  have hres_pt : ∀ i : V, (ρ + b) - (q : ℝ) * D.outSum w i = ρ * y i - ρ * s i + t i := fun i => by
    have ho : D.outSum w i = ρ * D.outSum x i + D.outSum z i := by
      unfold outSum; dsimp only [w]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ho]; dsimp only [t]; linear_combination -ρ * hqAx i
  have hV_id : ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x + ∑ i : V, (y i) ^ 2 = 1 - δ := by
    have h1 : ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x = ∑ i : V, y i * ((q : ℝ) * D.outSum x i) := by
      unfold gapQuad
      rw [Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (hstat i)]
      have : ∑ i : V, x i * (((q : ℝ) - 2) * D.inSum y i) =
          ((q : ℝ) - 2) * ∑ i : V, y i * D.outSum x i := by
        rw [D.sum_out_eq_sum_in y x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, ← mul_assoc, div_mul_cancel₀ _ hh_pos.ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, ← Finset.sum_add_distrib]
    calc ∑ i : V, (y i * ((q : ℝ) * D.outSum x i) + (y i) ^ 2)
        = ∑ i : V, y i := Finset.sum_congr rfl fun i _ => by
            linear_combination y i * hqAx i + hys_zero i
      _ = 1 - δ := hY
  have hcross_id : ((q : ℝ) / ((q : ℝ) - 2)) * (2 * ∑ i : V, z i * D.gapSum x i) =
      2 * (∑ i : V, y i * ((q : ℝ) * D.outSum z i)) := by
    rw [Finset.sum_congr rfl fun i _ => congrArg (z i * ·) (hstat i)]
    have : ∑ i : V, z i * (((q : ℝ) - 2) * D.inSum y i) =
        ((q : ℝ) - 2) * ∑ i : V, y i * D.outSum z i := by
      rw [D.sum_out_eq_sum_in y z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; field_simp [hh_pos.ne']
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hgap_exp : D.gapQuad w = ρ ^ 2 * D.gapQuad x +
      ρ * (2 * ∑ i : V, z i * D.gapSum x i) + D.gapQuad z := by
    unfold gapQuad
    have hgs : ∀ i, D.gapSum w i = ρ * D.gapSum x i + D.gapSum z i := fun i => by
      unfold gapSum; dsimp only [w]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym : ∑ i : V, x i * D.gapSum z i = ∑ i : V, z i * D.gapSum x i := D.sum_gap_symm x z
    rw [Finset.sum_congr rfl fun i _ => show w i * D.gapSum w i =
          ρ ^ 2 * (x i * D.gapSum x i) + ρ * (x i * D.gapSum z i) +
          ρ * (z i * D.gapSum x i) + z i * D.gapSum z i by dsimp only [w]; rw [hgs i]; ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsym]; ring
  have hres_ub : ∀ i : V,
      (max 0 ((ρ + b) - (q : ℝ) * D.outSum w i)) ^ 2 ≤
        if 0 < y i then (ρ * y i + t i) ^ 2 else (max 0 (t i)) ^ 2 := fun i => by
    rw [hres_pt i]
    by_cases hyi : 0 < y i
    · rw [ite_eq_left hyi]
      have hsi0 : s i = 0 := (mul_eq_zero.mp (hys_zero i)).resolve_left hyi.ne'
      rw [hsi0, mul_zero, sub_zero]
      by_cases h1 : 0 ≤ ρ * y i + t i
      · rw [max_eq_right h1]
      · rw [max_eq_left (le_of_not_ge h1)]; norm_num; exact sq_nonneg _
    · rw [ite_eq_right hyi]
      have hyi0 : y i = 0 := le_antisymm (le_of_not_gt hyi) (hy_nn i)
      rw [hyi0, mul_zero, zero_sub]
      have hm : max 0 (-(ρ * s i) + t i) ≤ max 0 (t i) :=
        max_le_max_left 0 (by linarith only [mul_nonneg hρ (hs_nn i)])
      exact pow_le_pow_left₀ (le_max_left 0 _) hm 2
  have hsub_le : ∑ i ∈ univ \ delSet, (max 0 ((ρ + b) - (q : ℝ) * D.outSum w i)) ^ 2 ≤
      (∑ i : V, if 0 < y i then (ρ * y i + t i) ^ 2 else (max 0 (t i)) ^ 2) - ∑ i ∈ delSet, R i := by
    have hsp := Finset.sum_union (s₁ := univ \ delSet) (s₂ := delSet) (f := R)
      (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
    rw [Finset.sdiff_union_of_subset (Finset.subset_univ _)] at hsp
    have hle := Finset.sum_le_sum fun i (_ : i ∈ univ \ delSet) => hres_ub i
    dsimp only [R] at hsp ⊢; linarith only [hsp, hle]
  have hR_exp : ∑ i : V, (if 0 < y i then (ρ * y i + t i) ^ 2 else (max 0 (t i)) ^ 2) =
      ρ ^ 2 * (∑ i : V, (y i) ^ 2) + 2 * ρ * b * (∑ i : V, y i) -
      2 * ρ * (∑ i : V, y i * ((q : ℝ) * D.outSum z i)) +
      ∑ i : V, (if 0 < y i then (t i) ^ 2 else (max 0 (t i)) ^ 2) := by
    have hpt : ∀ i : V, (if 0 < y i then (ρ * y i + t i) ^ 2 else (max 0 (t i)) ^ 2) =
        ρ ^ 2 * (y i) ^ 2 + 2 * ρ * b * y i - 2 * ρ * (y i * ((q : ℝ) * D.outSum z i)) +
        (if 0 < y i then (t i) ^ 2 else (max 0 (t i)) ^ 2) := fun i => by
      by_cases hyi : 0 < y i
      · simp only [hyi, ite_true]; dsimp only [t]; ring
      · have hyi0 : y i = 0 := le_antisymm (le_of_not_gt hyi) (hy_nn i)
        simp only [hyi0]; norm_num
    rw [Finset.sum_congr rfl fun i _ => hpt i,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_V : (ρ + b) ^ 2 ≤
      (∑ i : V, if 0 < y i then (ρ * y i + t i) ^ 2 else (max 0 (t i)) ^ 2) - ∑ i ∈ delSet, R i +
      ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad w := by
    unfold thresholdV at hsplit
    have hU_le : (ρ + b) ^ 2 ≤
        (∑ i ∈ univ \ delSet, (max 0 ((ρ + b) - (q : ℝ) * D.outSum w i)) ^ 2) +
        ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad w := by
      have hsp := Finset.sum_union (s₁ := univ \ delSet) (s₂ := delSet)
        (f := fun i => (max 0 ((ρ + b) - (q : ℝ) * D.outSum w i)) ^ 2)
        (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
      rw [Finset.sdiff_union_of_subset (Finset.subset_univ _)] at hsp
      have hsplit' : thresholdV q (D.induced (univ \ delSet)) (fun i => w i.1) (ρ + b) +
          ∑ i ∈ delSet, (max 0 ((ρ + b) - (q : ℝ) * D.outSum w i)) ^ 2 =
          (∑ i : V, (max 0 ((ρ + b) - (q : ℝ) * D.outSum w i)) ^ 2) +
          ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad w := hsplit
      linarith only [hthr, hsplit', hsp]
    linarith only [hU_le, hsub_le]
  rw [hR_exp, hgap_exp, mul_add, mul_add] at hsum_V
  have hq_c : ((q : ℝ) / ((q : ℝ) - 2)) * (ρ * (2 * ∑ i : V, z i * D.gapSum x i)) =
      2 * ρ * ∑ i : V, y i * ((q : ℝ) * D.outSum z i) := by
    linear_combination ρ * hcross_id
  have hρ2 : ρ ^ 2 * (((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x + ∑ i : V, (y i) ^ 2) =
      ρ ^ 2 * (1 - δ) := by rw [hV_id]
  have h2ρb : 2 * ρ * b * ∑ i : V, y i = 2 * ρ * b * (1 - δ) := by rw [hY]
  have hsub_t : ((q : ℝ) / ((q : ℝ) - 2)) * (ρ ^ 2 * D.gapQuad x) + ρ ^ 2 * ∑ i : V, (y i) ^ 2 =
      ρ ^ 2 * (1 - δ) := by linear_combination hρ2
  linear_combination hsum_V + hq_c + hsub_t + h2ρb

/-- **Turn 24 §7 Pure-Graph Strict Positive Definiteness of `L = (q/h) F + q² Aᵀ A`:**
If a nonempty oriented graph `D` has a threshold failure `x > 0` (`δ > 0`) whose nonempty proper
induced subgraphs all satisfy `SatisfiesThreshold q`, then `∀ z ≠ 0, 0 < Lform q D z`! -/
theorem L_strictly_pos_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x y s : V → ℝ} {δ : ℝ}
    (hx_pos : ∀ i, 0 < x i) (hδ_pos : 0 < δ)
    (hy_eq : ∀ i, y i = max 0 (1 - (q : ℝ) * D.outSum x i))
    (hs_eq : ∀ i, s i = max 0 ((q : ℝ) * D.outSum x i - 1))
    (hstat : ∀ i, D.gapSum x i = ((q : ℝ) - 2) * D.inSum y i)
    (hY : ∑ i : V, y i = 1 - δ)
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ univ → (D.induced S).SatisfiesThreshold q)
    {z : V → ℝ} (hz_ne : z ≠ 0) :
    0 < D.Lform q z := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqh_pos : 0 < (q : ℝ) / ((q : ℝ) - 2) := div_pos (by linarith) (by linarith)
  have hL_even : ∀ z0 : V → ℝ, D.Lform q (fun i => -z0 i) = D.Lform q z0 := fun z0 => by
    unfold Lform gapQuad gapSum outSum
    have hg : ∀ i, ∑ j ∈ D.gapSet i, (-z0 j) = -(∑ j ∈ D.gapSet i, z0 j) := fun _ => Finset.sum_neg_distrib _
    have ho : ∀ i, ∑ j ∈ D.out i, (-z0 j) = -(∑ j ∈ D.out i, z0 j) := fun _ => Finset.sum_neg_distrib _
    simp_rw [hg, ho]; ring
  -- Pick sign `z'` so `z'` has at least one strictly negative coordinate.
  have hex_neg : ∃ z' : V → ℝ, D.Lform q z' = D.Lform q z ∧ ∃ i0 : V, z' i0 < 0 := by
    obtain ⟨i0, hi0⟩ : ∃ i0 : V, z i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    rcases lt_or_gt_of_ne hi0 with hlt | hgt
    · exact ⟨z, rfl, i0, hlt⟩
    · exact ⟨fun i => -z i, hL_even z, i0, by linarith only [hgt]⟩
  obtain ⟨z', hz'_eq, i0, hi0_neg⟩ := hex_neg
  rw [← hz'_eq]
  -- Pick `j0` maximizing `-z' i / x i`!
  obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image univ (fun i => -z' i / x i) Finset.univ_nonempty
  set ρ : ℝ := -z' j0 / x j0
  have hρ_pos : 0 < ρ := by
    have h1 : -z' i0 / x i0 ≤ ρ := hj0_max i0 (mem_univ i0)
    have h2 : 0 < -z' i0 / x i0 := div_pos (by linarith only [hi0_neg]) (hx_pos i0)
    linarith only [h1, h2]
  have hρ_ge : ∀ i, 0 ≤ ρ * x i + z' i := fun i => by
    have h1 : -z' i / x i ≤ ρ := hj0_max i (mem_univ i)
    rw [div_le_iff₀ (hx_pos i)] at h1; linarith only [h1]
  have hzero_j0 : ρ * x j0 + z' j0 = 0 := by
    dsimp only [ρ]; rw [div_mul_cancel₀ _ (hx_pos j0).ne']; ring
  -- Check if `ρ x + z' = 0` identically (in which case `z' = -ρ x` and `Lform x > 0`!).
  by_cases hall_z : ∀ i, ρ * x i + z' i = 0
  · have hz_eq : z' = fun i => -ρ * x i := funext fun i => by linarith only [hall_z i]
    have hsc : D.Lform q z' = ρ ^ 2 * D.Lform q x := by
      rw [hz_eq]; unfold Lform gapQuad gapSum outSum
      have hg : ∀ i, ∑ j ∈ D.gapSet i, (-ρ * x j) = -ρ * ∑ j ∈ D.gapSet i, x j := fun _ => (Finset.mul_sum _ _ _).symm
      have ho : ∀ i, ∑ j ∈ D.out i, (-ρ * x j) = -ρ * ∑ j ∈ D.out i, x j := fun _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hg, ho]
      rw [Finset.mul_sum, Finset.mul_sum]; ring_nf
      rw [Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
    have hLx_pos : 0 < D.Lform q x := by
      unfold Lform
      by_cases hG : 0 < D.gapQuad x
      · exact add_pos_of_pos_of_nonneg (mul_pos hqh_pos hG)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      · have hG0 : D.gapQuad x = 0 := le_antisymm (le_of_not_gt hG)
          (Finset.sum_nonneg fun i _ => mul_nonneg (hx_pos i).le (Finset.sum_nonneg fun _ _ => (hx_pos _).le))
        -- If `gapQuad x = 0` and `x > 0`, `D` has no gaps; if also `outSum x = 0`, `|V| = 1` (contradicting `δ > 0`!).
        by_cases hAx : ∃ i, D.outSum x i ≠ 0
        · obtain ⟨i1, hi1⟩ := hAx
          have hs_pos : 0 < ∑ i : V, (D.outSum x i) ^ 2 :=
            lt_of_lt_of_le (sq_pos_of_ne_zero hi1)
              (Finset.single_le_sum (f := fun i => (D.outSum x i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i1))
          rw [hG0, mul_zero, zero_add]; exact mul_pos (sq_pos_of_pos (by linarith)) hs_pos
        · push Not at hAx
          exfalso
          have h1 : ∀ i, y i = 1 := fun i => by rw [hy_eq i, hAx i, mul_zero, sub_zero, max_eq_right (by norm_num)]
          have hsum_y : (1 : ℝ) ≤ ∑ i : V, y i := by
            simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Fintype.card_pos (α := V)
          linarith only [hY, hδ_pos, hsum_y]
    rw [hsc]; exact mul_pos (sq_pos_of_pos hρ_pos) hLx_pos
  · -- Otherwise `univ \ {j0}` is nonempty and proper, so apply `signed_boundary_test` with `b = 0`!
    push Not at hall_z
    obtain ⟨k0, hk0⟩ := hall_z
    have hkne : k0 ≠ j0 := fun heq => hk0 (heq ▸ hzero_j0)
    have hUne : (univ \ ({j0} : Finset V)).Nonempty :=
      ⟨k0, Finset.mem_sdiff.mpr ⟨mem_univ k0, by simp [hkne]⟩⟩
    have hUprop : univ \ ({j0} : Finset V) ≠ univ := fun heq => by
      have hm : j0 ∈ univ \ ({j0} : Finset V) := by rw [heq]; exact mem_univ j0
      simp at hm
    have hbt := signed_boundary_test hq D hy_eq hs_eq hstat hY z' 0 ρ le_rfl hρ_pos.le hρ_ge
      {j0} (by simpa using hzero_j0) (hproper _ hUne hUprop)
    have hR_nn : 0 ≤ ∑ i ∈ ({j0} : Finset V),
        (if 0 < y i then (ρ * y i + (0 - (q : ℝ) * D.outSum z' i)) ^ 2
         else (max 0 (0 - (q : ℝ) * D.outSum z' i)) ^ 2) := by
      simp only [Finset.sum_singleton]; split_ifs <;> exact sq_nonneg _
    have hsum_le : (∑ i : V, if 0 < y i then (0 - (q : ℝ) * D.outSum z' i) ^ 2
          else (max 0 (0 - (q : ℝ) * D.outSum z' i)) ^ 2) ≤
        (q : ℝ) ^ 2 * ∑ i : V, (D.outSum z' i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · ring_nf; exact le_rfl
      · by_cases h : 0 ≤ 0 - (q : ℝ) * D.outSum z' i
        · rw [max_eq_right h]; ring_nf; exact le_rfl
        · rw [max_eq_left (le_of_not_ge h)]; norm_num; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    unfold Lform
    have hpos : 0 < δ * (ρ ^ 2 + 2 * ρ * 0) := by
      have : δ * (ρ ^ 2 + 2 * ρ * 0) = δ * ρ ^ 2 := by ring
      rw [this]; exact mul_pos hδ_pos (sq_pos_of_pos hρ_pos)
    linarith only [hbt, hR_nn, hsum_le, hpos]

/-- **Turn 24 §7 Exact Spectral Identity on `1⊥`:**
For EVERY `z : V → ℝ` with `∑ z = 0` and EVERY `q ≥ 3` (`h = q - 2`):
`h² * L_D(z) = ‖(q h A - I) z‖₂² - (q h + 1) * ‖z‖₂²`. -/
theorem exact_spectral_identity_on_orth {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) {z : V → ℝ} (hz_sum : ∑ i : V, z i = 0) :
    let h : ℝ := (q : ℝ) - 2
    h ^ 2 * D.Lform q z =
      (∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2) -
        ((q : ℝ) * h + 1) * ∑ i : V, (z i) ^ 2 := by
  intro h
  have hh_ne : h ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hG : D.gapQuad z = -(∑ i : V, (z i) ^ 2) - 2 * ∑ i : V, z i * D.outSum z i := by
    have := D.gapQuad_eq_sq_sub z; rw [hz_sum] at this; linarith only [this]
  have hsq : ∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2 =
      ((q : ℝ) * h) ^ 2 * (∑ i : V, (D.outSum z i) ^ 2) -
      2 * (q : ℝ) * h * (∑ i : V, z i * D.outSum z i) + ∑ i : V, (z i) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => show ((q : ℝ) * h * D.outSum z i - z i) ^ 2 =
          ((q : ℝ) * h) ^ 2 * (D.outSum z i) ^ 2 -
          2 * (q : ℝ) * h * (z i * D.outSum z i) + (z i) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold Lform; rw [hG, hsq]
  change h ^ 2 * ((q : ℝ) / h * (-(∑ i : V, (z i) ^ 2) - 2 * ∑ i : V, z i * D.outSum z i) +
      (q : ℝ) ^ 2 * ∑ i : V, (D.outSum z i) ^ 2) = _
  field_simp [hh_ne]; ring

/-- **Pure-Graph Spectral Expansion & Singular-Value Floor on `1⊥`:**
Whenever `L_D` is strictly positive definite, EVERY nonzero `z ∈ 1⊥` satisfies:
1. `√(q h + 1) * ‖z‖₂ < ‖(q h A - I) z‖₂` (at `q = 3`: `2 ‖z‖₂ < ‖(3 A - I) z‖₂`),
2. `((√(q h + 1) - 1) / (q h)) * ‖z‖₂ < ‖A z‖₂` (at `q = 3`: `(1/3) ‖z‖₂ < ‖A z‖₂`, so `ker(A) ∩ 1⊥ = {0}`!). -/
theorem spectral_and_singular_value_floor_on_orth {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    (hPD : ∀ z : V → ℝ, z ≠ 0 → 0 < D.Lform q z)
    {z : V → ℝ} (hz_ne : z ≠ 0) (hz_sum : ∑ i : V, z i = 0) :
    let h : ℝ := (q : ℝ) - 2
    let nz : ℝ := Real.sqrt (∑ i : V, (z i) ^ 2)
    let nAz : ℝ := Real.sqrt (∑ i : V, (D.outSum z i) ^ 2)
    Real.sqrt ((q : ℝ) * h + 1) * nz < Real.sqrt (∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2) ∧
    ((Real.sqrt ((q : ℝ) * h + 1) - 1) / ((q : ℝ) * h)) * nz < nAz := by
  intro h nz nAz
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by linarith
  have hqh_pos : 0 < (q : ℝ) * h := mul_pos (by linarith) hh_pos
  have hid := exact_spectral_identity_on_orth hq D hz_sum
  have hpos : 0 < h ^ 2 * D.Lform q z := mul_pos (sq_pos_of_pos hh_pos) (hPD z hz_ne)
  have hlt_sq : ((q : ℝ) * h + 1) * (∑ i : V, (z i) ^ 2) <
      ∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2 := by
    dsimp only at hid; linarith only [hid, hpos]
  have hz2_nn : 0 ≤ ∑ i : V, (z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpart1 : Real.sqrt ((q : ℝ) * h + 1) * nz <
      Real.sqrt (∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2) := by
    have hl : (Real.sqrt ((q : ℝ) * h + 1) * nz) ^ 2 = ((q : ℝ) * h + 1) * ∑ i : V, (z i) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [hqh_pos]), Real.sq_sqrt hz2_nn]
    have hr := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg ((q : ℝ) * h * D.outSum z i - z i))
    have hnn_l : 0 ≤ Real.sqrt ((q : ℝ) * h + 1) * nz :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hnn_r : 0 ≤ Real.sqrt (∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2) := Real.sqrt_nonneg _
    nlinarith only [hlt_sq, hl, hr, hnn_l, hnn_r]
  -- Triangle inequality: `‖(qh A - I) z‖₂ ≤ qh ‖A z‖₂ + ‖z‖₂`.
  have htri : Real.sqrt (∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2) ≤ (q : ℝ) * h * nAz + nz := by
    have hcs : ∑ i : V, (-(D.outSum z i) * z i) ≤ nAz * nz := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => -D.outSum z i) z
      have he : ∑ i : V, (-D.outSum z i) ^ 2 = ∑ i : V, (D.outSum z i) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [he] at h1
      have hr : (nAz * nz) ^ 2 = (∑ i : V, (D.outSum z i) ^ 2) * ∑ i : V, (z i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt hz2_nn]
      have hnn_p : 0 ≤ nAz * nz := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [h1, hr, hnn_p]
    have hsq : ∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2 ≤ ((q : ℝ) * h * nAz + nz) ^ 2 := by
      have hexp : ∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2 =
          ((q : ℝ) * h) ^ 2 * (∑ i : V, (D.outSum z i) ^ 2) +
          2 * (q : ℝ) * h * (∑ i : V, -(D.outSum z i) * z i) + ∑ i : V, (z i) ^ 2 := by
        rw [Finset.sum_congr rfl fun i _ => show ((q : ℝ) * h * D.outSum z i - z i) ^ 2 =
              ((q : ℝ) * h) ^ 2 * (D.outSum z i) ^ 2 +
              2 * (q : ℝ) * h * (-(D.outSum z i) * z i) + (z i) ^ 2 by ring,
          Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hnAz2 : nAz ^ 2 = ∑ i : V, (D.outSum z i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hnz2 : nz ^ 2 = ∑ i : V, (z i) ^ 2 := Real.sq_sqrt hz2_nn
      nlinarith only [hexp, hnAz2, hnz2, hcs, hqh_pos]
    have hr := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg ((q : ℝ) * h * D.outSum z i - z i))
    have hnn_l : 0 ≤ Real.sqrt (∑ i : V, ((q : ℝ) * h * D.outSum z i - z i) ^ 2) := Real.sqrt_nonneg _
    have hnn_r : 0 ≤ (q : ℝ) * h * nAz + nz :=
      add_nonneg (mul_nonneg hqh_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    nlinarith only [hsq, hr, hnn_l, hnn_r]
  have hpart2 : ((Real.sqrt ((q : ℝ) * h + 1) - 1) / ((q : ℝ) * h)) * nz < nAz := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hqh_pos]
    linarith only [hpart1, htri]
  exact ⟨hpart1, hpart2⟩

/-- **Turn 24 §7 Anti-Expander Cut Inequality:**
Whenever `L_D` is strictly positive definite, EVERY nonempty proper subset `S ⊂ V`
(`k = |S|, n = |V|`) satisfies BOTH:
1. `n k (n - k) < h q ∑_i (n d_S^+(i) - k d^+(i))² + 2 k (n - k) (e(S, Sᶜ) + e(Sᶜ, S))`,
2. `((√(q h + 1) - 1) / (q h))² * n k (n - k) < ∑_i (n d_S^+(i) - k d^+(i))²`. -/
theorem anti_expander_cut_inequality {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    (hPD : ∀ z : V → ℝ, z ≠ 0 → 0 < D.Lform q z)
    (S : Finset V) (hSne : S.Nonempty) (hSprop : S ≠ univ) :
    let h : ℝ := (q : ℝ) - 2
    let n : ℝ := (Fintype.card V : ℝ)
    let k : ℝ := (S.card : ℝ)
    let dS (i : V) : ℝ := ((D.out i ∩ S).card : ℝ)
    let eSC : ℝ := ∑ i ∈ S, ((D.out i \ S).card : ℝ)
    let eCS : ℝ := ∑ i ∈ univ \ S, ((D.out i ∩ S).card : ℝ)
    n * k * (n - k) <
      h * (q : ℝ) * (∑ i : V, (n * dS i - k * ((D.out i).card : ℝ)) ^ 2) +
        2 * k * (n - k) * (eSC + eCS) ∧
    ((Real.sqrt ((q : ℝ) * h + 1) - 1) / ((q : ℝ) * h)) ^ 2 * (n * k * (n - k)) <
      ∑ i : V, (n * dS i - k * ((D.out i).card : ℝ)) ^ 2 := by
  intro h n k dS eSC eCS
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let Sc : Finset V := univ \ S
  let z (i : V) : ℝ := if i ∈ S then n - k else -k
  have hcard_Sc : (Sc.card : ℝ) = n - k := by
    dsimp only [Sc, n, k]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ S)]
  have hdisj_S : Disjoint S Sc :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
  have hunion_S : S ∪ Sc = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hz_sum : ∑ i : V, z i = 0 := by
    have hsp := Finset.sum_union (s₁ := S) (s₂ := Sc) (f := z) hdisj_S
    rw [hunion_S] at hsp
    have h1 : ∑ i ∈ S, z i = k * (n - k) := by
      have : ∑ i ∈ S, z i = ∑ _i ∈ S, (n - k) := Finset.sum_congr rfl fun i hi => by simp [z, hi]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Sc, z i = (n - k) * (-k) := by
      have : ∑ i ∈ Sc, z i = ∑ _i ∈ Sc, (-k) :=
        Finset.sum_congr rfl fun i hi => by simp [z, (Finset.mem_sdiff.mp hi).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, hcard_Sc]
    linarith only [hsp, h1, h2]
  have hz2 : ∑ i : V, (z i) ^ 2 = n * k * (n - k) := by
    have hsp := Finset.sum_union (s₁ := S) (s₂ := Sc) (f := fun i => (z i) ^ 2) hdisj_S
    rw [hunion_S] at hsp
    have h1 : ∑ i ∈ S, (z i) ^ 2 = k * (n - k) ^ 2 := by
      have : ∑ i ∈ S, (z i) ^ 2 = ∑ _i ∈ S, (n - k) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by simp [z, hi]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Sc, (z i) ^ 2 = (n - k) * k ^ 2 := by
      have : ∑ i ∈ Sc, (z i) ^ 2 = ∑ _i ∈ Sc, k ^ 2 :=
        Finset.sum_congr rfl fun i hi => by simp [z, (Finset.mem_sdiff.mp hi).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, hcard_Sc]
    rw [hsp, h1, h2]; ring
  have hk_lt_n : k < n := by
    have hlt : S.card < Fintype.card V :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSprop⟩)
    dsimp only [k, n]; exact_mod_cast hlt
  have hk_pos : 0 < k := by dsimp only [k]; exact_mod_cast Finset.card_pos.mpr hSne
  have hz_ne : z ≠ 0 := by
    intro h0; obtain ⟨s, hs⟩ := hSne
    have h1 := congrFun h0 s; simp [z, hs] at h1; linarith only [h1, hk_lt_n]
  have ho : ∀ i : V, D.outSum z i = n * dS i - k * ((D.out i).card : ℝ) := fun i => by
    unfold outSum; dsimp only [z, dS]
    have hpt : ∀ j : V, (if j ∈ S then n - k else -k) = (if j ∈ S then n else 0) - k := fun j => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : (D.out i).filter (· ∈ S) = D.out i ∩ S := by ext j; simp
    rw [hf]; ring
  -- Part 1: exact gap quadratic upper bound `zᵀ F z ≤ 2 k (n - k) (eSC + eCS) - n k (n - k)`.
  have hgap_le : D.gapQuad z ≤ 2 * k * (n - k) * (eSC + eCS) - n * k * (n - k) := by
    let fSS : ℝ := ∑ i ∈ S, ((D.gapSet i ∩ S).card : ℝ)
    let fCC : ℝ := ∑ i ∈ Sc, ((D.gapSet i ∩ Sc).card : ℝ)
    let fSC : ℝ := ∑ i ∈ S, ((D.gapSet i \ S).card : ℝ)
    let fCS : ℝ := ∑ i ∈ Sc, ((D.gapSet i ∩ S).card : ℝ)
    let eSS : ℝ := ∑ i ∈ S, ((D.out i ∩ S).card : ℝ)
    let eCC : ℝ := ∑ i ∈ Sc, ((D.out i \ S).card : ℝ)
    have hsplit_F : D.gapQuad z =
        (n - k) ^ 2 * fSS + k ^ 2 * fCC - k * (n - k) * (fSC + fCS) := by
      unfold gapQuad
      have hsp := Finset.sum_union (s₁ := S) (s₂ := Sc) (f := fun i => z i * D.gapSum z i) hdisj_S
      rw [hunion_S] at hsp
      have hrow : ∀ i : V, D.gapSum z i =
          (n - k) * ((D.gapSet i ∩ S).card : ℝ) - k * ((D.gapSet i \ S).card : ℝ) := fun i => by
        unfold gapSum; dsimp only [z]
        have hs1 := Finset.sum_union (s₁ := D.gapSet i ∩ S) (s₂ := D.gapSet i \ S)
          (f := fun j => if j ∈ S then n - k else -k)
          (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
        have hu : (D.gapSet i ∩ S) ∪ (D.gapSet i \ S) = D.gapSet i := by
          ext j; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        conv_lhs => rw [← hu]
        rw [hs1]
        have ha : ∑ j ∈ D.gapSet i ∩ S, (if j ∈ S then n - k else -k) =
            ((D.gapSet i ∩ S).card : ℝ) * (n - k) := by
          have : ∑ j ∈ D.gapSet i ∩ S, (if j ∈ S then n - k else -k) =
              ∑ _j ∈ D.gapSet i ∩ S, (n - k) :=
            Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_inter.mp hj).2]
          rw [this, Finset.sum_const, nsmul_eq_mul]
        have hb : ∑ j ∈ D.gapSet i \ S, (if j ∈ S then n - k else -k) =
            ((D.gapSet i \ S).card : ℝ) * (-k) := by
          have : ∑ j ∈ D.gapSet i \ S, (if j ∈ S then n - k else -k) =
              ∑ _j ∈ D.gapSet i \ S, (-k) :=
            Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
          rw [this, Finset.sum_const, nsmul_eq_mul]
        rw [ha, hb]; ring
      have hS_sum : ∑ i ∈ S, z i * D.gapSum z i = (n - k) ^ 2 * fSS - k * (n - k) * fSC := by
        rw [Finset.sum_congr rfl fun i hi => show z i * D.gapSum z i =
              (n - k) ^ 2 * ((D.gapSet i ∩ S).card : ℝ) - k * (n - k) * ((D.gapSet i \ S).card : ℝ) by
            rw [show z i = n - k by simp [z, hi], hrow i]; ring,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hC_sum : ∑ i ∈ Sc, z i * D.gapSum z i = k ^ 2 * fCC - k * (n - k) * fCS := by
        rw [Finset.sum_congr rfl fun i hi => show z i * D.gapSum z i =
              k ^ 2 * ((D.gapSet i \ S).card : ℝ) - k * (n - k) * ((D.gapSet i ∩ S).card : ℝ) by
            rw [show z i = -k by simp [z, (Finset.mem_sdiff.mp hi).2], hrow i]; ring,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2; dsimp only [fCC]
        exact Finset.sum_congr rfl fun i _ => by
          congr 2; ext j; simp only [Sc, mem_inter, mem_sdiff, mem_univ, true_and]
      rw [hsp, hS_sum, hC_sum]; ring
    have hfCS_eq : fCS = fSC := by
      dsimp only [fCS, fSC]
      have h1 : ∀ s t : Finset V, ∑ i ∈ s, ((D.gapSet i ∩ t).card : ℝ) =
          ∑ i ∈ s, ∑ j ∈ t, if j ∈ D.gapSet i then (1 : ℝ) else 0 := fun s t =>
        Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext j; simp [and_comm]
      have hsc : ∀ i : V, D.gapSet i \ S = D.gapSet i ∩ Sc := fun i => by
        ext j; simp [Sc]
      simp_rw [hsc]
      rw [h1 Sc S, h1 S Sc, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [D.gapSet_symm]
    have hSS_id : fSS + 2 * eSS = k * (k - 1) := by
      have hpt : ∀ i ∈ S, (D.gapSet i ∩ S).card + (D.out i ∩ S).card + (D.inn i ∩ S).card = S.card - 1 := by
        intro i hi
        have hd1 : Disjoint (D.gapSet i ∩ S) (D.out i ∩ S) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            ((mem_gapSet D).mp (Finset.mem_inter.mp h1).1).2.1 (Finset.mem_inter.mp h2).1
        have hd2 : Disjoint ((D.gapSet i ∩ S) ∪ (D.out i ∩ S)) (D.inn i ∩ S) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => by
            rcases Finset.mem_union.mp h1 with h1 | h1
            · exact ((mem_gapSet D).mp (Finset.mem_inter.mp h1).1).2.2 ((mem_inn D).mp (Finset.mem_inter.mp h2).1)
            · exact D.oriented i _ (Finset.mem_inter.mp h1).1 ((mem_inn D).mp (Finset.mem_inter.mp h2).1)
        have hu : (D.gapSet i ∩ S) ∪ (D.out i ∩ S) ∪ (D.inn i ∩ S) = S.erase i := by
          ext j; simp only [mem_union, mem_inter, mem_gapSet, mem_inn, mem_erase]
          constructor
          · rintro ((⟨⟨hne, _, _⟩, hjS⟩ | ⟨ho, hjS⟩) | ⟨hi', hjS⟩)
            · exact ⟨hne, hjS⟩
            · exact ⟨fun h => D.loopless i (h ▸ ho), hjS⟩
            · exact ⟨fun h => D.loopless i (h ▸ hi'), hjS⟩
          · rintro ⟨hne, hjS⟩
            by_cases h1 : j ∈ D.out i
            · exact Or.inl (Or.inr ⟨h1, hjS⟩)
            · by_cases h2 : i ∈ D.out j
              · exact Or.inr ⟨h2, hjS⟩
              · exact Or.inl (Or.inl ⟨⟨hne, h1, h2⟩, hjS⟩)
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_erase_of_mem hi] at hc
        exact hc
      have hsym : ∑ i ∈ S, (D.inn i ∩ S).card = ∑ i ∈ S, (D.out i ∩ S).card := by
        have h1 : ∀ i : V, (D.inn i ∩ S).card = ∑ j ∈ S, if i ∈ D.out j then 1 else 0 := fun i => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext j; simp [mem_inn, and_comm]
        have h2 : ∀ j : V, (D.out j ∩ S).card = ∑ i ∈ S, if i ∈ D.out j then 1 else 0 := fun j => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext i; simp [and_comm]
        simp_rw [h1, h2]; exact Finset.sum_comm
      have hsum_nat : (∑ i ∈ S, (D.gapSet i ∩ S).card) + 2 * (∑ i ∈ S, (D.out i ∩ S).card) =
          S.card * (S.card - 1) := by
        have := Finset.sum_congr rfl hpt
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at this
        omega
      have hsr : ((S.card * (S.card - 1) : ℕ) : ℝ) = k * (k - 1) := by
        dsimp only [k]; rw [Nat.cast_mul, Nat.cast_sub (Finset.card_pos.mpr hSne)]; norm_num
      have hcast : fSS + 2 * eSS = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
        dsimp only [fSS, eSS]; exact_mod_cast hsum_nat
      linarith only [hcast, hsr]
    have hCC_id : fCC + 2 * eCC = (n - k) * (n - k - 1) := by
      have hSc_ne : Sc.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp; apply hSprop; ext i; simp only [mem_univ, iff_true]
        by_contra hni; have : i ∈ Sc := Finset.mem_sdiff.mpr ⟨mem_univ i, hni⟩
        rw [hemp] at this; simp at this
      have hpt : ∀ i ∈ Sc, (D.gapSet i ∩ Sc).card + (D.out i ∩ Sc).card + (D.inn i ∩ Sc).card = Sc.card - 1 := by
        intro i hi
        have hd1 : Disjoint (D.gapSet i ∩ Sc) (D.out i ∩ Sc) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            ((mem_gapSet D).mp (Finset.mem_inter.mp h1).1).2.1 (Finset.mem_inter.mp h2).1
        have hd2 : Disjoint ((D.gapSet i ∩ Sc) ∪ (D.out i ∩ Sc)) (D.inn i ∩ Sc) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => by
            rcases Finset.mem_union.mp h1 with h1 | h1
            · exact ((mem_gapSet D).mp (Finset.mem_inter.mp h1).1).2.2 ((mem_inn D).mp (Finset.mem_inter.mp h2).1)
            · exact D.oriented i _ (Finset.mem_inter.mp h1).1 ((mem_inn D).mp (Finset.mem_inter.mp h2).1)
        have hu : (D.gapSet i ∩ Sc) ∪ (D.out i ∩ Sc) ∪ (D.inn i ∩ Sc) = Sc.erase i := by
          ext j; simp only [mem_union, mem_inter, mem_gapSet, mem_inn, mem_erase]
          constructor
          · rintro ((⟨⟨hne, _, _⟩, hjS⟩ | ⟨ho, hjS⟩) | ⟨hi', hjS⟩)
            · exact ⟨hne, hjS⟩
            · exact ⟨fun h => D.loopless i (h ▸ ho), hjS⟩
            · exact ⟨fun h => D.loopless i (h ▸ hi'), hjS⟩
          · rintro ⟨hne, hjS⟩
            by_cases h1 : j ∈ D.out i
            · exact Or.inl (Or.inr ⟨h1, hjS⟩)
            · by_cases h2 : i ∈ D.out j
              · exact Or.inr ⟨h2, hjS⟩
              · exact Or.inl (Or.inl ⟨⟨hne, h1, h2⟩, hjS⟩)
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_erase_of_mem hi] at hc
        exact hc
      have hsym : ∑ i ∈ Sc, (D.inn i ∩ Sc).card = ∑ i ∈ Sc, (D.out i ∩ Sc).card := by
        have h1 : ∀ i : V, (D.inn i ∩ Sc).card = ∑ j ∈ Sc, if i ∈ D.out j then 1 else 0 := fun i => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext j; simp [mem_inn, and_comm]
        have h2 : ∀ j : V, (D.out j ∩ Sc).card = ∑ i ∈ Sc, if i ∈ D.out j then 1 else 0 := fun j => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext i; simp [and_comm]
        simp_rw [h1, h2]; exact Finset.sum_comm
      have hsum_nat : (∑ i ∈ Sc, (D.gapSet i ∩ Sc).card) + 2 * (∑ i ∈ Sc, (D.out i ∩ Sc).card) =
          Sc.card * (Sc.card - 1) := by
        have := Finset.sum_congr rfl hpt
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at this
        omega
      have hsr : ((Sc.card * (Sc.card - 1) : ℕ) : ℝ) = (n - k) * (n - k - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (Finset.card_pos.mpr hSc_ne), hcard_Sc]; norm_num
      have heCC_eq : eCC = ∑ i ∈ Sc, ((D.out i ∩ Sc).card : ℝ) :=
        Finset.sum_congr rfl fun i _ => by congr 2; ext j; simp [Sc]
      have hcast : fCC + 2 * eCC = ((Sc.card * (Sc.card - 1) : ℕ) : ℝ) := by
        rw [heCC_eq]; dsimp only [fCC]; exact_mod_cast hsum_nat
      linarith only [hcast, hsr]
    have hSC_id : fSC + eSC + eCS = k * (n - k) := by
      have hpt : ∀ i ∈ S, (D.gapSet i \ S).card + (D.out i \ S).card + (D.inn i \ S).card = Sc.card := by
        intro i hi
        have hd1 : Disjoint (D.gapSet i \ S) (D.out i \ S) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            ((mem_gapSet D).mp (Finset.mem_sdiff.mp h1).1).2.1 (Finset.mem_sdiff.mp h2).1
        have hd2 : Disjoint ((D.gapSet i \ S) ∪ (D.out i \ S)) (D.inn i \ S) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => by
            rcases Finset.mem_union.mp h1 with h1 | h1
            · exact ((mem_gapSet D).mp (Finset.mem_sdiff.mp h1).1).2.2 ((mem_inn D).mp (Finset.mem_sdiff.mp h2).1)
            · exact D.oriented i _ (Finset.mem_sdiff.mp h1).1 ((mem_inn D).mp (Finset.mem_sdiff.mp h2).1)
        have hu : (D.gapSet i \ S) ∪ (D.out i \ S) ∪ (D.inn i \ S) = Sc := by
          ext j; simp only [Sc, mem_union, mem_sdiff, mem_gapSet, mem_inn, mem_univ, true_and]
          constructor
          · rintro ((⟨_, hnj⟩ | ⟨_, hnj⟩) | ⟨_, hnj⟩) <;> exact hnj
          · intro hnj
            have hne : j ≠ i := fun h => hnj (h ▸ hi)
            by_cases h1 : j ∈ D.out i
            · exact Or.inl (Or.inr ⟨h1, hnj⟩)
            · by_cases h2 : i ∈ D.out j
              · exact Or.inr ⟨h2, hnj⟩
              · exact Or.inl (Or.inl ⟨⟨hne, h1, h2⟩, hnj⟩)
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc; exact hc
      have hsym : ∑ i ∈ S, (D.inn i \ S).card = ∑ j ∈ Sc, (D.out j ∩ S).card := by
        have h1 : ∀ i : V, (D.inn i \ S).card = ∑ j ∈ Sc, if i ∈ D.out j then 1 else 0 := fun i => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext j; simp [Sc, mem_inn, and_comm]
        have h2 : ∀ j : V, (D.out j ∩ S).card = ∑ i ∈ S, if i ∈ D.out j then 1 else 0 := fun j => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext i; simp [and_comm]
        simp_rw [h1, h2]; exact Finset.sum_comm
      have hsum_nat : (∑ i ∈ S, (D.gapSet i \ S).card) + (∑ i ∈ S, (D.out i \ S).card) +
          (∑ j ∈ Sc, (D.out j ∩ S).card) = S.card * Sc.card := by
        have := Finset.sum_congr rfl hpt
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsym] at this; exact this
      have hcast : fSC + eSC + eCS = ((S.card * Sc.card : ℕ) : ℝ) := by
        dsimp only [fSC, eSC, eCS]; exact_mod_cast hsum_nat
      rw [hcast, Nat.cast_mul, hcard_Sc]
    have heSS_nn : 0 ≤ eSS := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have heCC_nn : 0 ≤ eCC := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hgap_exact : D.gapQuad z = 2 * k * (n - k) * (eSC + eCS) - n * k * (n - k) -
        2 * (n - k) ^ 2 * eSS - 2 * k ^ 2 * eCC := by
      rw [hsplit_F, hfCS_eq]
      linear_combination (n - k) ^ 2 * hSS_id + k ^ 2 * hCC_id - 2 * k * (n - k) * hSC_id
    nlinarith only [hgap_exact, heSS_nn, heCC_nn, sq_nonneg (n - k), sq_nonneg k]
  have hpart1 : n * k * (n - k) <
      h * (q : ℝ) * (∑ i : V, (n * dS i - k * ((D.out i).card : ℝ)) ^ 2) +
        2 * k * (n - k) * (eSC + eCS) := by
    have hpos := hPD z hz_ne
    unfold Lform at hpos
    simp_rw [ho] at hpos
    have hm := mul_lt_mul_of_pos_left hpos (show 0 < h / (q : ℝ) from div_pos hh_pos hq_pos)
    rw [mul_zero] at hm
    have hsimp : h / (q : ℝ) * ((q : ℝ) / h * D.gapQuad z +
          (q : ℝ) ^ 2 * ∑ i : V, (n * dS i - k * ((D.out i).card : ℝ)) ^ 2) =
        D.gapQuad z + h * (q : ℝ) * ∑ i : V, (n * dS i - k * ((D.out i).card : ℝ)) ^ 2 := by
      field_simp [hh_pos.ne', hq_pos.ne']
    rw [hsimp] at hm
    linarith only [hm, hgap_le]
  have hpart2 : ((Real.sqrt ((q : ℝ) * h + 1) - 1) / ((q : ℝ) * h)) ^ 2 * (n * k * (n - k)) <
      ∑ i : V, (n * dS i - k * ((D.out i).card : ℝ)) ^ 2 := by
    have hsv := (spectral_and_singular_value_floor_on_orth hq D hPD hz_ne hz_sum).2
    have hcoef_nn : 0 ≤ (Real.sqrt ((q : ℝ) * h + 1) - 1) / ((q : ℝ) * h) := by
      refine div_nonneg ?_ (mul_pos hq_pos hh_pos).le
      have h1 : (1 : ℝ) ≤ Real.sqrt ((q : ℝ) * h + 1) := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (q : ℝ) * h + 1 by linarith only [mul_pos hq_pos hh_pos])
        simpa using this
      linarith only [h1]
    have hsq := pow_lt_pow_left₀ hsv (mul_nonneg hcoef_nn (Real.sqrt_nonneg _)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hz2] at hsq
    simpa only [ho] using hsq
  exact ⟨hpart1, hpart2⟩

/-- **Turn 24 §7 (`G_mat` Proper Principal PSD & `S < 0 ⇒ a > 0`):**
At any ordinary stationary threshold failure `x > 0` (`δ > 0`) with valid proper deletions:
1. For every `z : V → ℝ` and `b ≥ 0`, if `∃ i, z i = 0`, then `0 ≤ Lform q D z - 2 q b ∑ (Az)_i + (n - 1) b²`!
2. If `a = q L⁻¹ v` satisfies `S = n - 1 - q² vᵀ L⁻¹ v < 0`, then `∀ i, 0 < a i`! -/
theorem G_mat_proper_principal_psd_and_schur_neg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x y s : V → ℝ} {δ : ℝ}
    (hx_pos : ∀ i, 0 < x i) (hδ_pos : 0 < δ)
    (hy_eq : ∀ i, y i = max 0 (1 - (q : ℝ) * D.outSum x i))
    (hs_eq : ∀ i, s i = max 0 ((q : ℝ) * D.outSum x i - 1))
    (hstat : ∀ i, D.gapSum x i = ((q : ℝ) - 2) * D.inSum y i)
    (hY : ∑ i : V, y i = 1 - δ)
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ univ → (D.induced S).SatisfiesThreshold q) :
    (∀ z : V → ℝ, ∀ b : ℝ, (∃ i : V, z i = 0) →
      0 ≤ D.Lform q z - 2 * (q : ℝ) * b * (∑ i : V, D.outSum z i) +
        ((Fintype.card V : ℝ) - 1) * b ^ 2) ∧
    (∀ a : V → ℝ,
      (∀ i, (D.Lmat q *ᵥ a) i = (q : ℝ) * D.inSum (fun _ => 1) i) →
      ((Fintype.card V : ℝ) - 1) - (q : ℝ) * (∑ i : V, a i * D.inSum (fun _ => 1) i) < 0 →
      ∀ i : V, 0 < a i) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hG_eq : ∀ z : V → ℝ, ∀ b : ℝ,
      (∑ i : V, (b - (q : ℝ) * D.outSum z i) ^ 2) + ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad z - b ^ 2 =
      D.Lform q z - 2 * (q : ℝ) * b * (∑ i : V, D.outSum z i) +
        ((Fintype.card V : ℝ) - 1) * b ^ 2 := fun z b => by
    unfold Lform
    rw [Finset.sum_congr rfl fun i _ => show (b - (q : ℝ) * D.outSum z i) ^ 2 =
          b ^ 2 - 2 * (q : ℝ) * b * D.outSum z i + (q : ℝ) ^ 2 * (D.outSum z i) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hpart1 : ∀ z : V → ℝ, ∀ b : ℝ, (∃ i : V, z i = 0) →
      0 ≤ D.Lform q z - 2 * (q : ℝ) * b * (∑ i : V, D.outSum z i) +
        ((Fintype.card V : ℝ) - 1) * b ^ 2 := by
    intro z b ⟨i0, hi0⟩
    by_cases hz0 : z = 0
    · rw [hz0]; unfold Lform gapQuad gapSum outSum; simp
      have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      nlinarith only [hc, sq_nonneg b]
    · -- Replace `(z, b)` by `(-z, -b)` if `b < 0` (leaves the quadratic form unchanged!).
      have hsign : ∃ z' : V → ℝ, ∃ b' : ℝ, 0 ≤ b' ∧ z' i0 = 0 ∧ z' ≠ 0 ∧
          D.Lform q z' - 2 * (q : ℝ) * b' * (∑ i : V, D.outSum z' i) +
            ((Fintype.card V : ℝ) - 1) * b' ^ 2 =
          D.Lform q z - 2 * (q : ℝ) * b * (∑ i : V, D.outSum z i) +
            ((Fintype.card V : ℝ) - 1) * b ^ 2 := by
        by_cases hb : 0 ≤ b
        · exact ⟨z, b, hb, hi0, hz0, rfl⟩
        · refine ⟨fun i => -z i, -b, by linarith only [hb], by simp [hi0],
            fun h => hz0 (funext fun i => by have := congrFun h i; simp at this; exact this), ?_⟩
          have hL : D.Lform q (fun i => -z i) = D.Lform q z := by
            unfold Lform gapQuad gapSum outSum
            simp_rw [Finset.sum_neg_distrib]; ring
          have hO : ∑ i : V, D.outSum (fun j => -z j) i = -(∑ i : V, D.outSum z i) := by
            unfold outSum; simp_rw [Finset.sum_neg_distrib]
          rw [hL, hO]; ring
      obtain ⟨z', b', hb', hi0', hz0', heq⟩ := hsign
      rw [← heq, ← hG_eq z' b']
      obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image univ (fun i => -z' i / x i) Finset.univ_nonempty
      set ρ : ℝ := -z' j0 / x j0
      have hρ_nn : 0 ≤ ρ := by
        have h1 : -z' i0 / x i0 ≤ ρ := hj0_max i0 (mem_univ i0)
        simpa [hi0'] using h1
      have hρ_ge : ∀ i, 0 ≤ ρ * x i + z' i := fun i => by
        have h1 : -z' i / x i ≤ ρ := hj0_max i (mem_univ i)
        rw [div_le_iff₀ (hx_pos i)] at h1; linarith only [h1]
      have hzero_j0 : ρ * x j0 + z' j0 = 0 := by
        dsimp only [ρ]; rw [div_mul_cancel₀ _ (hx_pos j0).ne']; ring
      -- If `ρ x + z' = 0` everywhere, then since `z' i0 = 0` and `x i0 > 0`, `ρ = 0`, contradicting `z' ≠ 0`!
      have hne_all : ∃ k0 : V, ρ * x k0 + z' k0 ≠ 0 := by
        by_contra hall; push Not at hall
        have hρ0 : ρ = 0 := by
          have := hall i0; rw [hi0', add_zero] at this
          exact (mul_eq_zero.mp this).resolve_right (hx_pos i0).ne'
        exact hz0' (funext fun i => by have := hall i; rw [hρ0, zero_mul, zero_add] at this; exact this)
      obtain ⟨k0, hk0⟩ := hne_all
      have hUne : (univ \ ({j0} : Finset V)).Nonempty :=
        ⟨k0, Finset.mem_sdiff.mpr ⟨mem_univ k0, by simp [show k0 ≠ j0 from fun h => hk0 (h ▸ hzero_j0)]⟩⟩
      have hUprop : univ \ ({j0} : Finset V) ≠ univ := fun h => by
        have : j0 ∈ univ \ ({j0} : Finset V) := by rw [h]; exact mem_univ j0
        simp at this
      have hbt := signed_boundary_test hq D hy_eq hs_eq hstat hY z' b' ρ hb' hρ_nn hρ_ge
        {j0} (by simpa using hzero_j0) (hproper _ hUne hUprop)
      have hR_nn : 0 ≤ ∑ i ∈ ({j0} : Finset V),
          (if 0 < y i then (ρ * y i + (b' - (q : ℝ) * D.outSum z' i)) ^ 2
           else (max 0 (b' - (q : ℝ) * D.outSum z' i)) ^ 2) := by
        simp only [Finset.sum_singleton]; split_ifs <;> exact sq_nonneg _
      have hsum_le : (∑ i : V, if 0 < y i then (b' - (q : ℝ) * D.outSum z' i) ^ 2
            else (max 0 (b' - (q : ℝ) * D.outSum z' i)) ^ 2) ≤
          ∑ i : V, (b' - (q : ℝ) * D.outSum z' i) ^ 2 := Finset.sum_le_sum fun i _ => by
        split_ifs
        · exact le_rfl
        · by_cases h : 0 ≤ b' - (q : ℝ) * D.outSum z' i
          · rw [max_eq_right h]
          · rw [max_eq_left (le_of_not_ge h)]; norm_num; exact sq_nonneg _
      have hδ_nn : 0 ≤ δ * (ρ ^ 2 + 2 * ρ * b') :=
        mul_nonneg hδ_pos.le (add_nonneg (sq_nonneg ρ) (mul_nonneg (by linarith only [hρ_nn]) hb'))
      linarith only [hbt, hR_nn, hsum_le, hδ_nn]
  have hpart2 : ∀ a : V → ℝ,
      (∀ i, (D.Lmat q *ᵥ a) i = (q : ℝ) * D.inSum (fun _ => 1) i) →
      ((Fintype.card V : ℝ) - 1) - (q : ℝ) * (∑ i : V, a i * D.inSum (fun _ => 1) i) < 0 →
      ∀ i : V, 0 < a i := by
    intro a hLa hS_neg i0
    by_contra hle; push Not at hle
    have hval_a : D.Lform q a - 2 * (q : ℝ) * 1 * (∑ i : V, D.outSum a i) +
        ((Fintype.card V : ℝ) - 1) * (1 : ℝ) ^ 2 =
        ((Fintype.card V : ℝ) - 1) - (q : ℝ) * (∑ i : V, a i * D.inSum (fun _ => 1) i) := by
      have h1 : D.Lform q a = (q : ℝ) * ∑ i : V, a i * D.inSum (fun _ => 1) i := by
        rw [← D.Lmat_quad_eq_Lform q a]; unfold dotProduct
        rw [Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (hLa i), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ i : V, D.outSum a i = ∑ i : V, a i * D.inSum (fun _ => 1) i := by
        have := D.sum_out_eq_sum_in (fun _ => 1) a
        simp only [one_mul] at this; exact this
      rw [h1, h2]; ring
    -- Apply `signed_boundary_test` with `z = a, b = 1`!
    obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image univ (fun i => -a i / x i) Finset.univ_nonempty
    set ρ : ℝ := -a j0 / x j0
    have hρ_nn : 0 ≤ ρ := by
      have h1 : -a i0 / x i0 ≤ ρ := hj0_max i0 (mem_univ i0)
      exact le_trans (div_nonneg (by linarith only [hle]) (hx_pos i0).le) h1
    have hρ_ge : ∀ i, 0 ≤ ρ * x i + a i := fun i => by
      have h1 : -a i / x i ≤ ρ := hj0_max i (mem_univ i)
      rw [div_le_iff₀ (hx_pos i)] at h1; linarith only [h1]
    have hzero_j0 : ρ * x j0 + a j0 = 0 := by
      dsimp only [ρ]; rw [div_mul_cancel₀ _ (hx_pos j0).ne']; ring
    by_cases hfull : ∀ i, ρ * x i + a i = 0
    · -- Then `a = -ρ x`, so `Lform a = ρ² Lform x`, contradicting `S < 0`!
      have ha_eq : ∀ i, a i = -ρ * x i := fun i => by linarith only [hfull i]
      have h1 : D.Lform q a = (q : ℝ) * ∑ i : V, a i * D.inSum (fun _ => 1) i := by
        rw [← D.Lmat_quad_eq_Lform q a]; unfold dotProduct
        rw [Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (hLa i), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hL_nn : 0 ≤ D.Lform q a := by
        unfold Lform
        have hqh : 0 ≤ (q : ℝ) / ((q : ℝ) - 2) := div_nonneg (by linarith only [hq3]) (by linarith only [hq3])
        have hG : D.gapQuad a = ρ ^ 2 * D.gapQuad x := by
          unfold gapQuad gapSum; simp_rw [ha_eq]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]; ring
        rw [hG]
        exact add_nonneg (mul_nonneg hqh (mul_nonneg (sq_nonneg ρ)
          (Finset.sum_nonneg fun i _ => mul_nonneg (hx_pos i).le (Finset.sum_nonneg fun _ _ => (hx_pos _).le))))
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hsum_np : ∑ i : V, a i * D.inSum (fun _ => 1) i ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
          (by rw [ha_eq i]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hρ_nn]) (hx_pos i).le)
          (Finset.sum_nonneg fun _ _ => by norm_num)
      have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      nlinarith only [hS_neg, hsum_np, hc, hq3]
    · push Not at hfull; obtain ⟨k0, hk0⟩ := hfull
      have hUne : (univ \ ({j0} : Finset V)).Nonempty :=
        ⟨k0, Finset.mem_sdiff.mpr ⟨mem_univ k0, by simp [show k0 ≠ j0 from fun h => hk0 (h ▸ hzero_j0)]⟩⟩
      have hUprop : univ \ ({j0} : Finset V) ≠ univ := fun h => by
        have : j0 ∈ univ \ ({j0} : Finset V) := by rw [h]; exact mem_univ j0
        simp at this
      have hbt := signed_boundary_test hq D hy_eq hs_eq hstat hY a 1 ρ (by norm_num) hρ_nn hρ_ge
        {j0} (by simpa using hzero_j0) (hproper _ hUne hUprop)
      have hR_nn : 0 ≤ ∑ i ∈ ({j0} : Finset V),
          (if 0 < y i then (ρ * y i + (1 - (q : ℝ) * D.outSum a i)) ^ 2
           else (max 0 (1 - (q : ℝ) * D.outSum a i)) ^ 2) := by
        simp only [Finset.sum_singleton]; split_ifs <;> exact sq_nonneg _
      have hsum_le : (∑ i : V, if 0 < y i then (1 - (q : ℝ) * D.outSum a i) ^ 2
            else (max 0 (1 - (q : ℝ) * D.outSum a i)) ^ 2) ≤
          ∑ i : V, (1 - (q : ℝ) * D.outSum a i) ^ 2 := Finset.sum_le_sum fun i _ => by
        split_ifs
        · exact le_rfl
        · by_cases h : 0 ≤ 1 - (q : ℝ) * D.outSum a i
          · rw [max_eq_right h]
          · rw [max_eq_left (le_of_not_ge h)]; norm_num; exact sq_nonneg _
      have hδ_nn : 0 ≤ δ * (ρ ^ 2 + 2 * ρ * 1) :=
        mul_nonneg hδ_pos.le (by linarith only [sq_nonneg ρ, hρ_nn])
      linarith only [hbt, hR_nn, hsum_le, hδ_nn, hG_eq a 1, hval_a, hS_neg]
  exact ⟨hpart1, hpart2⟩

/-! ### 2. Turn 24 Theorem 1 (`§1 (1)–(4)`): Non-Regular Arc-Variance Identity & Unbounded-Degree CH(3) -/

/-- **Turn 24 §1 (`dag_turn24_uhp_datg.md`, eq. `(1)`):**
Exact all-`q` non-regular arc-variance identity!
`∑_e s_e = |E| * (q * r + 1 - n) + ∑_i (d_i^- - r) * (d_i^+ + d_i^-)`,
with `D_cal = 2 r L + ∑ (c_i² + a_i c_i) ≥ r L + ∑ c_i²`! -/
theorem nonregular_arc_variance_identity {V : Type*} [Fintype V] [DecidableEq V]
    {q r : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (hQF : D.QFree q)
    (hmin : ∀ i : V, r ≤ (D.out i).card) :
    let n : ℤ := (Fintype.card V : ℤ)
    let N : ℤ := (D.arcs.card : ℤ)
    let a (i : V) : ℤ := ((D.out i).card : ℤ) - (r : ℤ)
    let c (i : V) : ℤ := ((D.inn i).card : ℤ) - (r : ℤ)
    let L : ℤ := ∑ i : V, a i
    let Dcal : ℤ := ∑ i : V, c i * (((D.out i).card : ℤ) + ((D.inn i).card : ℤ))
    (∑ e ∈ D.arcs, D.arcS q r e) = N * ((q : ℤ) * (r : ℤ) + 1 - n) + Dcal ∧
    Dcal = 2 * (r : ℤ) * L + ∑ i : V, ((c i) ^ 2 + a i * c i) ∧
    (r : ℤ) * L + ∑ i : V, (c i) ^ 2 ≤ Dcal := by
  intro n N a c L Dcal
  -- First, for every arc `e = (i, j)`: `s_e = u_e - v_e + q r + 1 - n + c_i + c_j`!
  have hs_eq : ∀ e ∈ D.arcs, D.arcS q r e =
      ((D.commonOut e).card : ℤ) - ((D.commonIn e).card : ℤ) +
      (q : ℤ) * (r : ℤ) + 1 - n + c e.1 + c e.2 := by
    intro e he
    have hij : e.2 ∈ D.out e.1 := (mem_arcs D).mp he
    -- Partition `univ` around `j = e.2`: `{j} ⊔ O_j ⊔ I_j ⊔ F_j`.
    have hpart_j : (1 : ℤ) + ((D.out e.2).card : ℤ) + ((D.inn e.2).card : ℤ) +
        ((D.gapSet e.2).card : ℤ) = n := by
      have hp := D.partition_sum (fun _ => (1 : ℝ)) e.2
      simp only [outSum, inSum, gapSum, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ] at hp
      dsimp only [n]; exact_mod_cast hp
    -- Partition `I_i`: `O_j ∩ I_i = ∅` (no triangles!), `i ∉ I_i`, `j ∉ I_i`, so `I_i = (I_i ∩ I_j) ⊔ (I_i ∩ F_j)`.
    have hI_part : ((D.inn e.1).card : ℤ) =
        ((D.commonIn e).card : ℤ) + ((D.inn e.1 ∩ D.gapSet e.2).card : ℤ) := by
      have hsp : D.inn e.1 = D.commonIn e ∪ (D.inn e.1 ∩ D.gapSet e.2) := by
        ext u; simp only [commonIn, mem_union, mem_inter]; constructor
        · intro hu
          by_cases h1 : u ∈ D.inn e.2
          · exact Or.inl ⟨hu, h1⟩
          · refine Or.inr ⟨hu, (mem_gapSet D).mpr ⟨fun heq => D.oriented e.1 e.2 hij (heq ▸ (mem_inn D).mp hu),
              fun hju => qfree_no_triangle hQF hq hij hju ((mem_inn D).mp hu),
              fun huj => h1 ((mem_inn D).mpr huj)⟩⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hd : Disjoint (D.commonIn e) (D.inn e.1 ∩ D.gapSet e.2) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          ((mem_gapSet D).mp (Finset.mem_inter.mp h2).2).2.2 ((mem_inn D).mp (Finset.mem_inter.mp h1).2)
      have hc := congrArg Finset.card hsp
      rw [Finset.card_union_of_disjoint hd] at hc; exact_mod_cast hc
    -- `F_j = E^-_e ⊔ (I_i ∩ F_j)`.
    have hF_part : ((D.gapSet e.2).card : ℤ) =
        ((D.Eminus e).card : ℤ) + ((D.inn e.1 ∩ D.gapSet e.2).card : ℤ) := by
      have hsp : D.gapSet e.2 = D.Eminus e ∪ (D.inn e.1 ∩ D.gapSet e.2) := by
        ext u; simp only [Eminus, mem_union, mem_sdiff, mem_inter]; tauto
      have hd : Disjoint (D.Eminus e) (D.inn e.1 ∩ D.gapSet e.2) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hc := congrArg Finset.card hsp
      rw [Finset.card_union_of_disjoint hd] at hc; exact_mod_cast hc
    unfold arcS; dsimp only [c]
    have hqm : ((q : ℤ) - 3) * (r : ℤ) = (q : ℤ) * (r : ℤ) - 3 * (r : ℤ) := by ring
    linarith only [hpart_j, hI_part, hF_part, hqm]
  -- Transitive triples cancel: `∑_e |U_e| = ∑_e |I_i ∩ I_j|`!
  have htrans : ∑ e ∈ D.arcs, ((D.commonOut e).card : ℤ) = ∑ e ∈ D.arcs, ((D.commonIn e).card : ℤ) := by
    have hlhs : ∑ e ∈ D.arcs, (D.commonOut e).card =
        ∑ i : V, ∑ j : V, ∑ k : V, if j ∈ D.out i ∧ k ∈ D.out i ∧ k ∈ D.out j then 1 else 0 := by
      calc ∑ e ∈ D.arcs, (D.commonOut e).card
          = ∑ i : V, ∑ j : V, if j ∈ D.out i then (D.out i ∩ D.out j).card else 0 := by
            rw [show D.arcs = univ.filter (fun e : V × V => e.2 ∈ D.out e.1) from rfl,
                Finset.sum_filter, Fintype.sum_prod_type]
            rfl
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            by_cases hij : j ∈ D.out i
            · simp only [hij, ite_true, true_and]
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext k; simp
            · simp [hij]
    have hrhs : ∑ e ∈ D.arcs, (D.commonIn e).card =
        ∑ j : V, ∑ k : V, ∑ i : V, if k ∈ D.out j ∧ j ∈ D.out i ∧ k ∈ D.out i then 1 else 0 := by
      calc ∑ e ∈ D.arcs, (D.commonIn e).card
          = ∑ j : V, ∑ k : V, if k ∈ D.out j then (D.inn j ∩ D.inn k).card else 0 := by
            rw [show D.arcs = univ.filter (fun e : V × V => e.2 ∈ D.out e.1) from rfl,
                Finset.sum_filter, Fintype.sum_prod_type]
            rfl
        _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
            by_cases hjk : k ∈ D.out j
            · simp only [hjk, ite_true, true_and]
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext i; simp [mem_inn]
            · simp [hjk]
    have heq_nat : ∑ e ∈ D.arcs, (D.commonOut e).card = ∑ e ∈ D.arcs, (D.commonIn e).card := by
      rw [hlhs, hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      simp [and_comm, and_left_comm]
    exact_mod_cast heq_nat
  -- Sum `c e.1 + c e.2` over all arcs = `Dcal`.
  have hsum_c : ∑ e ∈ D.arcs, (c e.1 + c e.2) = Dcal := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ e ∈ D.arcs, c e.1 = ∑ i : V, c i * ((D.out i).card : ℤ) := by
      rw [show D.arcs = univ.filter (fun e : V × V => e.2 ∈ D.out e.1) from rfl,
          Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ j : V, if j ∈ D.out i then c i else 0) = c i * ((D.out i).card : ℤ)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (univ.filter fun j : V => j ∈ D.out i) = D.out i := by ext j; simp
      rw [this, mul_comm]
    have h2 : ∑ e ∈ D.arcs, c e.2 = ∑ j : V, c j * ((D.inn j).card : ℤ) := by
      rw [show D.arcs = univ.filter (fun e : V × V => e.2 ∈ D.out e.1) from rfl,
          Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ i : V, if j ∈ D.out i then c j else 0) = c j * ((D.inn j).card : ℤ)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (univ.filter fun i : V => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
      rw [this, mul_comm]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum_eq : ∑ e ∈ D.arcs, D.arcS q r e = N * ((q : ℤ) * (r : ℤ) + 1 - n) + Dcal := by
    rw [Finset.sum_congr rfl hs_eq]
    simp_rw [show ∀ e : V × V, ((D.commonOut e).card : ℤ) - ((D.commonIn e).card : ℤ) +
          (q : ℤ) * (r : ℤ) + 1 - n + c e.1 + c e.2 =
          (((D.commonOut e).card : ℤ) - ((D.commonIn e).card : ℤ)) +
          ((q : ℤ) * (r : ℤ) + 1 - n) + (c e.1 + c e.2) from fun _ => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, htrans, sub_self, zero_add]
    have hconst : ∑ _e ∈ D.arcs, ((q : ℤ) * (r : ℤ) + 1 - n) = N * ((q : ℤ) * (r : ℤ) + 1 - n) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, hsum_c]
  have hsum_a_eq_c : ∑ i : V, c i = L := by
    dsimp only [L, a, c]; simp_rw [Finset.sum_sub_distrib]
    congr 1
    have hnat : ∑ i : V, (D.inn i).card = ∑ i : V, (D.out i).card := by
      calc ∑ i : V, (D.inn i).card
          = ∑ i : V, ∑ j : V, if i ∈ D.out j then 1 else 0 :=
            Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              exact congrArg Finset.card (by ext j; simp [mem_inn])
        _ = ∑ j : V, ∑ i : V, if i ∈ D.out j then 1 else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext i; simp
    exact_mod_cast hnat
  have hD_exp : Dcal = 2 * (r : ℤ) * L + ∑ i : V, ((c i) ^ 2 + a i * c i) := by
    dsimp only [Dcal]
    rw [Finset.sum_congr rfl fun i _ => show c i * (((D.out i).card : ℤ) + ((D.inn i).card : ℤ)) =
          2 * (r : ℤ) * c i + ((c i) ^ 2 + a i * c i) by dsimp only [a, c]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum_a_eq_c]
  have hD_ge : (r : ℤ) * L + ∑ i : V, (c i) ^ 2 ≤ Dcal := by
    rw [hD_exp]
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i _ => by dsimp only [a]; have := hmin i; omega
    have hmid : -(r : ℤ) * L ≤ ∑ i : V, a i * c i := by
      rw [show -(r : ℤ) * L = ∑ i : V, a i * (-(r : ℤ)) by
        dsimp only [L]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by dsimp only [c]; omega) (by dsimp only [a]; have := hmin i; omega)
    rw [Finset.sum_add_distrib]; linarith only [hmid]
  exact ⟨hsum_eq, hD_exp, hD_ge⟩

/-- **Turn 24 Theorem 1 (`dag_turn24_uhp_datg.md`, §1):**
**Unbounded-degree CH(3) WITHOUT outregularity!**
Every `3`-free oriented digraph with `r = δ⁺(D) > 0` where every nonempty `U_e = O_i ∩ O_j`
has a vertex `k` with `d⁺_{U_e}(k) ≤ 1 + (d_k⁺ - r)` satisfies `3 * r + 1 ≤ |V|`! -/
theorem CH3_nonregular_common_neighbor {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {r : ℕ} (hr : 0 < r) (D : OrientedDigraph V) (hQF : D.QFree 3)
    (hmin : ∀ i : V, r ≤ (D.out i).card)
    (hcn : ∀ e ∈ D.arcs, (D.commonOut e).Nonempty →
      ∃ k ∈ D.commonOut e, (D.out k ∩ D.commonOut e).card ≤ 1 + ((D.out k).card - r)) :
    3 * r + 1 ≤ Fintype.card V := by
  by_contra hlt; push Not at hlt
  have hvar := nonregular_arc_variance_identity (q := 3) le_rfl D hQF hmin
  rcases hvar with ⟨hsum_eq, _, hD_ge⟩
  -- Pointwise upper bound `s_e ≤ 1` for every arc `e ∈ D.arcs`!
  have hs_le1 : ∀ e ∈ D.arcs, D.arcS 3 r e ≤ 1 := by
    intro e he
    have hij : e.2 ∈ D.out e.1 := (mem_arcs D).mp he
    unfold arcS
    by_cases hU : (D.commonOut e).Nonempty
    · obtain ⟨k, hkU, hdk⟩ := hcn e he hU
      have hk1 : k ∈ D.out e.1 := (Finset.mem_inter.mp hkU).1
      have hk2 : k ∈ D.out e.2 := (Finset.mem_inter.mp hkU).2
      -- Every exit `w ∈ O_k \ U_e` lies in `(O_j \ U_e) ∪ E^-_e`!
      have hsub : D.out k \ D.commonOut e ⊆ (D.out e.2 \ D.commonOut e) ∪ D.Eminus e := fun w hw => by
        have hwk : w ∈ D.out k := (Finset.mem_sdiff.mp hw).1
        by_cases hwj : w ∈ D.out e.2
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwj, (Finset.mem_sdiff.mp hw).2⟩)
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(mem_gapSet D).mpr
            ⟨fun heq => D.oriented e.2 k hk2 (heq ▸ hwk), hwj,
             fun hjw => qfree_no_triangle hQF le_rfl hk2 hwk hjw⟩,
            fun hwi => qfree_no_triangle hQF le_rfl hk1 hwk ((mem_inn D).mp hwi)⟩)
      have hc := Finset.card_le_card hsub
      have hcard_u := Finset.card_union_le (D.out e.2 \ D.commonOut e) (D.Eminus e)
      have h1 : (D.out k \ D.commonOut e).card + (D.out k ∩ D.commonOut e).card = (D.out k).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
        congr 1; ext w; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      have h2 : (D.out e.2 \ D.commonOut e).card + (D.commonOut e).card = (D.out e.2).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 h2)]
        congr 1; ext w; simp only [mem_union, mem_sdiff]; constructor
        · rintro (⟨h, _⟩ | h)
          · exact h
          · exact (Finset.mem_inter.mp h).2
        · intro h; by_cases h' : w ∈ D.commonOut e
          · exact Or.inr h'
          · exact Or.inl ⟨h, h'⟩
      have hk_min := hmin k
      omega
    · have hU0 : (D.commonOut e).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
      have hdj : r ≤ (D.out e.2).card := hmin e.2
      omega
  have hsum_le : ∑ e ∈ D.arcs, D.arcS 3 r e ≤ (D.arcs.card : ℤ) := by
    calc ∑ e ∈ D.arcs, D.arcS 3 r e ≤ ∑ _e ∈ D.arcs, (1 : ℤ) := Finset.sum_le_sum hs_le1
      _ = (D.arcs.card : ℤ) := by simp
  have hN_pos : 0 < D.arcs.card := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hne : (D.out v0).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr (hmin v0))
    obtain ⟨w0, hw0⟩ := hne
    exact Finset.card_pos.mpr ⟨(v0, w0), (mem_arcs D).mpr hw0⟩
  have hL_nn : 0 ≤ ∑ i : V, (((D.out i).card : ℤ) - (r : ℤ)) :=
    Finset.sum_nonneg fun i _ => by have := hmin i; omega
  have hc2_nn : 0 ≤ ∑ i : V, (((D.inn i).card : ℤ) - (r : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htight : Fintype.card V = 3 * r ∧
      (∀ i : V, (D.out i).card = r) ∧
      (∀ e ∈ D.arcs, D.arcS 3 r e = 1) := by
    have h3 : ((3 : ℕ) : ℤ) = (3 : ℤ) := rfl
    rw [h3] at hsum_eq
    have h1 : (D.arcs.card : ℤ) * (3 * (r : ℤ) + 1 - (Fintype.card V : ℤ)) ≤ (D.arcs.card : ℤ) := by
      nlinarith only [hsum_eq, hsum_le, hD_ge, hL_nn, hc2_nn]
    have hcard_eq : Fintype.card V = 3 * r := by
      have : (3 : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ) ≤ 1 := by nlinarith only [h1, hN_pos]
      omega
    have hL0 : ∑ i : V, (((D.out i).card : ℤ) - (r : ℤ)) = 0 := by
      have hcard_z : (3 : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ) = 1 := by omega
      rw [hcard_z, mul_one] at hsum_eq
      have : (r : ℤ) * ∑ i : V, (((D.out i).card : ℤ) - (r : ℤ)) = 0 := by
        nlinarith only [hsum_eq, hsum_le, hD_ge, hL_nn, hc2_nn]
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    have hreg : ∀ i : V, (D.out i).card = r := fun i => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by have := hmin j; omega).mp hL0 i (mem_univ i)
      omega
    have hse1 : ∀ e ∈ D.arcs, D.arcS 3 r e = 1 := fun e he => by
      have hcard_z : (3 : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ) = 1 := by omega
      have hsum_eq_N : ∑ e ∈ D.arcs, D.arcS 3 r e = (D.arcs.card : ℤ) := by
        rw [hcard_z, mul_one] at hsum_eq
        nlinarith only [hsum_eq, hsum_le, hD_ge, hL_nn, hc2_nn]
      have h0 : ∑ e ∈ D.arcs, (1 - D.arcS 3 r e) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_eq_N, sub_self]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' => by linarith only [hs_le1 e' he']).mp h0 e he
      omega
    exact ⟨hcard_eq, hreg, hse1⟩
  rcases htight with ⟨_, hreg, hse1⟩
  -- Every `U_e` is nonempty; choose a smallest `U_e` (`e = (i, j)`)!
  have hU_ne : ∀ e ∈ D.arcs, (D.commonOut e).Nonempty := fun e he => by
    by_contra hemp
    have hU0 : (D.commonOut e).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have := hse1 e he; unfold arcS at this; rw [hU0, hreg e.2] at this; omega
  have hA_ne : D.arcs.Nonempty := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hreg v0]; exact hr : 0 < (D.out v0).card)
    exact ⟨(v0, w0), (mem_arcs D).mpr hw0⟩
  obtain ⟨e0, he0, he0_min⟩ := Finset.exists_min_image D.arcs (fun e => (D.commonOut e).card) hA_ne
  set m0 : ℕ := (D.commonOut e0).card
  obtain ⟨k, hkU, hdk⟩ := hcn e0 he0 (hU_ne e0 he0)
  rw [hreg k, Nat.sub_self, add_zero] at hdk
  have hk2 : k ∈ D.out e0.2 := (Finset.mem_inter.mp hkU).2
  have hk1 : k ∈ D.out e0.1 := (Finset.mem_inter.mp hkU).1
  -- Since `s_{e0} = 1`, `d^+_{U_{e0}}(k) = 1` and `|O_k ∩ (O_j \ U_{e0})| = r - m0`, so `|U_{jk}| = r - m0 + 1`?
  -- Actually `O_k \ U_{e0} ⊆ (O_j \ U_{e0}) ∪ E^-_{e0}` and `|O_k \ U_{e0}| ≥ r - 1 = |O_j \ U_{e0}| + |E^-_{e0}|`!
  -- So equality forces `O_j \ U_{e0} ⊆ O_k`!
  have hsub_all : D.out k \ D.commonOut e0 ⊆ (D.out e0.2 \ D.commonOut e0) ∪ D.Eminus e0 := fun w hw => by
    have hwk : w ∈ D.out k := (Finset.mem_sdiff.mp hw).1
    by_cases hwj : w ∈ D.out e0.2
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwj, (Finset.mem_sdiff.mp hw).2⟩)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(mem_gapSet D).mpr
        ⟨fun heq => D.oriented e0.2 k hk2 (heq ▸ hwk), hwj,
         fun hjw => qfree_no_triangle hQF le_rfl hk2 hwk hjw⟩,
        fun hwi => qfree_no_triangle hQF le_rfl hk1 hwk ((mem_inn D).mp hwi)⟩)
  have hcard_eq_U : (D.out k \ D.commonOut e0).card =
      ((D.out e0.2 \ D.commonOut e0) ∪ D.Eminus e0).card := by
    have hdisj : Disjoint (D.out e0.2 \ D.commonOut e0) (D.Eminus e0) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        ((mem_gapSet D).mp (Finset.mem_sdiff.mp h2).1).2.1 (Finset.mem_sdiff.mp h1).1
    have hc1 : (D.out k \ D.commonOut e0).card + (D.out k ∩ D.commonOut e0).card = r := by
      rw [← hreg k, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
      congr 1; ext w; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hc2 : (D.out e0.2 \ D.commonOut e0).card + m0 = r := by
      rw [← hreg e0.2, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 h2)]
      congr 1; ext w; simp only [mem_union, mem_sdiff]; constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact (Finset.mem_inter.mp h).2
      · intro h; by_cases h' : w ∈ D.commonOut e0
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    have hs1 := hse1 e0 he0; unfold arcS at hs1; rw [hreg e0.2] at hs1
    have hle := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj] at hle ⊢
    omega
  have heq_set : D.out k \ D.commonOut e0 = (D.out e0.2 \ D.commonOut e0) ∪ D.Eminus e0 :=
    Finset.eq_of_subset_of_card_le hsub_all hcard_eq_U.ge
  have hOj_sub : D.out e0.2 \ D.commonOut e0 ⊆ D.out k := fun w hw => by
    have : w ∈ D.out k \ D.commonOut e0 := heq_set ▸ Finset.mem_union_left _ hw
    exact (Finset.mem_sdiff.mp this).1
  have hdk1 : (D.out k ∩ D.commonOut e0).card = 1 := by
    have hdisj : Disjoint (D.out e0.2 \ D.commonOut e0) (D.Eminus e0) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        ((mem_gapSet D).mp (Finset.mem_sdiff.mp h2).1).2.1 (Finset.mem_sdiff.mp h1).1
    have hc1 : (D.out k \ D.commonOut e0).card + (D.out k ∩ D.commonOut e0).card = r := by
      rw [← hreg k, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
      congr 1; ext w; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hc2 : (D.out e0.2 \ D.commonOut e0).card + m0 = r := by
      rw [← hreg e0.2, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 h2)]
      congr 1; ext w; simp only [mem_union, mem_sdiff]; constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact (Finset.mem_inter.mp h).2
      · intro h; by_cases h' : w ∈ D.commonOut e0
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    have hs1 := hse1 e0 he0; unfold arcS at hs1; rw [hreg e0.2] at hs1
    rw [Finset.card_union_of_disjoint hdisj] at hcard_eq_U
    omega
  -- Hence `|U_{jk}| = r - m0 + 1`!
  have hUjk_card : (D.commonOut (e0.2, k)).card = r - m0 + 1 := by
    have hsp : D.commonOut (e0.2, k) = (D.out e0.2 \ D.commonOut e0) ∪ (D.out k ∩ D.commonOut e0) := by
      ext w; simp only [mem_union, mem_sdiff]
      constructor
      · intro hw
        have ⟨h1, h2⟩ := Finset.mem_inter.mp hw
        by_cases hwe : w ∈ D.commonOut e0
        · exact Or.inr (Finset.mem_inter.mpr ⟨h2, hwe⟩)
        · exact Or.inl ⟨h1, hwe⟩
      · rintro (⟨h1, h2⟩ | hw)
        · exact Finset.mem_inter.mpr ⟨h1, hOj_sub (Finset.mem_sdiff.mpr ⟨h1, h2⟩)⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2, (Finset.mem_inter.mp hw).1⟩
    have hd : Disjoint (D.out e0.2 \ D.commonOut e0) (D.out k ∩ D.commonOut e0) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hc2 : (D.out e0.2 \ D.commonOut e0).card + m0 = r := by
      rw [← hreg e0.2, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 h2)]
      congr 1; ext w; simp only [mem_union, mem_sdiff]; constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact (Finset.mem_inter.mp h).2
      · intro h; by_cases h' : w ∈ D.commonOut e0
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    rw [hsp, Finset.card_union_of_disjoint hd, hdk1]; omega
  -- Contradiction on arc `(e0.2, k)`! Every `z ∈ U_{jk}` has `d^+_{U_{jk}}(z) ≥ 2`!
  have hjk_arc : (e0.2, k) ∈ D.arcs := (mem_arcs D).mpr hk2
  obtain ⟨z, hzU, hdz⟩ := hcn (e0.2, k) hjk_arc (hU_ne (e0.2, k) hjk_arc)
  rw [hreg z, Nat.sub_self, add_zero] at hdz
  have hzj : z ∈ D.out e0.2 := (Finset.mem_inter.mp hzU).1
  have hzk : z ∈ D.out k := (Finset.mem_inter.mp hzU).2
  have hmj : m0 ≤ (D.out z ∩ D.out e0.2).card := by
    have := he0_min (e0.2, z) ((mem_arcs D).mpr hzj)
    simpa [commonOut, Finset.inter_comm] using this
  have hsub_z : D.out z ∩ D.out e0.2 ⊆ (D.out z ∩ D.commonOut (e0.2, k)) ∪
      ((D.out e0.2 \ D.commonOut (e0.2, k)).erase k) := fun w hw => by
    have hzw : w ∈ D.out z := (Finset.mem_inter.mp hw).1
    have hwj : w ∈ D.out e0.2 := (Finset.mem_inter.mp hw).2
    by_cases hwU : w ∈ D.commonOut (e0.2, k)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzw, hwU⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨fun heq => D.oriented k z hzk (heq ▸ hzw), Finset.mem_sdiff.mpr ⟨hwj, hwU⟩⟩)
  have hm0_pos : 1 ≤ m0 := Finset.card_pos.mpr (hU_ne e0 he0)
  have hm0_le_r : m0 ≤ r := by
    rw [← hreg e0.2]; exact Finset.card_le_card Finset.inter_subset_right
  -- Note: if `m0 = 1`, `U_{e0} = {k}` and `d^+_{U_{e0}}(k) = 0`, contradicting `hdk1 = 1`!
  have hm0_ge2 : 2 ≤ m0 := by
    by_contra hlt2; push Not at hlt2
    have hm1 : m0 = 1 := by omega
    have hle1 : (D.out k ∩ D.commonOut e0).card ≤ (D.commonOut e0).card - 1 := by
      have hk_in : k ∈ D.commonOut e0 := hkU
      have hsub_er : D.out k ∩ D.commonOut e0 ⊆ (D.commonOut e0).erase k := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => D.loopless k (heq ▸ (Finset.mem_inter.mp hw).1),
          (Finset.mem_inter.mp hw).2⟩
      have := Finset.card_le_card hsub_er
      rwa [Finset.card_erase_of_mem hk_in] at this
    omega
  have hcard_er : ((D.out e0.2 \ D.commonOut (e0.2, k)).erase k).card = m0 - 2 := by
    have hk_in : k ∈ D.out e0.2 \ D.commonOut (e0.2, k) :=
      Finset.mem_sdiff.mpr ⟨hk2, fun h => D.loopless k (Finset.mem_inter.mp h).2⟩
    have hc_diff : (D.out e0.2 \ D.commonOut (e0.2, k)).card + (D.commonOut (e0.2, k)).card = r := by
      rw [← hreg e0.2, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 h2)]
      congr 1; ext w; simp only [mem_union, mem_sdiff]; constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact (Finset.mem_inter.mp h).1
      · intro h; by_cases h' : w ∈ D.commonOut (e0.2, k)
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    rw [Finset.card_erase_of_mem hk_in]; omega
  have hle_z := Finset.card_le_card hsub_z
  have hcu_z := Finset.card_union_le (D.out z ∩ D.commonOut (e0.2, k))
    ((D.out e0.2 \ D.commonOut (e0.2, k)).erase k)
  omega

/-! ### 3. Turn 24 Theorem 2 (`§2 (5)–(6)`): Level-Set Hall Deficiency & Transitive Arc Bijection -/

/-- **Turn 24 Theorem 2 (`dag_turn24_uhp_datg.md`, eqs. `(5)–(6)`):**
For any `3`-free oriented digraph with `r = δ⁺(D) > 0` (`a_i = d_i^+ - r`, `c_i = d_i^- - r`),
let `w_f = r - |U_f| + a_{f.2} = d^+_{f.2} - |U_f|`, `M_e = max_{k ∈ U_e} w_{(e.2, k)}` (`0` if `U_e = ∅`),
`H_cal = ∑_f w_f - ∑_e M_e`, `G = ∑_i (unordered gaps in O_i)`.
If `H_cal < 2 N + 2 G + ∑ c_i² + r L`, then `3 r + 1 ≤ |V|`!
In particular, **any bijection `φ : E → E` taking every arc `e = (i, j)` to a transitive successor
`φ e = (j, k)` with `k ∈ U_e` proves `3 r + 1 ≤ |V|` (allowing arbitrarily high `δ⁺(U_e)`)!** -/
theorem CH3_of_transitive_arc_bijection {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {r : ℕ} (hr : 0 < r) (D : OrientedDigraph V) (hQF : D.QFree 3)
    (hreg : ∀ i : V, (D.out i).card = r)
    (φ : V × V → V × V)
    (hφ_mem : ∀ e ∈ D.arcs, φ e ∈ D.arcs ∧ (φ e).1 = e.2 ∧ (φ e).2 ∈ D.commonOut e)
    (hφ_inj : Set.InjOn φ (D.arcs : Set (V × V))) :
    3 * r + 1 ≤ Fintype.card V := by
  by_contra hlt; push Not at hlt
  have hmin : ∀ i : V, r ≤ (D.out i).card := fun i => (hreg i).ge
  have hvar := nonregular_arc_variance_identity (q := 3) le_rfl D hQF hmin
  rcases hvar with ⟨hsum_eq, _, hD_ge⟩
  have hφ_surj : Set.SurjOn φ (D.arcs : Set (V × V)) (D.arcs : Set (V × V)) :=
    Finset.surjOn_of_injOn_of_card_le (f := φ)
      (fun e he => (hφ_mem e he).1) hφ_inj le_rfl
  have hsum_u : ∑ e ∈ D.arcs, ((D.commonOut (φ e)).card : ℤ) = ∑ e ∈ D.arcs, ((D.commonOut e).card : ℤ) :=
    Finset.sum_bij (fun e _ => φ e)
      (fun e he => (hφ_mem e he).1)
      (fun e1 he1 e2 he2 h => hφ_inj he1 he2 h)
      (fun f hf => by obtain ⟨e, he, rfl⟩ := hφ_surj hf; exact ⟨e, he, rfl⟩)
      (fun _ _ => rfl)
  -- For every arc `e = (i, j)` with `f = φ e = (j, k)`, `O_k \ U_f ⊆ E^-_e`,
  -- so `s_e = |U_e| - |E^-_e| ≤ |U_e| + |U_f| - r`!
  have hs_le : ∀ e ∈ D.arcs, D.arcS 3 r e ≤
      ((D.commonOut e).card : ℤ) + ((D.commonOut (φ e)).card : ℤ) - (r : ℤ) := by
    intro e he
    have ⟨_, hfst, hkU⟩ := hφ_mem e he
    have hk1 : (φ e).2 ∈ D.out e.1 := (Finset.mem_inter.mp hkU).1
    have hk2 : (φ e).2 ∈ D.out e.2 := (Finset.mem_inter.mp hkU).2
    have hsub : D.out (φ e).2 \ D.commonOut (φ e) ⊆ D.Eminus e := fun w hw => by
      have hwk : w ∈ D.out (φ e).2 := (Finset.mem_sdiff.mp hw).1
      have hwnj : w ∉ D.out e.2 := fun hwj =>
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mpr ⟨hfst.symm ▸ hwj, hwk⟩)
      exact Finset.mem_sdiff.mpr ⟨(mem_gapSet D).mpr
        ⟨fun heq => D.oriented e.2 (φ e).2 hk2 (heq ▸ hwk), hwnj,
         fun hjw => qfree_no_triangle hQF le_rfl hk2 hwk hjw⟩,
        fun hwi => qfree_no_triangle hQF le_rfl hk1 hwk ((mem_inn D).mp hwi)⟩
    have hc_k : (D.out (φ e).2 \ D.commonOut (φ e)).card + (D.commonOut (φ e)).card = r := by
      rw [← hreg (φ e).2, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 h2)]
      congr 1; ext w; simp only [mem_union, mem_sdiff]; constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact (Finset.mem_inter.mp h).2
      · intro h; by_cases h' : w ∈ D.commonOut (φ e)
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    have hle_e := Finset.card_le_card hsub
    unfold arcS; rw [hreg e.2]
    have h3 : ((3 : ℕ) : ℤ) = (3 : ℤ) := rfl
    rw [h3]; omega
  -- `2 ∑_e |U_e| ≤ N * (r - 1)`, hence `∑_e s_e ≤ ∑_e (2 |U_e| - r) ≤ -N`!
  have hsum_2u_le : 2 * (∑ e ∈ D.arcs, ((D.commonOut e).card : ℤ)) ≤ (D.arcs.card : ℤ) * ((r : ℤ) - 1) := by
    have hpt : ∀ i : V, ∀ j ∈ D.out i,
        ((D.commonOut (i, j)).card : ℤ) + ((D.inn j ∩ D.out i).card : ℤ) ≤ (r : ℤ) - 1 := fun i j hj => by
      have hd1 : Disjoint (D.commonOut (i, j)) (D.inn j ∩ D.out i) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          D.oriented j _ (Finset.mem_inter.mp h1).2 ((mem_inn D).mp (Finset.mem_inter.mp h2).1)
      have hsub : D.commonOut (i, j) ∪ (D.inn j ∩ D.out i) ⊆ (D.out i).erase j := fun k hk => by
        rcases Finset.mem_union.mp hk with h1 | h2
        · exact Finset.mem_erase.mpr ⟨fun h => D.loopless j (h ▸ (Finset.mem_inter.mp h1).2),
            (Finset.mem_inter.mp h1).1⟩
        · exact Finset.mem_erase.mpr ⟨fun h =>
              D.loopless j (by have hkj : j ∈ D.out k := (mem_inn D).mp (Finset.mem_inter.mp h2).1; rwa [h] at hkj),
            (Finset.mem_inter.mp h2).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd1, Finset.card_erase_of_mem hj, hreg i] at hc
      have : 1 ≤ r := hr; omega
    have hsym : ∀ i : V, ∑ j ∈ D.out i, (D.inn j ∩ D.out i).card = ∑ j ∈ D.out i, (D.commonOut (i, j)).card := by
      intro i
      have h1 : ∀ j : V, (D.inn j ∩ D.out i).card = ∑ k ∈ D.out i, if j ∈ D.out k then 1 else 0 := fun j => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext k; simp [mem_inn, and_comm]
      have h2 : ∀ k : V, (D.commonOut (i, k)).card = ∑ j ∈ D.out i, if j ∈ D.out k then 1 else 0 := fun k => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact congrArg Finset.card (by ext j; simp [commonOut])
      simp_rw [h1, h2]; exact Finset.sum_comm
    have hsum_arcs : ∑ e ∈ D.arcs, ((D.commonOut e).card : ℤ) =
        ∑ i : V, ∑ j ∈ D.out i, ((D.commonOut (i, j)).card : ℤ) := by
      rw [show D.arcs = univ.filter (fun e : V × V => e.2 ∈ D.out e.1) from rfl,
          Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ j : V, if j ∈ D.out i then ((D.commonOut (i, j)).card : ℤ) else 0) = _
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    have hN_eq : (D.arcs.card : ℤ) = ∑ i : V, ((D.out i).card : ℤ) := by
      have : D.arcs.card = ∑ i : V, (D.out i).card := by
        rw [show D.arcs = univ.filter (fun e : V × V => e.2 ∈ D.out e.1) from rfl,
            Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          exact congrArg Finset.card (by ext j; simp)
      exact_mod_cast this
    rw [hsum_arcs]
    have hle_tot : ∑ i : V, ∑ j ∈ D.out i,
          (((D.commonOut (i, j)).card : ℤ) + ((D.inn j ∩ D.out i).card : ℤ)) ≤
        ∑ i : V, ∑ _j ∈ D.out i, ((r : ℤ) - 1) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum (hpt i)
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle_tot
    have hsym_z : ∀ i : V, ∑ j ∈ D.out i, ((D.inn j ∩ D.out i).card : ℤ) =
        ∑ j ∈ D.out i, ((D.commonOut (i, j)).card : ℤ) := fun i => by exact_mod_cast hsym i
    simp_rw [hsym_z] at hle_tot
    rw [← Finset.sum_mul, ← hN_eq] at hle_tot
    linarith only [hle_tot]
  have hsum_le_negN : ∑ e ∈ D.arcs, D.arcS 3 r e ≤ -(D.arcs.card : ℤ) := by
    calc ∑ e ∈ D.arcs, D.arcS 3 r e
        ≤ ∑ e ∈ D.arcs, (((D.commonOut e).card : ℤ) + ((D.commonOut (φ e)).card : ℤ) - (r : ℤ)) :=
          Finset.sum_le_sum hs_le
      _ = 2 * (∑ e ∈ D.arcs, ((D.commonOut e).card : ℤ)) - (D.arcs.card : ℤ) * (r : ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_u, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ -(D.arcs.card : ℤ) := by linarith only [hsum_2u_le]
  have hN_pos : 0 < D.arcs.card := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (lt_of_lt_of_le hr (hmin v0))
    exact Finset.card_pos.mpr ⟨(v0, w0), (mem_arcs D).mpr hw0⟩
  have hL0 : ∑ i : V, (((D.out i).card : ℤ) - (r : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hreg i]; ring
  have hc2_nn : 0 ≤ ∑ i : V, (((D.inn i).card : ℤ) - (r : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hL0, mul_zero, zero_add] at hD_ge
  have h3 : ((3 : ℕ) : ℤ) = (3 : ℤ) := rfl
  rw [h3] at hsum_eq
  nlinarith only [hsum_eq, hsum_le_negN, hD_ge, hc2_nn, hN_pos, hlt]

/-! ### 4. Turn 24 Theorem 4 (`§4 (8)`): Global-Sink, Universal-Sink & Blowup Single-Cut Closure -/

/-- **Turn 24 Theorem 4 (`dag_turn24_uhp_datg.md`, §4):**
At `q = 3` (`B p = 1, p > 0`), the single-cut form `C(X) = ∑_{i ∈ X} p_i (p(F_i) - p(O_i ∩ X))`
is nonnegative whenever every unpaid row `i ∈ X` (`p(F_i) - p(O_i ∩ X) < p_i / 6`) has a
**global sink** in `O_i` (a vertex `j ∈ O_i` with `O_j ∩ O_i = ∅`)! -/
theorem single_cut_global_sink_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hBp : ∀ i, p i + 3 * D.outSum p i = 1)
    (X : Finset V)
    (hgs : ∀ i ∈ X, D.gapSum p i - (∑ u ∈ D.out i ∩ X, p u) < p i / 6 →
      ∃ j ∈ D.out i, D.out j ∩ D.out i = ∅) :
    0 ≤ ∑ i ∈ X, p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) := by
  let g (i : V) : ℝ := D.gapSum p i
  let d (i : V) : ℝ := ∑ u ∈ D.out i ∩ X, p u
  let e (i : V) : ℝ := ∑ u ∈ D.out i \ X, p u
  let paid : Finset V := X.filter fun i => p i / 6 ≤ g i - d i
  let unp : Finset V := X.filter fun i => g i - d i < p i / 6
  -- For every unpaid `i`, pick a global sink `σ i ∈ O_i ∩ X` (exterior global sink forces `(8)` -> paid!).
  have hgs_X : ∀ i ∈ unp, ∃ j ∈ D.out i ∩ X, D.out j ∩ D.out i = ∅ := by
    intro i hi
    have hiX : i ∈ X := (Finset.mem_filter.mp hi).1
    have hlt : g i - d i < p i / 6 := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hjO, hj_sink⟩ := hgs i hiX hlt
    by_cases hjX : j ∈ X
    · exact ⟨j, Finset.mem_inter.mpr ⟨hjO, hjX⟩, hj_sink⟩
    · -- Exterior global sink: `{j} ∪ O_j ⊆ (O_i \ X) ∪ F_i`, yielding `(8)`: `g i - d i ≥ (p i + 2 p j) / 3`!
      exfalso
      have hsub : insert j (D.out j) ⊆ (D.out i \ X) ∪ D.gapSet i := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hju
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hjO, hjX⟩)
        · refine Finset.mem_union_right _ (mem_gapSet D |>.mpr
            ⟨fun heq => D.oriented i j hjO (heq ▸ hju),
             fun hui => by
               have hm : u ∈ D.out j ∩ D.out i := Finset.mem_inter.mpr ⟨hju, hui⟩
               rw [hj_sink] at hm; simp at hm,
             fun hiu => qfree_no_triangle hQF le_rfl hjO hju hiu⟩)
      have hdisj : Disjoint (D.out i \ X) (D.gapSet i) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          ((mem_gapSet D).mp h2).2.1 (Finset.mem_sdiff.mp h1).1
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub fun _ _ _ => (hp_pos _).le
      rw [Finset.sum_insert (D.loopless j), Finset.sum_union hdisj] at hle
      have hsplit_O : d i + e i = D.outSum p i := by
        dsimp only [d, e]; unfold outSum
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
        congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hB1 := hBp i; have hB2 := hBp j
      dsimp only [outSum, gapSum] at hB1 hB2 hle hsplit_O g hlt
      have hlt' : (∑ u ∈ D.gapSet i, p u) - d i < p i / 6 := hlt
      linarith only [hle, hsplit_O, hB1, hB2, hlt', hp_pos i, hp_pos j]
  let σ (i : V) : V := if hi : i ∈ unp then Classical.choose (hgs_X i hi) else i
  have hσ_mem : ∀ i ∈ unp, σ i ∈ D.out i ∩ X := fun i hi => by
    dsimp only [σ]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hgs_X i hi)).1
  have hσ_sink : ∀ i ∈ unp, D.out (σ i) ∩ D.out i = ∅ := fun i hi => by
    dsimp only [σ]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hgs_X i hi)).2
  -- Fibers `S j = unp.filter (σ · = j)` and exact identity `3(g_i - d_i) = p_i - p_j + 3 U_i + 3 e_i`!
  let S (j : V) : Finset V := unp.filter fun i => σ i = j
  let v (j : V) : ℝ := ∑ i ∈ S j, p i
  have hO_sub_F : ∀ i ∈ unp, D.out (σ i) ⊆ D.gapSet i := fun i hi u hu =>
    (mem_gapSet D).mpr
      ⟨fun heq => D.oriented i (σ i) (Finset.mem_inter.mp (hσ_mem i hi)).1 (heq ▸ hu),
       fun hui => by
         have hm : u ∈ D.out (σ i) ∩ D.out i := Finset.mem_inter.mpr ⟨hu, hui⟩
         rw [hσ_sink i hi] at hm; simp at hm,
       fun hiu => qfree_no_triangle hQF le_rfl (Finset.mem_inter.mp (hσ_mem i hi)).1 hu hiu⟩
  let U (i : V) : ℝ := ∑ u ∈ D.gapSet i \ D.out (σ i), p u
  have hrow_id : ∀ i ∈ unp, 3 * (g i - d i) = p i - p (σ i) + 3 * U i + 3 * e i := fun i hi => by
    have hsplit_F : g i = U i + D.outSum p (σ i) := by
      dsimp only [g, U]; unfold gapSum outSum
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)]
      congr 1; ext u; simp only [mem_union, mem_sdiff]; constructor
      · intro h; by_cases hu : u ∈ D.out (σ i)
        · exact Or.inr hu
        · exact Or.inl ⟨h, hu⟩
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact hO_sub_F i hi h
    have hsplit_O : d i + e i = D.outSum p i := by
      dsimp only [d, e]; unfold outSum
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
      congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    linarith only [hsplit_F, hsplit_O, hBp i, hBp (σ i)]
  -- Within-fiber cubic triple inequality: `3 ∑_{i ∈ S j} p_i U_i ≥ ((v j)² - ∑_{i ∈ S j} p_i²) / 2`!
  have hfib_ineq : ∀ j : V,
      ((v j) ^ 2 - ∑ i ∈ S j, (p i) ^ 2) / 2 ≤ 3 * ∑ i ∈ S j, p i * U i := by
    intro j
    by_cases hSne : (S j).Nonempty
    · have hvj_pos : 0 < v j := Finset.sum_pos (fun i _ => hp_pos i) hSne
      let m_s (i : V) : ℝ := ∑ u ∈ D.out i ∩ S j, p u
      let f_s (i : V) : ℝ := ∑ u ∈ D.gapSet i ∩ S j, p u
      let a_s (i : V) : ℝ := p i + 3 * m_s i
      -- `O_j` is disjoint from `S j`, so `f_s i ≤ U i`.
      have hf_le_U : ∀ i ∈ S j, f_s i ≤ U i := fun i hi => by
        have hσi : σ i = j := (Finset.mem_filter.mp hi).2
        dsimp only [f_s, U]; rw [hσi]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1, fun hju => by
            have huS : u ∈ S j := (Finset.mem_inter.mp hu).2
            have hu_unp : u ∈ unp := (Finset.mem_filter.mp huS).1
            have hσu : σ u = j := (Finset.mem_filter.mp huS).2
            exact D.oriented u j (hσu ▸ (Finset.mem_inter.mp (hσ_mem u hu_unp)).1) hju⟩)
          fun _ _ _ => (hp_pos _).le
      -- For `i → k` inside `S j`, `a_s i - a_s k ≤ 3 * (U i - f_s i)`!
      have harc_bd : ∀ i ∈ S j, ∀ k ∈ S j, k ∈ D.out i → a_s i - a_s k ≤ 3 * (U i - f_s i) := by
        intro i hi k hk hik
        have hi_unp : i ∈ unp := (Finset.mem_filter.mp hi).1
        have hk_unp : k ∈ unp := (Finset.mem_filter.mp hk).1
        have hσi : σ i = j := (Finset.mem_filter.mp hi).2
        have hσk : σ k = j := (Finset.mem_filter.mp hk).2
        have hsub : D.out k \ S j ⊆ (D.out i \ S j) ∪ ((D.gapSet i \ D.out j) \ S j) := fun u hu => by
          have huk : u ∈ D.out k := (Finset.mem_sdiff.mp hu).1
          have hunS : u ∉ S j := (Finset.mem_sdiff.mp hu).2
          by_cases hui : u ∈ D.out i
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hui, hunS⟩)
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
              ⟨(mem_gapSet D).mpr ⟨fun heq => D.oriented i k hik (heq ▸ huk), hui,
                fun hiu => qfree_no_triangle hQF le_rfl hik huk hiu⟩,
               fun hju => by
                 have hm : u ∈ D.out j ∩ D.out k := Finset.mem_inter.mpr ⟨hju, huk⟩
                 have hsk := hσ_sink k hk_unp; rw [hσk] at hsk; rw [hsk] at hm; simp at hm⟩,
              hunS⟩)
        have hsum_s := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub fun _ _ _ => (hp_pos _).le
        have hdj : Disjoint (D.out i \ S j) ((D.gapSet i \ D.out j) \ S j) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            ((mem_gapSet D).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).2.1
              (Finset.mem_sdiff.mp h1).1
        rw [Finset.sum_union hdj] at hsum_s
        have hdiff_U : ∑ u ∈ (D.gapSet i \ D.out j) \ S j, p u = U i - f_s i := by
          dsimp only [U, f_s]; rw [hσi]
          have hsp : D.gapSet i \ D.out j = ((D.gapSet i \ D.out j) \ S j) ∪ (D.gapSet i ∩ S j) := by
            ext u; simp only [mem_union, mem_sdiff, mem_inter]; constructor
            · rintro ⟨h1, h2⟩; by_cases hu : u ∈ S j
              · exact Or.inr ⟨h1, hu⟩
              · exact Or.inl ⟨⟨h1, h2⟩, hu⟩
            · rintro (⟨⟨h1, h2⟩, _⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨h1, fun hju => by
                  have hu_unp : u ∈ unp := (Finset.mem_filter.mp h2).1
                  have hσu : σ u = j := (Finset.mem_filter.mp h2).2
                  exact D.oriented u j (hσu ▸ (Finset.mem_inter.mp (hσ_mem u hu_unp)).1) hju⟩
          have hd : Disjoint ((D.gapSet i \ D.out j) \ S j) (D.gapSet i ∩ S j) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have := congrArg (fun s : Finset V => ∑ u ∈ s, p u) hsp
          rw [Finset.sum_union hd] at this; linarith only [this]
        have ho_i : D.outSum p i = m_s i + ∑ u ∈ D.out i \ S j, p u := by
          dsimp only [m_s]; unfold outSum
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
          congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        have ho_k : D.outSum p k = m_s k + ∑ u ∈ D.out k \ S j, p u := by
          dsimp only [m_s]; unfold outSum
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
          congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        dsimp only [a_s]; linarith only [hsum_s, hdiff_U, ho_i, ho_k, hBp i, hBp k]
      -- Exact cubic fiber nonnegativity: `6 v_j f - v_j D_j + ∑_{i→k} p_i p_k (a_i - a_k) ≥ 0`!
      set f_tot : ℝ := (∑ i ∈ S j, p i * f_s i) / 2
      set D_j : ℝ := ((v j) ^ 2 - ∑ i ∈ S j, (p i) ^ 2) / 2
      have hcubic_ge : v j * (3 * ∑ i ∈ S j, p i * U i - D_j) ≥
          6 * v j * f_tot - v j * D_j +
          ∑ i ∈ S j, ∑ k ∈ D.out i ∩ S j, p i * p k * (a_s i - a_s k) := by
        have h1 : 3 * ∑ i ∈ S j, p i * (U i - f_s i) = 3 * (∑ i ∈ S j, p i * U i) - 6 * f_tot := by
          dsimp only [f_tot]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
        have h2 : ∑ i ∈ S j, ∑ k ∈ D.out i ∩ S j, p i * p k * (a_s i - a_s k) ≤
            3 * v j * ∑ i ∈ S j, p i * (U i - f_s i) := by
          calc ∑ i ∈ S j, ∑ k ∈ D.out i ∩ S j, p i * p k * (a_s i - a_s k)
              ≤ ∑ i ∈ S j, ∑ k ∈ D.out i ∩ S j, p i * p k * (3 * (U i - f_s i)) :=
                Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
                  mul_le_mul_of_nonneg_left (harc_bd i hi k (Finset.mem_inter.mp hk).2 (Finset.mem_inter.mp hk).1)
                    (mul_nonneg (hp_pos i).le (hp_pos k).le)
            _ = ∑ i ∈ S j, 3 * (p i * (U i - f_s i)) * m_s i := Finset.sum_congr rfl fun i _ => by
                dsimp only [m_s]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ ∑ i ∈ S j, 3 * (p i * (U i - f_s i)) * v j := Finset.sum_le_sum fun i hi =>
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                  fun _ _ _ => (hp_pos _).le)
                  (mul_nonneg (by norm_num) (mul_nonneg (hp_pos i).le (by linarith only [hf_le_U i hi])))
            _ = 3 * v j * ∑ i ∈ S j, p i * (U i - f_s i) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have h1' : v j * (3 * ∑ i ∈ S j, p i * (U i - f_s i)) =
            v j * (3 * (∑ i ∈ S j, p i * U i) - 6 * f_tot) := congrArg (v j * ·) h1
        linarith only [h1', h2]
      -- Verify the 6-triple nonnegativity table directly via `p_i p_k p_l`!
      have hcubic_nn : 0 ≤ 6 * v j * f_tot - v j * D_j +
          ∑ i ∈ S j, ∑ k ∈ D.out i ∩ S j, p i * p k * (a_s i - a_s k) := by
        set fI : V → V → ℝ := fun u w => if w ∈ D.gapSet u then 1 else 0
        set aI : V → V → ℝ := fun u w => if w ∈ D.out u then 1 else 0
        set dI : V → V → ℝ := fun u w => if u = w then 1 else 0
        set ψ : V → V → V → ℝ := fun a b c =>
          3 * fI a b - (1 - dI a b) / 2 + aI a b * (dI a c - dI b c + 3 * aI a c - 3 * aI b c)
        have hf_exp : 6 * v j * f_tot =
            ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * (3 * fI i k) := by
          have h1 : 6 * v j * f_tot = 3 * v j * ∑ i ∈ S j, p i * f_s i := by
            dsimp only [f_tot]; ring
          rw [h1]; dsimp only [v, f_s]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hki : ∑ k ∈ D.gapSet i ∩ S j, p k = ∑ k ∈ S j, p k * fI i k := by
            rw [show D.gapSet i ∩ S j = (S j).filter (· ∈ D.gapSet i) by ext k; simp [and_comm],
                Finset.sum_filter]
            exact Finset.sum_congr rfl fun k _ => by dsimp only [fI]; split_ifs <;> ring
          rw [hki, show p i * ∑ k ∈ S j, p k * fI i k = ∑ k ∈ S j, p i * (p k * fI i k)
                from Finset.mul_sum _ _ _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show 3 * (∑ l ∈ S j, p l) * (p i * (p k * fI i k)) =
                (∑ l ∈ S j, p l) * (3 * p i * p k * fI i k) by ring, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
        have hD_exp : v j * D_j =
            ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ((1 - dI i k) / 2) := by
          have hD2 : 2 * D_j = ∑ i ∈ S j, ∑ k ∈ S j, p i * p k * (1 - dI i k) := by
            dsimp only [D_j, v]
            have hsq : (∑ i ∈ S j, p i) ^ 2 = ∑ i ∈ S j, ∑ k ∈ S j, p i * p k := by
              rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            have hdiag : ∑ i ∈ S j, (p i) ^ 2 = ∑ i ∈ S j, ∑ k ∈ S j, p i * p k * dI i k :=
              Finset.sum_congr rfl fun i hi => by
                dsimp only [dI]
                simp_rw [mul_ite, mul_one, mul_zero]
                rw [Finset.sum_ite_eq, ite_eq_left hi, sq]
            linarith only [hsq, hdiag, show ∑ i ∈ S j, ∑ k ∈ S j, p i * p k * (1 - dI i k) =
                (∑ i ∈ S j, ∑ k ∈ S j, p i * p k) - ∑ i ∈ S j, ∑ k ∈ S j, p i * p k * dI i k by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]]
          have h1 : v j * D_j = (∑ l ∈ S j, p l) * (∑ i ∈ S j, ∑ k ∈ S j, p i * p k * ((1 - dI i k) / 2)) := by
            have : D_j = ∑ i ∈ S j, ∑ k ∈ S j, p i * p k * ((1 - dI i k) / 2) := by
              have := congrArg (· / 2) hD2
              rw [Finset.sum_div] at this
              rw [show (2 * D_j) / 2 = D_j by ring] at this
              rw [this]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
            rw [this]
          rw [h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
        have hdiff_pt : ∀ i ∈ S j, ∀ k ∈ S j,
            a_s i - a_s k = ∑ l ∈ S j, p l * (dI i l - dI k l + 3 * aI i l - 3 * aI k l) := by
          intro i hi k hk
          dsimp only [a_s, m_s, dI, aI]
          have hpi : p i = ∑ l ∈ S j, p l * (if i = l then 1 else 0) := by
            simp_rw [mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq, ite_eq_left hi]
          have hpk : p k = ∑ l ∈ S j, p l * (if k = l then 1 else 0) := by
            simp_rw [mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq, ite_eq_left hk]
          have hmi : ∑ u ∈ D.out i ∩ S j, p u = ∑ l ∈ S j, p l * (if l ∈ D.out i then 1 else 0) := by
            rw [show D.out i ∩ S j = (S j).filter (· ∈ D.out i) by ext u; simp [and_comm], Finset.sum_filter]
            exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
          have hmk : ∑ u ∈ D.out k ∩ S j, p u = ∑ l ∈ S j, p l * (if l ∈ D.out k then 1 else 0) := by
            rw [show D.out k ∩ S j = (S j).filter (· ∈ D.out k) by ext u; simp [and_comm], Finset.sum_filter]
            exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
          rw [hpi, hpk, hmi, hmk]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        have ha_exp : ∑ i ∈ S j, ∑ k ∈ D.out i ∩ S j, p i * p k * (a_s i - a_s k) =
            ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j,
              p i * p k * p l * (aI i k * (dI i l - dI k l + 3 * aI i l - 3 * aI k l)) :=
          Finset.sum_congr rfl fun i hi => by
            rw [show D.out i ∩ S j = (S j).filter (· ∈ D.out i) by ext k; simp [and_comm],
                Finset.sum_filter]
            exact Finset.sum_congr rfl fun k hk => by
              split_ifs with hik
              · rw [hdiff_pt i hi k hk, Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ => by
                  simp only [aI, hik, ite_true, one_mul]; ring
              · simp only [aI, hik, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
        have hLHS : 6 * v j * f_tot - v j * D_j +
            ∑ i ∈ S j, ∑ k ∈ D.out i ∩ S j, p i * p k * (a_s i - a_s k) =
            ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i k l := by
          rw [hf_exp, hD_exp, ha_exp]
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun l _ => by dsimp only [ψ]; ring
        -- Symmetrize over the 6 permutations of `(i, k, l)` and check nonnegativity pointwise!
        have hsym6 : 6 * (∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i k l) =
            ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j,
              p i * p k * p l * (ψ i k l + ψ i l k + ψ k i l + ψ k l i + ψ l i k + ψ l k i) := by
          have hp1 : ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i l k =
              ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i k l :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun l _ => by ring
          have hp2 : ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ k i l =
              ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i k l := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
          have hp3 : ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ k l i =
              ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i k l := by
            calc ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ k l i
                = ∑ k ∈ S j, ∑ i ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ k l i := Finset.sum_comm
              _ = ∑ k ∈ S j, ∑ l ∈ S j, ∑ i ∈ S j, p i * p k * p l * ψ k l i :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
          have hp4 : ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ l i k =
              ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i k l := by
            calc ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ l i k
                = ∑ i ∈ S j, ∑ l ∈ S j, ∑ k ∈ S j, p i * p k * p l * ψ l i k :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l ∈ S j, ∑ i ∈ S j, ∑ k ∈ S j, p i * p k * p l * ψ l i k := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
          have hp5 : ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ l k i =
              ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i k l := by
            calc ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ l k i
                = ∑ i ∈ S j, ∑ l ∈ S j, ∑ k ∈ S j, p i * p k * p l * ψ l k i :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l ∈ S j, ∑ i ∈ S j, ∑ k ∈ S j, p i * p k * p l * ψ l k i := Finset.sum_comm
              _ = ∑ l ∈ S j, ∑ k ∈ S j, ∑ i ∈ S j, p i * p k * p l * ψ l k i :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [mul_add, Finset.sum_add_distrib, hp1, hp2, hp3, hp4, hp5]; ring
        have hS3_nn : ∀ a b c : V, 0 ≤ ψ a b c + ψ a c b + ψ b a c + ψ b c a + ψ c a b + ψ c b a := by
          intro a b c
          have hno_tri : ∀ x y z : V, y ∈ D.out x → z ∈ D.out y → x ∈ D.out z → False :=
            fun x y z h1 h2 h3 => qfree_no_triangle hQF le_rfl h1 h2 h3
          have hfg : ∀ x y : V, fI x y = if x ≠ y ∧ y ∉ D.out x ∧ x ∉ D.out y then 1 else 0 := fun x y => by
            dsimp only [fI]; simp [mem_gapSet, ne_comm]
          have hor : ∀ x y : V, x ∈ D.out y → y ∈ D.out x → False := fun x y h1 h2 => D.oriented y x h1 h2
          dsimp only [ψ]; simp_rw [hfg]
          dsimp only [aI, dI]
          by_cases hab : a = b
          · subst hab
            by_cases hac : a = c
            · subst hac; simp [D.loopless]
            · by_cases h1 : c ∈ D.out a
              · have h2 : a ∉ D.out c := fun h => hor a c h h1
                simp [hac, Ne.symm hac, h1, h2, D.loopless]; norm_num
              · by_cases h2 : a ∈ D.out c
                · simp [hac, Ne.symm hac, h1, h2, D.loopless]; norm_num
                · simp [hac, Ne.symm hac, h1, h2, D.loopless]; norm_num
          · by_cases hac : a = c
            · subst hac
              by_cases h1 : b ∈ D.out a
              · have h2 : a ∉ D.out b := fun h => hor a b h h1
                simp [hab, Ne.symm hab, h1, h2, D.loopless]; norm_num
              · by_cases h2 : a ∈ D.out b
                · simp [hab, Ne.symm hab, h1, h2, D.loopless]; norm_num
                · simp [hab, Ne.symm hab, h1, h2, D.loopless]; norm_num
            · by_cases hbc : b = c
              · subst hbc
                by_cases h1 : b ∈ D.out a
                · have h2 : a ∉ D.out b := fun h => hor a b h h1
                  simp [hab, Ne.symm hab, h1, h2, D.loopless]; norm_num
                · by_cases h2 : a ∈ D.out b
                  · simp [hab, Ne.symm hab, h1, h2, D.loopless]; norm_num
                  · simp [hab, Ne.symm hab, h1, h2, D.loopless]; norm_num
              · -- All three distinct: exhaustive check excluding directed triangles!
                by_cases h1 : b ∈ D.out a <;> by_cases h2 : a ∈ D.out b
                · exact (hor a b h2 h1).elim
                · by_cases h3 : c ∈ D.out a <;> by_cases h4 : a ∈ D.out c
                  · exact (hor a c h4 h3).elim
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · exact (hno_tri a b c h1 h5 h4).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                · by_cases h3 : c ∈ D.out a <;> by_cases h4 : a ∈ D.out c
                  · exact (hor a c h4 h3).elim
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · exact (hno_tri b a c h2 h3 h6).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                · by_cases h3 : c ∈ D.out a <;> by_cases h4 : a ∈ D.out c
                  · exact (hor a c h4 h3).elim
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                  · by_cases h5 : c ∈ D.out b <;> by_cases h6 : b ∈ D.out c
                    · exact (hor b c h6 h5).elim
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
                    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, h1, h2, h3, h4, h5, h6]; norm_num
        have hnn : 0 ≤ ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j,
            p i * p k * p l * (ψ i k l + ψ i l k + ψ k i l + ψ k l i + ψ l i k + ψ l k i) :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (hp_pos i).le (hp_pos k).le) (hp_pos l).le) (hS3_nn i k l)
        have hres : 0 ≤ ∑ i ∈ S j, ∑ k ∈ S j, ∑ l ∈ S j, p i * p k * p l * ψ i k l := by
          linarith only [hsym6, hnn]
        exact hLHS.symm ▸ hres
      nlinarith only [hcubic_ge, hcubic_nn, hvj_pos]
    · dsimp only [v]; rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  have hdisj_pu : Disjoint paid unp :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion_pu : paid ∪ unp = X := by
    ext i; simp only [paid, unp, mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_or_gt (p i / 6) (g i - d i) with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have hsum_X : ∑ i ∈ X, p i * (g i - d i) =
      (∑ i ∈ paid, p i * (g i - d i)) + ∑ j : V, ∑ i ∈ S j, p i * (g i - d i) := by
    have hsp := Finset.sum_union (s₁ := paid) (s₂ := unp) (f := fun i => p i * (g i - d i)) hdisj_pu
    rw [hunion_pu] at hsp; rw [hsp]; congr 1
    calc ∑ i ∈ unp, p i * (g i - d i)
        = ∑ j : V, ∑ i ∈ unp, if σ i = j then p i * (g i - d i) else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by simp
      _ = ∑ j : V, ∑ i ∈ S j, p i * (g i - d i) := Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_filter]
  have h3_sum : 0 ≤ 3 * ∑ i ∈ X, p i * (g i - d i) := by
    rw [hsum_X, mul_add]
    have hpaid : (∑ i ∈ paid, (p i) ^ 2) / 2 ≤ 3 * ∑ i ∈ paid, p i * (g i - d i) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hge := (Finset.mem_filter.mp hi).2
      nlinarith only [hge, hp_pos i]
    have hfib_sum : ∑ j : V, ((∑ i ∈ S j, (p i) ^ 2) / 2 - p j * v j + (v j) ^ 2 / 2) ≤
        3 * ∑ j : V, ∑ i ∈ S j, p i * (g i - d i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have he_nn : 0 ≤ 3 * ∑ i ∈ S j, p i * e i :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hp_pos _).le (Finset.sum_nonneg fun _ _ => (hp_pos _).le))
      have hsum_j : 3 * ∑ i ∈ S j, p i * (g i - d i) =
          (∑ i ∈ S j, (p i) ^ 2) - p j * v j + (3 * ∑ i ∈ S j, p i * U i) + 3 * ∑ i ∈ S j, p i * e i := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun i hi => show 3 * (p i * (g i - d i)) =
              (p i) ^ 2 - p i * p j + 3 * (p i * U i) + 3 * (p i * e i) by
            have := hrow_id i (Finset.mem_filter.mp hi).1
            rw [(Finset.mem_filter.mp hi).2] at this
            linear_combination p i * this,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp only [v]; ring
      linarith only [hsum_j, hfib_ineq j, he_nn]
    have hunp_sq : ∑ j : V, ∑ i ∈ S j, (p i) ^ 2 = ∑ i ∈ unp, (p i) ^ 2 := by
      calc ∑ j : V, ∑ i ∈ S j, (p i) ^ 2
          = ∑ j : V, ∑ i ∈ unp, if σ i = j then (p i) ^ 2 else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
        _ = ∑ i ∈ unp, ∑ j : V, if σ i = j then (p i) ^ 2 else 0 := Finset.sum_comm
        _ = ∑ i ∈ unp, (p i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp
    have hX_sq : (∑ i ∈ paid, (p i) ^ 2) + ∑ i ∈ unp, (p i) ^ 2 = ∑ j ∈ X, (p j) ^ 2 := by
      rw [← Finset.sum_union hdisj_pu, hunion_pu]
    have hv_zero : ∀ j ∉ X, v j = 0 := fun j hj => Finset.sum_eq_zero fun i hi =>
      absurd ((Finset.mem_filter.mp hi).2 ▸ (Finset.mem_inter.mp (hσ_mem i (Finset.mem_filter.mp hi).1)).2) hj
    have hsum_v : ∑ j : V, (-p j * v j + (v j) ^ 2 / 2) = ∑ j ∈ X, (-p j * v j + (v j) ^ 2 / 2) :=
      (Finset.sum_subset (Finset.subset_univ X) fun j _ hj => by simp [hv_zero j hj]).symm
    have htot_eq : (∑ i ∈ paid, (p i) ^ 2) / 2 +
        ∑ j : V, ((∑ i ∈ S j, (p i) ^ 2) / 2 - p j * v j + (v j) ^ 2 / 2) =
        ∑ j ∈ X, (p j - v j) ^ 2 / 2 := by
      have hsp1 : ∑ j : V, ((∑ i ∈ S j, (p i) ^ 2) / 2 - p j * v j + (v j) ^ 2 / 2) =
          (∑ j : V, ∑ i ∈ S j, (p i) ^ 2) / 2 + ∑ j : V, (-p j * v j + (v j) ^ 2 / 2) := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsp1, hunp_sq, hsum_v]
      have hadd : (∑ i ∈ paid, (p i) ^ 2) / 2 + (∑ i ∈ unp, (p i) ^ 2) / 2 =
          (∑ j ∈ X, (p j) ^ 2) / 2 := by linarith only [hX_sq]
      rw [show (∑ i ∈ paid, (p i) ^ 2) / 2 + ((∑ i ∈ unp, (p i) ^ 2) / 2 +
            ∑ j ∈ X, (-p j * v j + (v j) ^ 2 / 2)) =
          ((∑ i ∈ paid, (p i) ^ 2) / 2 + (∑ i ∈ unp, (p i) ^ 2) / 2) +
            ∑ j ∈ X, (-p j * v j + (v j) ^ 2 / 2) by ring,
        hadd, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hsq_nn : 0 ≤ ∑ j ∈ X, (p j - v j) ^ 2 / 2 :=
      Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
    linarith only [hpaid, hfib_sum, htot_eq, hsq_nn]
  linarith only [h3_sum]

/-! ### 5. Turn 24 Theorem 5 (`§5`): Pure CH Minimum Boundary Column -/

/-- **Turn 24 Theorem 5 (`dag_turn24_uhp_datg.md`, §5):**
At a pure CH minimum (`K = I + q A - J`, `H = K⁻¹ ≥ 0` entrywise, `p = B⁻¹ 1 > 0`, `P < 1`)
whose proper vertex deletions all satisfy `SatisfiesThreshold q`:
1. Every off-diagonal entry of `H` is strictly positive (`∀ i j, i ≠ j → 0 < H i j`);
2. If `H j j = 0`, then on `Y = univ.erase j` the vector `w_Y / (∑ w_Y)` is a positive balanced
   tight equalizer (`B_Y w_Y = σ 1`, `B_Yᵀ w_Y = σ 1`, `w_Y > 0`). -/
theorem boundary_column_offdiag_pos_and_zero_diag {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    (H : Matrix V V ℝ)
    (hH_nn : ∀ i j, 0 ≤ H i j)
    (hKH : ∀ i j, H i j + (q : ℝ) * D.outSum (fun k => H k j) i - (∑ k : V, H k j) =
      if i = j then 1 else 0)
    (hdel : ∀ v : V, (D.induced (univ.erase v)).SatisfiesThreshold q) :
    (∀ i j, i ≠ j → 0 < H i j) ∧
    (∀ j : V, H j j = 0 →
      let σ : ℝ := ∑ k : V, H k j
      0 < σ ∧ (∀ i, i ≠ j → 0 < H i j) ∧
      (∀ i, i ≠ j → H i j + (q : ℝ) * D.outSum (fun k => H k j) i = σ) ∧
      (∀ i, i ≠ j → H i j + (q : ℝ) * D.inSum (fun k => H k j) i = σ)) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  -- Recover matrix form `K * H = 1`, hence `H * K = 1` and `Hᵀ * Kᵀ = 1`!
  let K : Matrix V V ℝ := Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) + (q : ℝ) * (if j ∈ D.out i then 1 else 0) - 1
  have hKH_mat : K * H = 1 := by
    ext i j; simp only [Matrix.mul_apply, K, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∑ k : V, ((if i = k then (1 : ℝ) else 0) + (q : ℝ) * (if k ∈ D.out i then 1 else 0) - 1) * H k j =
        H i j + (q : ℝ) * D.outSum (fun k => H k j) i - ∑ k : V, H k j := by
      unfold outSum
      have hs1 : ∑ k : V, (if i = k then (1 : ℝ) else 0) * H k j = H i j := by
        simp [ite_mul]
      have hs2 : ∑ k : V, (if k ∈ D.out i then (1 : ℝ) else 0) * H k j = ∑ k ∈ D.out i, H k j := by
        calc ∑ k : V, (if k ∈ D.out i then (1 : ℝ) else 0) * H k j
            = ∑ k : V, if k ∈ D.out i then H k j else 0 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          _ = ∑ k ∈ D.out i, H k j := by rw [← Finset.sum_filter]; congr 1; ext k; simp
      calc ∑ k : V, ((if i = k then (1 : ℝ) else 0) + (q : ℝ) * (if k ∈ D.out i then 1 else 0) - 1) * H k j
          = (∑ k : V, (if i = k then (1 : ℝ) else 0) * H k j) +
            (q : ℝ) * (∑ k : V, (if k ∈ D.out i then (1 : ℝ) else 0) * H k j) - ∑ k : V, H k j := by
              rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = H i j + (q : ℝ) * ∑ k ∈ D.out i, H k j - ∑ k : V, H k j := by rw [hs1, hs2]
    rw [h1, hKH i j]
  have hHK_mat : H * K = 1 := (mul_eq_one_comm (a := K) (b := H)).mp hKH_mat
  have hHTKT : Hᵀ * Kᵀ = 1 := by
    rw [← Matrix.transpose_mul, hKH_mat, Matrix.transpose_one]
  -- Helper: `thresholdV` change under perturbation `w ↦ w + t • e_i` when `w i` is perturbed at fixed threshold `σ`.
  have hpert_ub : ∀ (w : V → ℝ) (σ : ℝ) (i : V) (t : ℝ), (∀ k, 0 ≤ w k) → 0 ≤ t →
      (∀ k, 0 ≤ σ - (q : ℝ) * D.outSum w k ∨ σ - (q : ℝ) * D.outSum w k = -1) →
      (∀ k, k ≠ i → σ - (q : ℝ) * D.outSum w k = w k ∨
        (σ - (q : ℝ) * D.outSum w k = -1 ∧ w k = 0)) →
      thresholdV q D (fun k => w k + if k = i then t else 0) σ -
        thresholdV q D w σ ≤
        t * ((2 / ((q : ℝ) - 2)) * ((q : ℝ) * D.gapSum w i) -
          2 * (q : ℝ) * D.inSum w i) +
        (q : ℝ) ^ 2 * t ^ 2 * ((D.inn i).card : ℝ) := by
    intro w σ i t hw_nn_arg ht _ hres_k
    let w' (k : V) : ℝ := w k + if k = i then t else 0
    have hout' : ∀ k : V, D.outSum w' k = D.outSum w k + if i ∈ D.out k then t else 0 := fun k => by
      unfold outSum; dsimp only [w']; rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_ite_eq']
    have hgap' : D.gapQuad w' = D.gapQuad w + 2 * t * D.gapSum w i := by
      unfold gapQuad
      have hgs : ∀ k : V, D.gapSum w' k = D.gapSum w k + if i ∈ D.gapSet k then t else 0 := fun k => by
        unfold gapSum; dsimp only [w']; rw [Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_ite_eq']
      calc ∑ k : V, w' k * D.gapSum w' k
          = ∑ k : V, (w k * D.gapSum w k +
              t * (if k = i then D.gapSum w k else 0) +
              t * (w k * if i ∈ D.gapSet k then 1 else 0) +
              t ^ 2 * (if k = i ∧ i ∈ D.gapSet k then 1 else 0)) :=
            Finset.sum_congr rfl fun k _ => by
              dsimp only [w']; rw [hgs k]; by_cases h1 : k = i <;> by_cases h2 : i ∈ D.gapSet k <;> simp [h1, h2] <;> ring
        _ = D.gapQuad w + t * D.gapSum w i + t * D.gapSum w i + 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 1; congr 1; congr 1
            · rw [Finset.sum_ite_eq']; simp
            · congr 1; unfold gapSum
              calc ∑ k : V, w k * (if i ∈ D.gapSet k then (1 : ℝ) else 0)
                  = ∑ k : V, if k ∈ D.gapSet i then w k else 0 :=
                    Finset.sum_congr rfl fun k _ => by
                      by_cases hk : i ∈ D.gapSet k
                      · have hk' : k ∈ D.gapSet i := (D.gapSet_symm).mp hk
                        simp [hk, hk']
                      · have hk' : k ∉ D.gapSet i := fun h => hk ((D.gapSet_symm).mpr h)
                        simp [hk, hk']
                _ = ∑ k ∈ D.gapSet i, w k := by rw [← Finset.sum_filter]; congr 1; ext k; simp
            · simp
        _ = D.gapQuad w + 2 * t * D.gapSum w i := by ring
    have hterm : ∀ k : V,
        (max 0 (σ - (q : ℝ) * D.outSum w' k)) ^ 2 - (max 0 (σ - (q : ℝ) * D.outSum w k)) ^ 2 ≤
        if k ∈ D.inn i then -2 * (q : ℝ) * t * w k + (q : ℝ) ^ 2 * t ^ 2 else 0 := fun k => by
      rw [hout' k]
      by_cases hki : k ∈ D.inn i
      · have hiO : i ∈ D.out k := (mem_inn D).mp hki
        have hkne : k ≠ i := fun h => D.loopless i (h ▸ hiO)
        simp only [hki, hiO, ite_true]
        rcases hres_k k hkne with hwk | ⟨hm1, hw0⟩
        · rw [show σ - (q : ℝ) * (D.outSum w k + t) = w k - (q : ℝ) * t by linarith only [hwk],
              show σ - (q : ℝ) * D.outSum w k = w k by linarith only [hwk]]
          have hw_nn : 0 ≤ w k := hw_nn_arg k
          by_cases hpos : 0 ≤ w k - (q : ℝ) * t
          · rw [max_eq_right hpos, max_eq_right hw_nn]; nlinarith only
          · rw [max_eq_left (le_of_not_ge hpos), max_eq_right hw_nn]
            nlinarith only [sq_nonneg (w k - (q : ℝ) * t)]
        · rw [show σ - (q : ℝ) * (D.outSum w k + t) = -1 - (q : ℝ) * t by linarith only [hm1],
              show σ - (q : ℝ) * D.outSum w k = -1 by linarith only [hm1], hw0,
              max_eq_left (by nlinarith only [ht, hq_pos]), max_eq_left (by norm_num)]
          norm_num; nlinarith only [sq_nonneg ((q : ℝ) * t)]
      · have hiO : i ∉ D.out k := fun h => hki ((mem_inn D).mpr h)
        simp [hki, hiO]
    have hsum_le : (∑ k : V, (max 0 (σ - (q : ℝ) * D.outSum w' k)) ^ 2) -
        (∑ k : V, (max 0 (σ - (q : ℝ) * D.outSum w k)) ^ 2) ≤
        -2 * (q : ℝ) * t * D.inSum w i + (q : ℝ) ^ 2 * t ^ 2 * ((D.inn i).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k : V, ((max 0 (σ - (q : ℝ) * D.outSum w' k)) ^ 2 -
              (max 0 (σ - (q : ℝ) * D.outSum w k)) ^ 2)
          ≤ ∑ k : V, if k ∈ D.inn i then -2 * (q : ℝ) * t * w k + (q : ℝ) ^ 2 * t ^ 2 else 0 :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = ∑ k ∈ D.inn i, (-2 * (q : ℝ) * t * w k + (q : ℝ) ^ 2 * t ^ 2) := by
            rw [← Finset.sum_filter]; congr 1; ext k; simp [mem_inn]
        _ = -2 * (q : ℝ) * t * D.inSum w i + (q : ℝ) ^ 2 * t ^ 2 * ((D.inn i).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            unfold inSum; ring
    unfold thresholdV; rw [hgap']
    have hg_term : ((q : ℝ) / ((q : ℝ) - 2)) * (2 * t * D.gapSum w i) =
        t * ((2 / ((q : ℝ) - 2)) * ((q : ℝ) * D.gapSum w i)) := by ring
    linarith only [hsum_le, hg_term]
  -- Step 1: A column with a zero must have `H j j = 0`.
  have hcol_ineq : ∀ j : V, (∃ i, H i j = 0) → H j j = 0 := by
    intro j ⟨i0, hi0⟩
    let w (i : V) : ℝ := H i j
    set σ : ℝ := ∑ k : V, w k
    have hw_nn : ∀ i, 0 ≤ w i := fun i => hH_nn i j
    have hBw : ∀ i, w i + (q : ℝ) * D.outSum w i = σ + if i = j then 1 else 0 := fun i => by
      have := hKH i j; dsimp only [w, σ] at *; linarith only [this]
    have hσ_nn : 0 ≤ σ := Finset.sum_nonneg fun i _ => hw_nn i
    have hdel0 := hdel i0 (fun i => w i.1) (fun i => hw_nn i.1) σ hσ_nn
    have hfull : σ ^ 2 ≤ thresholdV q D w σ := by
      have hsp := thresholdV_erase_set q D {i0} w σ (by simp [w, hi0])
      have hsq : 0 ≤ ∑ i ∈ ({i0} : Finset V), (max 0 (σ - (q : ℝ) * D.outSum w i)) ^ 2 := by
        simp
      have hU_eq : (univ \ ({i0} : Finset V)) = univ.erase i0 := by ext a; simp
      rw [hU_eq] at hsp; linarith only [hdel0, hsp, hsq]
    have hres_eq : ∀ i, σ - (q : ℝ) * D.outSum w i = w i - if i = j then 1 else 0 := fun i => by
      linarith only [hBw i]
    have hres_sum : ∑ i : V, (max 0 (σ - (q : ℝ) * D.outSum w i)) ^ 2 =
        (∑ i : V, (w i) ^ 2) - (w j) ^ 2 + (max 0 (w j - 1)) ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => by rw [hres_eq i]]
      rw [← Finset.add_sum_erase univ _ (mem_univ j), ← Finset.add_sum_erase univ (fun i => (w i) ^ 2) (mem_univ j)]
      simp only [ite_true]
      have her : ∑ i ∈ univ.erase j, (max 0 (w i - if i = j then 1 else 0)) ^ 2 =
          ∑ i ∈ univ.erase j, (w i) ^ 2 := Finset.sum_congr rfl fun i hi => by
        simp [(Finset.mem_erase.mp hi).1, max_eq_right (hw_nn i)]
      rw [her]; ring
    have hgap_eq : ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad w =
        σ ^ 2 - (∑ i : V, (w i) ^ 2) - 2 / ((q : ℝ) - 2) * w j := by
      have hgq := D.gapQuad_eq_sq_sub w
      have hsum_wB : ∑ i : V, w i * (w i + (q : ℝ) * D.outSum w i) = σ ^ 2 + w j := by
        rw [Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (hBw i)]
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', mem_univ, ite_true]
        dsimp only [σ]; ring
      have h2q : 2 * (q : ℝ) * ∑ i : V, w i * D.outSum w i =
          2 * σ ^ 2 + 2 * w j - 2 * ∑ i : V, (w i) ^ 2 := by
        have hsp : ∑ i : V, w i * (w i + (q : ℝ) * D.outSum w i) =
            (∑ i : V, (w i) ^ 2) + (q : ℝ) * ∑ i : V, w i * D.outSum w i := by
          rw [Finset.sum_congr rfl fun i _ => show w i * (w i + (q : ℝ) * D.outSum w i) =
                (w i) ^ 2 + (q : ℝ) * (w i * D.outSum w i) by ring,
            Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith only [hsum_wB, hsp]
      have hh_ne : (q : ℝ) - 2 ≠ 0 := hh_pos.ne'
      have hsub_t : (q : ℝ) * D.gapQuad w = (q : ℝ) * (∑ i : V, w i) ^ 2 - (q : ℝ) * (∑ i : V, (w i) ^ 2) -
          (2 * (q : ℝ) * ∑ i : V, w i * D.outSum w i) := by linear_combination (q : ℝ) * hgq
      have hval : (q : ℝ) * D.gapQuad w = ((q : ℝ) - 2) * (∑ i : V, w i) ^ 2 -
          ((q : ℝ) - 2) * (∑ i : V, (w i) ^ 2) - 2 * w j := by
        dsimp only [σ] at h2q; linear_combination hsub_t - h2q
      dsimp only [σ] at hgq h2q ⊢
      field_simp [hh_ne]
      linarith only [hval]
    unfold thresholdV at hfull
    rw [hres_sum, hgap_eq] at hfull
    by_contra hne0
    have hwj_pos : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hne0)
    by_cases h1 : w j ≤ 1
    · rw [max_eq_left (by linarith only [h1])] at hfull
      have hneg : 0 < 2 / ((q : ℝ) - 2) * w j :=
        mul_pos (div_pos (by norm_num) hh_pos) hwj_pos
      nlinarith only [hfull, hneg, sq_nonneg (w j)]
    · push Not at h1
      rw [max_eq_right (by linarith only [h1])] at hfull
      have h2w : (max 0 (w j - 1)) ^ 2 = (w j - 1) ^ 2 := by rw [max_eq_right (by linarith only [h1])]
      -- Actually `(w j - 1)² - (w j)² - (2/(q-2)) w j = 1 - (2 + 2/(q-2)) w j = 1 - (2(q-1)/(q-2)) w j < 0`!
      have hcoeff : 1 < (2 + 2 / ((q : ℝ) - 2)) * w j := by
        have hpos_d : 0 < 2 / ((q : ℝ) - 2) := div_pos (by norm_num) hh_pos
        nlinarith only [h1, hpos_d]
      nlinarith only [hfull, hcoeff]
  -- Step 2: When `H j j = 0`, `w_Y > 0` and `(Kᵀ w)_i = 0` for all `i ≠ j`!
  have hzero_col : ∀ j : V, H j j = 0 →
      0 < (∑ k : V, H k j) ∧ (∀ i, i ≠ j → 0 < H i j) ∧
      (∀ i, i ≠ j → H i j + (q : ℝ) * D.outSum (fun k => H k j) i = ∑ k : V, H k j) ∧
      (∀ i, i ≠ j → H i j + (q : ℝ) * D.inSum (fun k => H k j) i = ∑ k : V, H k j) := by
    intro j hjj
    let w (i : V) : ℝ := H i j
    set σ : ℝ := ∑ k : V, w k
    have hw_nn : ∀ i, 0 ≤ w i := fun i => hH_nn i j
    have hBw : ∀ i, w i + (q : ℝ) * D.outSum w i = σ + if i = j then 1 else 0 := fun i => by
      have := hKH i j; dsimp only [w, σ] at *; linarith only [this]
    have hσ_pos : 0 < σ := by
      by_contra hle; push Not at hle
      have hσ0 : σ = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => hw_nn i)
      have hw0 : ∀ i, w i = 0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hw_nn k).mp hσ0 i (mem_univ i)
      have := hBw j; simp [hw0, outSum, hσ0] at this
    have htight : ∀ i, i ≠ j → w i + (q : ℝ) * D.outSum w i = σ := fun i hij => by
      simpa [hij] using hBw i
    have hres_all : ∀ k, k = j → σ - (q : ℝ) * D.outSum w k = -1 ∧ w k = 0 := fun k hk => by
      subst hk; have hB := hBw k; rw [ite_eq_left rfl] at hB
      exact ⟨by linarith only [hB, show w k = 0 from hjj], hjj⟩
    have hres_opt : ∀ k, σ - (q : ℝ) * D.outSum w k = w k - if k = j then 1 else 0 := fun k => by
      linarith only [hBw k]
    have hV_eq : thresholdV q D w σ = σ ^ 2 := by
      have hres_sum : ∑ i : V, (max 0 (σ - (q : ℝ) * D.outSum w i)) ^ 2 = ∑ i : V, (w i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          rw [hres_opt i]; by_cases h : i = j
          · subst h; rw [ite_eq_left rfl, show w i = 0 from hjj]; norm_num
          · simp [h, max_eq_right (hw_nn i)]
      have hgap_eq : ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad w = σ ^ 2 - ∑ i : V, (w i) ^ 2 := by
        have hgq := D.gapQuad_eq_sq_sub w
        have hsum_wB : ∑ i : V, w i * (w i + (q : ℝ) * D.outSum w i) = σ ^ 2 := by
          rw [Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (hBw i)]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', mem_univ, ite_true, show w j = 0 from hjj, add_zero]
          dsimp only [σ]; ring
        have h2q : 2 * (q : ℝ) * ∑ i : V, w i * D.outSum w i = 2 * σ ^ 2 - 2 * ∑ i : V, (w i) ^ 2 := by
          have hsp : ∑ i : V, w i * (w i + (q : ℝ) * D.outSum w i) =
              (∑ i : V, (w i) ^ 2) + (q : ℝ) * ∑ i : V, w i * D.outSum w i := by
            rw [Finset.sum_congr rfl fun i _ => show w i * (w i + (q : ℝ) * D.outSum w i) =
                  (w i) ^ 2 + (q : ℝ) * (w i * D.outSum w i) by ring,
              Finset.sum_add_distrib, ← Finset.mul_sum]
          linarith only [hsum_wB, hsp]
        have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
        have hh_ne : (q : ℝ) - 2 ≠ 0 := hh_pos.ne'
        dsimp only [σ] at hgq h2q ⊢
        field_simp [hh_ne, hq_ne]; linear_combination (q : ℝ) * hgq - h2q
      unfold thresholdV; linarith only [hres_sum, hgap_eq]
    have hlin_id : ∀ i : V, (2 / ((q : ℝ) - 2)) * ((q : ℝ) * D.gapSum w i) -
        2 * (q : ℝ) * D.inSum w i =
        -(2 / ((q : ℝ) - 2)) * (((q : ℝ) - 1) * (w i + (q : ℝ) * D.inSum w i - σ) +
          if i = j then 1 else 0) := fun i => by
      have hp := D.partition_sum w i
      have hB := hBw i
      have hh_ne : (q : ℝ) - 2 ≠ 0 := hh_pos.ne'
      dsimp only [σ] at hp hB ⊢
      by_cases hij : i = j
      · subst hij; simp only [ite_true] at hB ⊢
        field_simp [hh_ne]; linear_combination (q : ℝ) * hp - hB
      · simp only [hij, ite_false] at hB ⊢
        field_simp [hh_ne]; linear_combination (q : ℝ) * hp - hB
    -- `Kᵀ w ≤ t0 • e_j` with `t0 = (Kᵀ w)_j`!
    have hKTw_le : ∀ i : V, i ≠ j → w i + (q : ℝ) * D.inSum w i - σ ≤ 0 := by
      intro i hij
      by_contra hgt; push Not at hgt
      set α : ℝ := (2 / ((q : ℝ) - 2)) * ((q : ℝ) - 1) * (w i + (q : ℝ) * D.inSum w i - σ)
      have hα_pos : 0 < α := mul_pos (mul_pos (div_pos (by norm_num) hh_pos) (by linarith only [hq3])) hgt
      set C : ℝ := (q : ℝ) ^ 2 * ((D.inn i).card : ℝ)
      set t : ℝ := α / (2 * (C + 1))
      have ht_pos : 0 < t := div_pos hα_pos (by positivity)
      let w' (k : V) : ℝ := w k + if k = i then t else 0
      have hw'_nn : ∀ k, 0 ≤ w' k := fun k => by dsimp only [w']; split_ifs <;> linarith only [hw_nn k, ht_pos]
      have hw'_j : w' j = 0 := by dsimp only [w']; rw [ite_eq_right (Ne.symm hij), add_zero]; exact hjj
      have hV_ge : σ ^ 2 ≤ thresholdV q D w' σ := by
        have hdelj := hdel j (fun k => w' k.1) (fun k => hw'_nn k.1) σ hσ_pos.le
        have hsp := thresholdV_erase_set q D {j} w' σ (by simp [hw'_j])
        have hsq : 0 ≤ ∑ k ∈ ({j} : Finset V), (max 0 (σ - (q : ℝ) * D.outSum w' k)) ^ 2 := by simp
        have hU_eq : (univ \ ({j} : Finset V)) = univ.erase j := by ext a; simp
        rw [hU_eq] at hsp; linarith only [hdelj, hsp, hsq]
      have hub := hpert_ub w σ i t hw_nn ht_pos.le
        (fun k => by rw [hres_opt k]; by_cases h : k = j
                     · right; subst h; rw [ite_eq_left rfl, show w k = 0 from hjj]; norm_num
                     · left; simp [h, hw_nn k])
        (fun k _ => by rw [hres_opt k]; by_cases h : k = j
                       · right; subst h; rw [ite_eq_left rfl, show w k = 0 from hjj]; exact ⟨by norm_num, rfl⟩
                       · left; simp [h])
      rw [hV_eq, hlin_id i, ite_eq_right hij, add_zero] at hub
      have hneg : t * (-(2 / ((q : ℝ) - 2)) * (((q : ℝ) - 1) * (w i + (q : ℝ) * D.inSum w i - σ))) +
          C * t ^ 2 < 0 := by
        have heq1 : -(2 / ((q : ℝ) - 2)) * (((q : ℝ) - 1) * (w i + (q : ℝ) * D.inSum w i - σ)) = -α := by
          dsimp only [α]; ring
        rw [heq1]
        have hC_lt : C * t < α / 2 := by
          have : C * (α / (2 * (C + 1))) < α / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hα_pos]
          exact this
        have h1 : t * (-α) + C * t ^ 2 = t * (C * t - α) := by ring
        have h2 : C * t - α < 0 := by linarith only [hC_lt, hα_pos]
        rw [h1]; exact mul_neg_of_pos_of_neg ht_pos h2
      linarith only [hV_ge, hub, hneg]
    -- Multiply `Kᵀ w ≤ t0 • e_j` on the left by `Hᵀ ≥ 0` to prove `0 < t0`!
    set t0 : ℝ := w j + (q : ℝ) * D.inSum w j - σ
    have ht0_pos : 0 < t0 := by
      have hKt_le : ∀ i : V, (Kᵀ *ᵥ w) i ≤ if i = j then t0 else 0 := fun i => by
        have hKTw_i : (Kᵀ *ᵥ w) i = w i + (q : ℝ) * D.inSum w i - σ := by
          simp only [Matrix.mulVec, Matrix.transpose_apply, K, Matrix.of_apply, dotProduct, inSum]
          have hs1 : ∑ k : V, (if k = i then (1 : ℝ) else 0) * w k = w i := by simp [ite_mul]
          have hs2 : ∑ k : V, (if i ∈ D.out k then (1 : ℝ) else 0) * w k = ∑ k ∈ D.inn i, w k := by
            calc ∑ k : V, (if i ∈ D.out k then (1 : ℝ) else 0) * w k
                = ∑ k : V, if i ∈ D.out k then w k else 0 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
              _ = ∑ k ∈ D.inn i, w k := by rw [← Finset.sum_filter]; rfl
          calc ∑ k : V, ((if k = i then (1 : ℝ) else 0) + (q : ℝ) * (if i ∈ D.out k then 1 else 0) - 1) * w k
              = (∑ k : V, (if k = i then (1 : ℝ) else 0) * w k) +
                (q : ℝ) * (∑ k : V, (if i ∈ D.out k then (1 : ℝ) else 0) * w k) - ∑ k : V, w k := by
                  rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun _ _ => by ring
            _ = w i + (q : ℝ) * ∑ k ∈ D.inn i, w k - σ := by rw [hs1, hs2]
        rw [hKTw_i]
        by_cases h : i = j
        · subst h; simp [t0]
        · simp only [h, ite_false]; exact hKTw_le i h
      have hsum_pos : ∃ i0 : V, 0 < w i0 := by
        by_contra hall; push Not at hall
        have h0 : σ = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw_nn i)
        linarith only [hσ_pos, h0]
      obtain ⟨i0, hi0_pos⟩ := hsum_pos
      have hw_le : w i0 ≤ H j i0 * t0 := by
        have hid : w i0 = (Hᵀ *ᵥ (Kᵀ *ᵥ w)) i0 := by
          rw [Matrix.mulVec_mulVec, hHTKT, Matrix.one_mulVec]
        rw [hid]; simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
        calc ∑ k : V, H k i0 * (Kᵀ *ᵥ w) k
            ≤ ∑ k : V, H k i0 * (if k = j then t0 else 0) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hKt_le k) (hH_nn k i0)
          _ = H j i0 * t0 := by simp
      have hHji0_nn : 0 ≤ H j i0 := hH_nn j i0
      nlinarith only [hi0_pos, hw_le, hHji0_nn]
    -- Step 2b: In the FULL graph, perturbing `w ↦ w + t • e_j` gives STRICT decrease, so `∀ i ≠ j, 0 < w i`!
    have hw_pos : ∀ i : V, i ≠ j → 0 < w i := by
      intro i0 hi0
      by_contra hle; push Not at hle
      have hwi0 : w i0 = 0 := le_antisymm hle (hw_nn i0)
      set α : ℝ := (2 / ((q : ℝ) - 2)) * (((q : ℝ) - 1) * t0 + 1)
      have hα_pos : 0 < α := mul_pos (div_pos (by norm_num) hh_pos) (by nlinarith only [hq3, ht0_pos])
      set C : ℝ := (q : ℝ) ^ 2 * ((D.inn j).card : ℝ)
      set t : ℝ := α / (2 * (C + 1))
      have ht_pos : 0 < t := div_pos hα_pos (by positivity)
      let w' (k : V) : ℝ := w k + if k = j then t else 0
      have hw'_nn : ∀ k, 0 ≤ w' k := fun k => by
        dsimp only [w']; split_ifs
        · linarith only [hw_nn k, ht_pos]
        · linarith only [hw_nn k]
      have hw'_i0 : w' i0 = 0 := by simp [w', hi0, hwi0]
      have hV_ge : σ ^ 2 ≤ thresholdV q D w' σ := by
        have hdeli := hdel i0 (fun k => w' k.1) (fun k => hw'_nn k.1) σ hσ_pos.le
        have hsp := thresholdV_erase_set q D {i0} w' σ (by simp [hw'_i0])
        have hsq : 0 ≤ ∑ k ∈ ({i0} : Finset V), (max 0 (σ - (q : ℝ) * D.outSum w' k)) ^ 2 := by simp
        have hU_eq : (univ \ ({i0} : Finset V)) = univ.erase i0 := by ext a; simp
        rw [hU_eq] at hsp; linarith only [hdeli, hsp, hsq]
      have hub := hpert_ub w σ j t hw_nn ht_pos.le
        (fun k => by rw [hres_opt k]; by_cases h : k = j
                     · right; subst h; rw [ite_eq_left rfl, show w k = 0 from hjj]; norm_num
                     · left; simp [h, hw_nn k])
        (fun k hkj => Or.inl (by rw [hres_opt k]; simp [hkj]))
      rw [hV_eq, hlin_id j, ite_eq_left rfl] at hub
      have hneg : t * (-(2 / ((q : ℝ) - 2)) * (((q : ℝ) - 1) * t0 + 1)) + C * t ^ 2 < 0 := by
        have hC_lt : C * t < α / 2 := by
          have : C * (α / (2 * (C + 1))) < α / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hα_pos]
          exact this
        have heq1 : -(2 / ((q : ℝ) - 2)) * (((q : ℝ) - 1) * t0 + 1) = -α := by
          dsimp only [α]; ring
        rw [heq1]
        have h1 : t * (-α) + C * t ^ 2 = t * (C * t - α) := by ring
        have h2 : C * t - α < 0 := by linarith only [hC_lt, hα_pos]
        rw [h1]; exact mul_neg_of_pos_of_neg ht_pos h2
      linarith only [hV_ge, hub, hneg]
    -- Step 2c: Exact equality `(Kᵀ w)_i = 0` for all `i ≠ j` (since `w i > 0` allows `t < 0`!).
    have hKTw_eq : ∀ i : V, i ≠ j → w i + (q : ℝ) * D.inSum w i = σ := by
      intro i hij
      have hle := hKTw_le i hij
      by_contra hne
      have hlt : w i + (q : ℝ) * D.inSum w i - σ < 0 := lt_of_le_of_ne hle (sub_ne_zero.mpr hne)
      set α : ℝ := (2 / ((q : ℝ) - 2)) * ((q : ℝ) - 1) * (-(w i + (q : ℝ) * D.inSum w i - σ))
      have hα_pos : 0 < α := mul_pos (mul_pos (div_pos (by norm_num) hh_pos) (by linarith only [hq3])) (by linarith only [hlt])
      set C : ℝ := (q : ℝ) ^ 2 * ((D.inn i).card : ℝ)
      set s : ℝ := min (min (w i) (1 / (q : ℝ))) (α / (2 * (C + 1)))
      have hs_pos : 0 < s := lt_min (lt_min (hw_pos i hij) (div_pos one_pos hq_pos)) (div_pos hα_pos (by positivity))
      let w' (k : V) : ℝ := w k - if k = i then s else 0
      have hw'_nn : ∀ k, 0 ≤ w' k := fun k => by
        dsimp only [w']; split_ifs with h
        · rw [h]
          have h1 : s ≤ min (w i) (1 / (q : ℝ)) := min_le_left _ _
          have h2 : min (w i) (1 / (q : ℝ)) ≤ w i := min_le_left _ _
          linarith only [h1, h2]
        · linarith only [hw_nn k]
      have hw'_j : w' j = 0 := by dsimp only [w']; rw [ite_eq_right (Ne.symm hij), sub_zero]; exact hjj
      have hV_ge : σ ^ 2 ≤ thresholdV q D w' σ := by
        have hdelj := hdel j (fun k => w' k.1) (fun k => hw'_nn k.1) σ hσ_pos.le
        have hsp := thresholdV_erase_set q D {j} w' σ (by simp [hw'_j])
        have hsq : 0 ≤ ∑ k ∈ ({j} : Finset V), (max 0 (σ - (q : ℝ) * D.outSum w' k)) ^ 2 := by simp
        have hU_eq : (univ \ ({j} : Finset V)) = univ.erase j := by ext a; simp
        rw [hU_eq] at hsp; linarith only [hdelj, hsp, hsq]
      -- For `t = -s < 0` with `s ≤ 1 / q`, every residual change is bounded by `2 q s w k + q² s²`!
      have hres_sum_le : ∑ k : V, (max 0 (σ - (q : ℝ) * D.outSum w' k)) ^ 2 -
          ∑ k : V, (max 0 (σ - (q : ℝ) * D.outSum w k)) ^ 2 ≤
          2 * (q : ℝ) * s * D.inSum w i + (q : ℝ) ^ 2 * s ^ 2 * ((D.inn i).card : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ k : V, ((max 0 (σ - (q : ℝ) * D.outSum w' k)) ^ 2 -
                (max 0 (σ - (q : ℝ) * D.outSum w k)) ^ 2)
            ≤ ∑ k : V, if k ∈ D.inn i then 2 * (q : ℝ) * s * w k + (q : ℝ) ^ 2 * s ^ 2 else 0 :=
              Finset.sum_le_sum fun k _ => by
                have ho' : D.outSum w' k = D.outSum w k - if i ∈ D.out k then s else 0 := by
                  unfold outSum; dsimp only [w']; rw [Finset.sum_sub_distrib]; congr 1
                  rw [Finset.sum_ite_eq']
                rw [ho']
                by_cases hki : k ∈ D.inn i
                · have hiO : i ∈ D.out k := (mem_inn D).mp hki
                  simp only [hki, hiO, ite_true]
                  by_cases hkj : k = j
                  · have hs_q : (q : ℝ) * s ≤ 1 := by
                      have h1 : s ≤ 1 / (q : ℝ) := le_trans (min_le_left _ _) (min_le_right _ _)
                      have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
                      rwa [mul_one_div_cancel hq_pos.ne'] at h2
                    have hwk0 : w k = 0 := hkj ▸ hjj
                    have hBk : w k + (q : ℝ) * D.outSum w k = σ + 1 := by simpa [hkj] using hBw k
                    rw [show σ - (q : ℝ) * (D.outSum w k - s) = -1 + (q : ℝ) * s by linarith only [hBk, hwk0],
                        show σ - (q : ℝ) * D.outSum w k = -1 by linarith only [hBk, hwk0],
                        max_eq_left (by linarith only [hs_q]), max_eq_left (by norm_num), hwk0]
                    norm_num; positivity
                  · have hw_eq : σ - (q : ℝ) * D.outSum w k = w k := by linarith only [htight k hkj]
                    rw [show σ - (q : ℝ) * (D.outSum w k - s) = w k + (q : ℝ) * s by linarith only [hw_eq],
                        hw_eq, max_eq_right (by linarith only [hw_nn k, mul_nonneg hq_pos.le hs_pos.le]),
                        max_eq_right (hw_nn k)]; nlinarith only
                · have hiO : i ∉ D.out k := fun h => hki ((mem_inn D).mpr h)
                  simp [hki, hiO]
          _ = ∑ k ∈ D.inn i, (2 * (q : ℝ) * s * w k + (q : ℝ) ^ 2 * s ^ 2) := by
              rw [← Finset.sum_filter]; congr 1; ext k; simp [mem_inn]
          _ = 2 * (q : ℝ) * s * D.inSum w i + (q : ℝ) ^ 2 * s ^ 2 * ((D.inn i).card : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              unfold inSum; ring
      have hgap_eq : D.gapQuad w' = D.gapQuad w - 2 * s * D.gapSum w i := by
        unfold gapQuad
        have hgs : ∀ k : V, D.gapSum w' k = D.gapSum w k - if i ∈ D.gapSet k then s else 0 := fun k => by
          unfold gapSum; dsimp only [w']; rw [Finset.sum_sub_distrib]; congr 1
          rw [Finset.sum_ite_eq']
        calc ∑ k : V, w' k * D.gapSum w' k
            = ∑ k : V, (w k * D.gapSum w k -
                s * (if k = i then D.gapSum w k else 0) -
                s * (w k * if i ∈ D.gapSet k then 1 else 0) +
                s ^ 2 * (if k = i ∧ i ∈ D.gapSet k then 1 else 0)) :=
              Finset.sum_congr rfl fun k _ => by
                dsimp only [w']; rw [hgs k]; by_cases h1 : k = i <;> by_cases h2 : i ∈ D.gapSet k <;> simp [h1, h2] <;> ring
          _ = D.gapQuad w - s * D.gapSum w i - s * D.gapSum w i + 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
              congr 1; congr 1; congr 1
              · rw [Finset.sum_ite_eq']; simp
              · congr 1; unfold gapSum
                calc ∑ k : V, w k * (if i ∈ D.gapSet k then (1 : ℝ) else 0)
                    = ∑ k : V, if k ∈ D.gapSet i then w k else 0 :=
                      Finset.sum_congr rfl fun k _ => by
                        by_cases hk : i ∈ D.gapSet k
                        · have hk' : k ∈ D.gapSet i := (D.gapSet_symm).mp hk
                          simp [hk, hk']
                        · have hk' : k ∉ D.gapSet i := fun h => hk ((D.gapSet_symm).mpr h)
                          simp [hk, hk']
                  _ = ∑ k ∈ D.gapSet i, w k := by rw [← Finset.sum_filter]; congr 1; ext k; simp
              · simp
          _ = D.gapQuad w - 2 * s * D.gapSum w i := by ring
      have hdiff : thresholdV q D w' σ - thresholdV q D w σ ≤
          -s * ((2 / ((q : ℝ) - 2)) * ((q : ℝ) * D.gapSum w i) - 2 * (q : ℝ) * D.inSum w i) +
          C * s ^ 2 := by
        unfold thresholdV; rw [hgap_eq]
        have hg_t : ((q : ℝ) / ((q : ℝ) - 2)) * (-2 * s * D.gapSum w i) =
            -s * ((2 / ((q : ℝ) - 2)) * ((q : ℝ) * D.gapSum w i)) := by ring
        dsimp only [C]; linarith only [hres_sum_le, hg_t]
      rw [hV_eq, hlin_id i, ite_eq_right hij, add_zero] at hdiff
      have hneg : -s * (-(2 / ((q : ℝ) - 2)) * (((q : ℝ) - 1) * (w i + (q : ℝ) * D.inSum w i - σ))) +
          C * s ^ 2 < 0 := by
        have h1 : -s * (-(2 / ((q : ℝ) - 2)) * (((q : ℝ) - 1) * (w i + (q : ℝ) * D.inSum w i - σ))) =
            -s * α := by dsimp only [α]; ring
        rw [h1]
        have hs_le : s ≤ α / (2 * (C + 1)) := min_le_right _ _
        have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        have hC_lt : C * s < α / 2 := by
          have hstep : C * (α / (2 * (C + 1))) < α / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by linarith only [hC_nn]) (by norm_num)]
            nlinarith only [hα_pos]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs_le hC_nn) hstep
        have h2 : -s * α + C * s ^ 2 = s * (C * s - α) := by ring
        have h3 : C * s - α < 0 := by linarith only [hC_lt, hα_pos]
        rw [h2]; exact mul_neg_of_pos_of_neg hs_pos h3
      linarith only [hV_ge, hdiff, hneg]
    exact ⟨hσ_pos, hw_pos, htight, hKTw_eq⟩
  refine ⟨fun i j hij => ?_, hzero_col⟩
  by_cases hjj : H j j = 0
  · exact (hzero_col j hjj).2.1 i hij
  · by_contra hle; push Not at hle
    exact hjj (hcol_ineq j ⟨i, le_antisymm hle (hH_nn i j)⟩)

/-! ### 6. Additional Turn 24 Theorems & Corollaries (§§1, 2, 4) -/

namespace OrientedDigraph

/-- Iterative expansion `Y_t(e)` starting from `Y_0(e) = {e.2} ∪ U_e` (`h` steps). -/
def expandY {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (e : V × V) : ℕ → Finset V
  | 0 => insert e.2 (D.commonOut e)
  | t + 1 => D.expandY e t ∪ (D.expandY e t).biUnion D.out

lemma expandY_subset_succ {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (e : V × V) (t : ℕ) :
    D.expandY e t ⊆ D.expandY e (t + 1) :=
  Finset.subset_union_left

lemma expandY_mono {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (e : V × V) {t1 t2 : ℕ} (h : t1 ≤ t2) :
    D.expandY e t1 ⊆ D.expandY e t2 := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (D.expandY_subset_succ e _)

lemma mem_expandY_walk {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (e : V × V) (t : ℕ) (w : V) :
    w ∈ D.expandY e t → ∃ s ≤ t, ∃ u ∈ D.expandY e 0, D.DirWalk s u w := by
  induction t generalizing w with
  | zero => intro hw; exact ⟨0, le_rfl, w, hw, DirWalk.nil w⟩
  | succ t ih =>
    intro hw
    simp only [expandY, mem_union, mem_biUnion] at hw
    rcases hw with hw | ⟨v, hv, hvw⟩
    · obtain ⟨s, hs, u, hu, wk⟩ := ih w hw
      exact ⟨s, by omega, u, hu, wk⟩
    · obtain ⟨s, hs, u, hu, wk⟩ := ih v hv
      exact ⟨s + 1, by omega, u, hu, DirWalk.trans wk (DirWalk.cons hvw (DirWalk.nil w))⟩

lemma mem_reachIn_walk {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (k : ℕ) (i w : V) :
    w ∈ D.reachIn k i ↔ ∃ s, 1 ≤ s ∧ s ≤ k ∧ D.DirWalk s i w := by
  induction k generalizing w with
  | zero => simp [reachIn]
  | succ k ih =>
    simp only [reachIn, mem_union, mem_biUnion, ih]
    constructor
    · rintro (h | ⟨v, ⟨s, hs1, hsk, wk⟩, hvw⟩)
      · exact ⟨1, le_rfl, by omega, DirWalk.cons h (DirWalk.nil w)⟩
      · exact ⟨s + 1, by omega, by omega, DirWalk.trans wk (DirWalk.cons hvw (DirWalk.nil w))⟩
    · rintro ⟨s, hs1, hsk, wk⟩
      cases wk with
      | nil _ => omega
      | @cons s' _ w1 _ h1 rest =>
        by_cases hs : s' = 0
        · subst hs; cases rest with
          | nil _ => exact Or.inl h1
        · have hlast : ∀ (m : ℕ) (a b : V), D.DirWalk (m + 1) a b →
              ∃ v, D.DirWalk m a v ∧ b ∈ D.out v := by
            intro m; induction m with
            | zero =>
              intro a b w0; cases w0 with
              | cons h r => cases r with | nil _ => exact ⟨a, DirWalk.nil a, h⟩
            | succ m ihm =>
              intro a b w0; cases w0 with
              | cons h r =>
                obtain ⟨v, wk', hv⟩ := ihm _ _ r
                exact ⟨v, DirWalk.cons h wk', hv⟩
          obtain ⟨v, wk', hv⟩ := hlast s' _ _ (DirWalk.cons h1 rest)
          exact Or.inr ⟨v, ⟨s', by omega, by omega, wk'⟩, hv⟩

lemma reachIn_mono {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (i : V) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    D.reachIn k1 i ⊆ D.reachIn k2 i := fun w hw => by
  obtain ⟨s, hs1, hs2, wk⟩ := (D.mem_reachIn_walk k1 i w).mp hw
  exact (D.mem_reachIn_walk k2 i w).mpr ⟨s, hs1, le_trans hs2 h, wk⟩

lemma expandY_eq_reachIn {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (e : V × V) (h : ℕ) (hh : 1 ≤ h) :
    D.expandY e h = insert e.2 (D.reachIn h e.2 ∪ (D.commonOut e).biUnion (D.reachIn h)) := by
  ext w; constructor
  · intro hw
    obtain ⟨s, hs, u, hu, wk⟩ := D.mem_expandY_walk e h w hw
    simp only [mem_insert, mem_union, mem_biUnion]
    by_cases hs0 : s = 0
    · subst hs0; cases wk with
      | nil _ =>
        simp only [expandY, mem_insert] at hu
        rcases hu with rfl | huU
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ((D.mem_reachIn_walk h e.2 w).mpr
            ⟨1, le_rfl, hh, DirWalk.cons (Finset.mem_inter.mp huU).2 (DirWalk.nil w)⟩))
    · simp only [expandY, mem_insert] at hu
      rcases hu with rfl | huU
      · exact Or.inr (Or.inl ((D.mem_reachIn_walk h e.2 w).mpr ⟨s, by omega, hs, wk⟩))
      · exact Or.inr (Or.inr ⟨u, huU, (D.mem_reachIn_walk h u w).mpr ⟨s, by omega, hs, wk⟩⟩)
  · intro hw
    have hwalk_in : ∀ s ≤ h, ∀ u ∈ D.expandY e 0, D.DirWalk s u w → w ∈ D.expandY e h := by
      intro s hs u hu wk
      have hgen : ∀ (m : ℕ) (a b : V), D.DirWalk m a b → ∀ t : ℕ,
          a ∈ D.expandY e t → b ∈ D.expandY e (t + m) := by
        intro m a b w0; induction w0 with
        | nil _ => intro t ha; simpa using ha
        | cons h1 _ ih =>
          intro t ha
          have ha' : _ ∈ D.expandY e (t + 1) :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, ha, h1⟩)
          have := ih (t + 1) ha'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have := hgen s u w wk 0 hu
      rw [zero_add] at this
      exact D.expandY_mono e hs this
    simp only [mem_insert, mem_union, mem_biUnion] at hw
    rcases hw with rfl | hj | ⟨u, huU, huw⟩
    · exact D.expandY_mono e (Nat.zero_le h) (Finset.mem_insert_self _ _)
    · obtain ⟨s, _, hs2, wk⟩ := (D.mem_reachIn_walk h e.2 w).mp hj
      exact hwalk_in s hs2 e.2 (Finset.mem_insert_self _ _) wk
    · obtain ⟨s, _, hs2, wk⟩ := (D.mem_reachIn_walk h u w).mp huw
      exact hwalk_in s hs2 u (Finset.mem_insert_of_mem huU) wk

/-- Return exclusion for `Z_e = Y_h(e) \ Y_0(e)`: `Z_e ⊆ (O_j \ U_e) ∪ E^-_e`! -/
lemma expandY_sdiff_subset {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (hQF : D.QFree q)
    {e : V × V} (he : e ∈ D.arcs) :
    D.expandY e (q - 2) \ D.expandY e 0 ⊆ (D.out e.2 \ D.commonOut e) ∪ D.Eminus e := by
  intro w hw
  have hij : e.2 ∈ D.out e.1 := (mem_arcs D).mp he
  have hw_h : w ∈ D.expandY e (q - 2) := (Finset.mem_sdiff.mp hw).1
  have hw_n0 : w ∉ D.expandY e 0 := (Finset.mem_sdiff.mp hw).2
  have hwnj : w ≠ e.2 := fun h => hw_n0 (by rw [h]; exact Finset.mem_insert_self _ _)
  have hwnU : w ∉ D.commonOut e := fun h => hw_n0 (Finset.mem_insert_of_mem h)
  by_cases hwj : w ∈ D.out e.2
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwj, hwnU⟩)
  · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(mem_gapSet D).mpr ⟨hwnj, hwj, ?_⟩, ?_⟩)
    · -- `e.2 ∉ D.out w` (forbid return of length `≤ q`)
      intro hew
      obtain ⟨s, hs, u, hu, wk⟩ := D.mem_expandY_walk e (q - 2) w hw_h
      have hju : D.DirWalk 1 e.2 u ∨ u = e.2 := by
        simp only [expandY, mem_insert] at hu
        rcases hu with rfl | huU
        · exact Or.inr rfl
        · exact Or.inl (DirWalk.cons (Finset.mem_inter.mp huU).2 (DirWalk.nil u))
      rcases hju with w1 | rfl
      · exact hQF (1 + s + 1) (by omega) (by omega) e.2
          (DirWalk.trans (DirWalk.trans w1 wk) (DirWalk.cons hew (DirWalk.nil e.2)))
      · have hs1 : 1 ≤ s := by
          by_contra h0; push Not at h0
          have : s = 0 := by omega
          subst this; cases wk; exact hwnj rfl
        exact hQF (s + 1) (by omega) (by omega) e.2
          (DirWalk.trans wk (DirWalk.cons hew (DirWalk.nil e.2)))
    · -- `w ∉ D.inn e.1` (forbid return of length `≤ q`)
      intro hwi
      have hwe1 : e.1 ∈ D.out w := (mem_inn D).mp hwi
      obtain ⟨s, hs, u, hu, wk⟩ := D.mem_expandY_walk e (q - 2) w hw_h
      have hiu : D.DirWalk 1 e.1 u := by
        simp only [expandY, mem_insert] at hu
        rcases hu with rfl | huU
        · exact DirWalk.cons hij (DirWalk.nil e.2)
        · exact DirWalk.cons (Finset.mem_inter.mp huU).1 (DirWalk.nil u)
      exact hQF (1 + s + 1) (by omega) (by omega) e.1
        (DirWalk.trans (DirWalk.trans hiu wk) (DirWalk.cons hwe1 (DirWalk.nil e.1)))

end OrientedDigraph

/-- **Turn 24 Theorem 1 (all-`q`, eq. `(4)`):**
For any `q ≥ 3`, if every nonempty `U_e` has `k ∈ U_e` with `d^+_{U_e}(k) ≤ 1 + (d_k^+ - r)`
AND `∑_e ℓ_e ≤ ∑_e γ_e`, then `q * r + 1 ≤ |V|`! -/
theorem CH_all_q_nonregular_of_later_loss_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q r : ℕ} (hq : 3 ≤ q) (hr : 0 < r) (D : OrientedDigraph V) (hQF : D.QFree q)
    (hmin : ∀ i : V, r ≤ (D.out i).card)
    (hcn : ∀ e ∈ D.arcs, (D.commonOut e).Nonempty →
      ∃ k ∈ D.commonOut e, (D.out k ∩ D.commonOut e).card ≤ 1 + ((D.out k).card - r))
    (hlater :
      let h := q - 2
      let ell (e : V × V) : ℤ := ∑ t ∈ Finset.Ico 1 h,
        ((r : ℤ) - ((D.expandY e (t + 1) \ D.expandY e t).card : ℤ))
      let gam (e : V × V) : ℤ :=
        ((D.out e.2).card : ℤ) - ((D.commonOut e).card : ℤ) + ((D.Eminus e).card : ℤ) -
          ((D.expandY e h \ D.expandY e 0).card : ℤ)
      ∑ e ∈ D.arcs, ell e ≤ ∑ e ∈ D.arcs, gam e) :
    q * r + 1 ≤ Fintype.card V := by
  by_contra hlt; push Not at hlt
  set h := q - 2
  have hh_pos : 1 ≤ h := by omega
  let b (e : V × V) (t : ℕ) : ℤ := (r : ℤ) - ((D.expandY e (t + 1) \ D.expandY e t).card : ℤ)
  let ell (e : V × V) : ℤ := ∑ t ∈ Finset.Ico 1 h, b e t
  let gam (e : V × V) : ℤ :=
    ((D.out e.2).card : ℤ) - ((D.commonOut e).card : ℤ) + ((D.Eminus e).card : ℤ) -
      ((D.expandY e h \ D.expandY e 0).card : ℤ)
  -- Telescoping: `∑_{t=0}^{h-1} |Y_{t+1} \ Y_t| = |Y_h \ Y_0|`.
  have htel : ∀ e : V × V, ∀ m : ℕ,
      ∑ t ∈ Finset.range m, ((D.expandY e (t + 1) \ D.expandY e t).card : ℤ) =
        ((D.expandY e m \ D.expandY e 0).card : ℤ) := by
    intro e m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hsp : D.expandY e (m + 1) \ D.expandY e 0 =
          (D.expandY e m \ D.expandY e 0) ∪ (D.expandY e (m + 1) \ D.expandY e m) := by
        ext w; simp only [mem_union, mem_sdiff]; constructor
        · rintro ⟨h1, h2⟩; by_cases hm : w ∈ D.expandY e m
          · exact Or.inl ⟨hm, h2⟩
          · exact Or.inr ⟨h1, hm⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨D.expandY_subset_succ e m h1, h2⟩
          · exact ⟨h1, fun h0 => h2 (D.expandY_mono e (Nat.zero_le m) h0)⟩
      have hd : Disjoint (D.expandY e m \ D.expandY e 0) (D.expandY e (m + 1) \ D.expandY e m) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hc := congrArg Finset.card hsp
      rw [Finset.card_union_of_disjoint hd] at hc; exact_mod_cast hc.symm
  -- Exact identity `(2)`: `s_e = b e 0 + ell e - gam e`.
  have hs_id : ∀ e : V × V, D.arcS q r e = b e 0 + ell e - gam e := fun e => by
    have hsplit : ∑ t ∈ Finset.range h, b e t = b e 0 + ell e := by
      have hsp : Finset.range h = insert 0 (Finset.Ico 1 h) := by
        ext t; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsp, Finset.sum_insert (by simp)]
    have hsum_b : ∑ t ∈ Finset.range h, b e t =
        (h : ℤ) * (r : ℤ) - ((D.expandY e h \ D.expandY e 0).card : ℤ) := by
      dsimp only [b]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, htel e h]
    have hhq : (h : ℤ) = (q : ℤ) - 2 := by omega
    unfold arcS; dsimp only [gam]
    rw [← hsplit, hsum_b, hhq]; ring
  -- Pointwise bound `b e 0 ≤ 1` for every arc `e ∈ D.arcs`.
  have hb0_le1 : ∀ e ∈ D.arcs, b e 0 ≤ 1 := by
    intro e he
    have hij : e.2 ∈ D.out e.1 := (mem_arcs D).mp he
    dsimp only [b]
    by_cases hU : (D.commonOut e).Nonempty
    · obtain ⟨k, hkU, hdk⟩ := hcn e he hU
      have hk2 : k ∈ D.out e.2 := (Finset.mem_inter.mp hkU).2
      have hsub : D.out k \ D.commonOut e ⊆ D.expandY e 1 \ D.expandY e 0 := fun w hw => by
        have hwk : w ∈ D.out k := (Finset.mem_sdiff.mp hw).1
        have hwnU : w ∉ D.commonOut e := (Finset.mem_sdiff.mp hw).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_insert_of_mem hkU, hwk⟩), ?_⟩
        intro hw0; simp only [expandY, mem_insert] at hw0
        rcases hw0 with rfl | h'
        · exact D.oriented e.2 k hk2 hwk
        · exact hwnU h'
      have hc := Finset.card_le_card hsub
      have hsplit_k : (D.out k \ D.commonOut e).card + (D.out k ∩ D.commonOut e).card = (D.out k).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
        congr 1; ext w; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      have hdk_r := hmin k
      change (r : ℤ) - ((D.expandY e 1 \ D.expandY e 0).card : ℤ) ≤ 1
      omega
    · have hU0 : D.commonOut e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      have hsub : D.out e.2 ⊆ D.expandY e 1 \ D.expandY e 0 := fun w hw =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨e.2, Finset.mem_insert_self _ _, hw⟩), by
            simp [expandY, hU0]; exact fun heq => D.loopless e.2 (heq ▸ hw)⟩
      have := Finset.card_le_card hsub; have := hmin e.2
      change (r : ℤ) - ((D.expandY e 1 \ D.expandY e 0).card : ℤ) ≤ 1
      omega
  have hvar := nonregular_arc_variance_identity hq D hQF hmin
  rcases hvar with ⟨hsum_eq, _, hD_ge⟩
  have hsum_b0_le : ∑ e ∈ D.arcs, b e 0 ≤ (D.arcs.card : ℤ) := by
    calc ∑ e ∈ D.arcs, b e 0 ≤ ∑ _e ∈ D.arcs, (1 : ℤ) := Finset.sum_le_sum hb0_le1
      _ = (D.arcs.card : ℤ) := by simp
  have hsum_s_le : ∑ e ∈ D.arcs, D.arcS q r e ≤ (D.arcs.card : ℤ) := by
    rw [Finset.sum_congr rfl fun e _ => hs_id e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith only [hsum_b0_le, hlater]
  have hN_pos : 0 < D.arcs.card := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (lt_of_lt_of_le hr (hmin v0))
    exact Finset.card_pos.mpr ⟨(v0, w0), (mem_arcs D).mpr hw0⟩
  have hL_nn : 0 ≤ ∑ i : V, (((D.out i).card : ℤ) - (r : ℤ)) :=
    Finset.sum_nonneg fun i _ => by have := hmin i; omega
  have hc2_nn : 0 ≤ ∑ i : V, (((D.inn i).card : ℤ) - (r : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcard_eq : Fintype.card V = q * r := by
    have : (q : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ) ≤ 1 := by
      nlinarith only [hsum_eq, hsum_s_le, hD_ge, hL_nn, hc2_nn, hN_pos]
    omega
  have hL0 : ∑ i : V, (((D.out i).card : ℤ) - (r : ℤ)) = 0 := by
    have hcz : (q : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ) = 1 := by omega
    rw [hcz, mul_one] at hsum_eq
    have : (r : ℤ) * ∑ i : V, (((D.out i).card : ℤ) - (r : ℤ)) = 0 := by
      nlinarith only [hsum_eq, hsum_s_le, hD_ge, hL_nn, hc2_nn]
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  have hreg : ∀ i : V, (D.out i).card = r := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by have := hmin j; omega).mp hL0 i (mem_univ i)
    omega
  have hb0_eq1 : ∀ e ∈ D.arcs, b e 0 = 1 := fun e he => by
    have hcz : (q : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ) = 1 := by omega
    rw [hcz, mul_one] at hsum_eq
    have hs_eq_N : ∑ e ∈ D.arcs, D.arcS q r e = (D.arcs.card : ℤ) := by
      nlinarith only [hsum_eq, hsum_s_le, hD_ge, hL_nn, hc2_nn]
    rw [Finset.sum_congr rfl fun e' _ => hs_id e', Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs_eq_N
    have hb0_sum : ∑ e' ∈ D.arcs, b e' 0 = (D.arcs.card : ℤ) := by linarith only [hs_eq_N, hlater, hsum_b0_le]
    have h0 : ∑ e' ∈ D.arcs, (1 - b e' 0) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hb0_sum, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' => by linarith only [hb0_le1 e' he']).mp h0 e he
    omega
  have hU_ne : ∀ e ∈ D.arcs, (D.commonOut e).Nonempty := fun e he => by
    by_contra hemp
    have hU0 : D.commonOut e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hsub : D.out e.2 ⊆ D.expandY e 1 \ D.expandY e 0 := fun w hw =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e.2, Finset.mem_insert_self _ _, hw⟩), by
          simp [expandY, hU0]; exact fun heq => D.loopless e.2 (heq ▸ hw)⟩
    have := Finset.card_le_card hsub; rw [hreg e.2] at this
    have hb1 := hb0_eq1 e he
    change (r : ℤ) - ((D.expandY e 1 \ D.expandY e 0).card : ℤ) = 1 at hb1
    omega
  have hA_ne : D.arcs.Nonempty := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hreg v0]; exact hr : 0 < (D.out v0).card)
    exact ⟨(v0, w0), (mem_arcs D).mpr hw0⟩
  obtain ⟨e0, he0, he0_min⟩ := Finset.exists_min_image D.arcs (fun e => (D.commonOut e).card) hA_ne
  set m0 : ℕ := (D.commonOut e0).card
  obtain ⟨k, hkU, hdk⟩ := hcn e0 he0 (hU_ne e0 he0)
  rw [hreg k, Nat.sub_self, add_zero] at hdk
  have hk2 : k ∈ D.out e0.2 := (Finset.mem_inter.mp hkU).2
  have hsub_k : D.out k \ D.commonOut e0 ⊆ D.expandY e0 1 \ D.expandY e0 0 := fun w hw => by
    have hwk : w ∈ D.out k := (Finset.mem_sdiff.mp hw).1
    have hwnU : w ∉ D.commonOut e0 := (Finset.mem_sdiff.mp hw).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_insert_of_mem hkU, hwk⟩), ?_⟩
    intro hw0; simp only [expandY, mem_insert] at hw0
    rcases hw0 with rfl | h'
    · exact D.oriented e0.2 k hk2 hwk
    · exact hwnU h'
  have hc_k : (D.out k \ D.commonOut e0).card + (D.out k ∩ D.commonOut e0).card = r := by
    rw [← hreg k, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
    congr 1; ext w; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  have hb1 := hb0_eq1 e0 he0
  change (r : ℤ) - ((D.expandY e0 1 \ D.expandY e0 0).card : ℤ) = 1 at hb1
  have hcard_Y1 : (D.expandY e0 1 \ D.expandY e0 0).card = r - 1 := by omega
  have hdk1 : (D.out k ∩ D.commonOut e0).card = 1 := by
    have := Finset.card_le_card hsub_k; omega
  have heq_Y1 : D.out k \ D.commonOut e0 = D.expandY e0 1 \ D.expandY e0 0 :=
    Finset.eq_of_subset_of_card_le hsub_k (by omega)
  have hOj_sub : D.out e0.2 \ D.commonOut e0 ⊆ D.out k := fun w hw => by
    have hmem : w ∈ D.expandY e0 1 \ D.expandY e0 0 :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e0.2, Finset.mem_insert_self _ _, (Finset.mem_sdiff.mp hw).1⟩), by
          simp only [expandY, mem_insert, not_or]
          exact ⟨fun heq => D.loopless e0.2 (heq ▸ (Finset.mem_sdiff.mp hw).1), (Finset.mem_sdiff.mp hw).2⟩⟩
    exact (Finset.mem_sdiff.mp (heq_Y1 ▸ hmem)).1
  have hUjk_card : (D.commonOut (e0.2, k)).card = r - m0 + 1 := by
    have hsp : D.commonOut (e0.2, k) = (D.out e0.2 \ D.commonOut e0) ∪ (D.out k ∩ D.commonOut e0) := by
      ext w; simp only [mem_union, mem_sdiff]
      constructor
      · intro hw
        have ⟨h1, h2⟩ := Finset.mem_inter.mp hw
        by_cases hwe : w ∈ D.commonOut e0
        · exact Or.inr (Finset.mem_inter.mpr ⟨h2, hwe⟩)
        · exact Or.inl ⟨h1, hwe⟩
      · rintro (⟨h1, h2⟩ | hw)
        · exact Finset.mem_inter.mpr ⟨h1, hOj_sub (Finset.mem_sdiff.mpr ⟨h1, h2⟩)⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2, (Finset.mem_inter.mp hw).1⟩
    have hd : Disjoint (D.out e0.2 \ D.commonOut e0) (D.out k ∩ D.commonOut e0) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hc2 : (D.out e0.2 \ D.commonOut e0).card + m0 = r := by
      rw [← hreg e0.2, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 h2)]
      congr 1; ext w; simp only [mem_union, mem_sdiff]; constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact (Finset.mem_inter.mp h).2
      · intro h; by_cases h' : w ∈ D.commonOut e0
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    rw [hsp, Finset.card_union_of_disjoint hd, hdk1]; omega
  have hjk_arc : (e0.2, k) ∈ D.arcs := (mem_arcs D).mpr hk2
  obtain ⟨z, hzU, hdz⟩ := hcn (e0.2, k) hjk_arc (hU_ne (e0.2, k) hjk_arc)
  rw [hreg z, Nat.sub_self, add_zero] at hdz
  have hzj : z ∈ D.out e0.2 := (Finset.mem_inter.mp hzU).1
  have hzk : z ∈ D.out k := (Finset.mem_inter.mp hzU).2
  have hmj : m0 ≤ (D.out z ∩ D.out e0.2).card := by
    have := he0_min (e0.2, z) ((mem_arcs D).mpr hzj)
    simpa [commonOut, Finset.inter_comm] using this
  have hsub_z : D.out z ∩ D.out e0.2 ⊆ (D.out z ∩ D.commonOut (e0.2, k)) ∪
      ((D.out e0.2 \ D.commonOut (e0.2, k)).erase k) := fun w hw => by
    have hzw : w ∈ D.out z := (Finset.mem_inter.mp hw).1
    have hwj : w ∈ D.out e0.2 := (Finset.mem_inter.mp hw).2
    by_cases hwU : w ∈ D.commonOut (e0.2, k)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzw, hwU⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨fun heq => D.oriented k z hzk (heq ▸ hzw), Finset.mem_sdiff.mpr ⟨hwj, hwU⟩⟩)
  have hk_in : k ∈ D.out e0.2 \ D.commonOut (e0.2, k) :=
    Finset.mem_sdiff.mpr ⟨hk2, fun h => D.loopless k (Finset.mem_inter.mp h).2⟩
  have hc_diff : (D.out e0.2 \ D.commonOut (e0.2, k)).card + (D.commonOut (e0.2, k)).card = r := by
    rw [← hreg e0.2, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 h2)]
    congr 1; ext w; simp only [mem_union, mem_sdiff]; constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact (Finset.mem_inter.mp h).1
    · intro h; by_cases h' : w ∈ D.commonOut (e0.2, k)
      · exact Or.inr h'
      · exact Or.inl ⟨h, h'⟩
  have hle_z := Finset.card_le_card hsub_z
  have hcu_z := Finset.card_union_le (D.out z ∩ D.commonOut (e0.2, k))
    ((D.out e0.2 \ D.commonOut (e0.2, k)).erase k)
  rw [Finset.card_erase_of_mem hk_in] at hcu_z
  have hm0_pos : 1 ≤ m0 := Finset.card_pos.mpr (hU_ne e0 he0)
  have hm0_le_r : m0 ≤ r := by rw [← hreg e0.2]; exact Finset.card_le_card Finset.inter_subset_right
  have hm0_ge2 : 2 ≤ m0 := by
    by_contra hlt2; push Not at hlt2
    have hsub_er : D.out k ∩ D.commonOut e0 ⊆ (D.commonOut e0).erase k := fun w hw =>
      Finset.mem_erase.mpr ⟨fun heq => D.loopless k (heq ▸ (Finset.mem_inter.mp hw).1),
        (Finset.mem_inter.mp hw).2⟩
    have := Finset.card_le_card hsub_er; rw [Finset.card_erase_of_mem hkU] at this; omega
  omega

/-- **Turn 24 §2 (`dag_turn24_uhp_datg.md`, eq. `(5)`):**
Exact all-`q` level-set Hall deficiency identity on the transitive-triangle digraph `T(D)`! -/
theorem level_set_hall_deficiency_identity {V : Type*} [Fintype V] [DecidableEq V]
    {q r : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (hQF : D.QFree q)
    (hmin : ∀ i : V, r ≤ (D.out i).card) :
    let h := q - 2
    let w (f : V × V) : ℤ := ((D.reachIn h f.2 \ D.reachIn h f.1).card : ℤ)
    let M (e : V × V) : ℤ :=
      if hne : (D.commonOut e).Nonempty
      then ((D.commonOut e).image fun k => (D.reachIn h k \ D.reachIn h e.2).card).max'
        (hne.image _)
      else 0
    let Om (e : V × V) : ℤ :=
      (((D.commonOut e).biUnion fun k => D.reachIn h k \ D.reachIn h e.2).card : ℤ) - M e
    let gam (e : V × V) : ℤ :=
      ((D.out e.2).card : ℤ) - ((D.commonOut e).card : ℤ) + ((D.Eminus e).card : ℤ) -
        ((D.expandY e h \ D.expandY e 0).card : ℤ)
    let Hcal : ℤ := (∑ f ∈ D.arcs, w f) - ∑ e ∈ D.arcs, M e
    let Dcal : ℤ := ∑ i : V, (((D.inn i).card : ℤ) - (r : ℤ)) *
      (((D.out i).card : ℤ) + ((D.inn i).card : ℤ))
    let Dt (t : ℕ) : Finset (V × V) := D.arcs.filter fun f => t ≤ (D.reachIn h f.2 \ D.reachIn h f.1).card
    let pred (t : ℕ) : Finset (V × V) := D.arcs.filter fun e => ∃ k ∈ D.commonOut e, (e.2, k) ∈ Dt t
    (D.arcs.card : ℤ) * ((q : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ)) + Dcal =
      (∑ e ∈ D.arcs, ((h : ℤ) * (r : ℤ) + ((D.commonOut e).card : ℤ) -
        ((D.reachIn h e.2).card : ℤ) - w e)) + Hcal - ∑ e ∈ D.arcs, (Om e + gam e) ∧
    Hcal = ∑ t ∈ Finset.Icc 1 (Fintype.card V), ((Dt t).card - (pred t).card : ℤ) := by
  intro h w M Om gam Hcal Dcal Dt pred
  have hh_pos : 1 ≤ h := by omega
  have hvar := nonregular_arc_variance_identity hq D hQF hmin
  have hZ_eq : ∀ e ∈ D.arcs, ((D.expandY e h \ D.expandY e 0).card : ℤ) =
      ((D.reachIn h e.2).card : ℤ) - ((D.commonOut e).card : ℤ) + M e + Om e := by
    intro e he
    have hij : e.2 ∈ D.out e.1 := (mem_arcs D).mp he
    have hU_sub_P : D.commonOut e ⊆ D.reachIn h e.2 := fun k hk =>
      (D.mem_reachIn_walk h e.2 k).mpr ⟨1, le_rfl, hh_pos, DirWalk.cons (Finset.mem_inter.mp hk).2 (DirWalk.nil k)⟩
    have hj_not_P : e.2 ∉ D.reachIn h e.2 := fun hj => by
      obtain ⟨s, hs1, hs2, wk⟩ := (D.mem_reachIn_walk h e.2 e.2).mp hj
      exact hQF s hs1 (by omega) e.2 wk
    have hj_not_Pk : ∀ k ∈ D.commonOut e, e.2 ∉ D.reachIn h k := fun k hk hj => by
      obtain ⟨s, hs1, hs2, wk⟩ := (D.mem_reachIn_walk h k e.2).mp hj
      exact hQF (1 + s) (by omega) (by omega) e.2
        (DirWalk.trans (DirWalk.cons (Finset.mem_inter.mp hk).2 (DirWalk.nil k)) wk)
    have hsp : D.expandY e h \ D.expandY e 0 =
        (D.reachIn h e.2 \ D.commonOut e) ∪
        ((D.commonOut e).biUnion fun k => D.reachIn h k \ D.reachIn h e.2) := by
      rw [D.expandY_eq_reachIn e h hh_pos]; ext x
      simp only [expandY, mem_sdiff, mem_insert, mem_union, mem_biUnion]; constructor
      · rintro ⟨hx, hx0⟩
        push Not at hx0
        rcases hx with rfl | hxj | ⟨k, hk, hxk⟩
        · exact absurd rfl hx0.1
        · exact Or.inl ⟨hxj, hx0.2⟩
        · by_cases hxP : x ∈ D.reachIn h e.2
          · exact Or.inl ⟨hxP, hx0.2⟩
          · exact Or.inr ⟨k, hk, hxk, hxP⟩
      · rintro (⟨hxP, hxU⟩ | ⟨k, hk, hxk, hxP⟩)
        · exact ⟨Or.inr (Or.inl hxP), by
            rintro (rfl | h); exact hj_not_P hxP; exact hxU h⟩
        · exact ⟨Or.inr (Or.inr ⟨k, hk, hxk⟩), by
            rintro (rfl | h); exact hj_not_Pk k hk hxk; exact hxP (hU_sub_P h)⟩
    have hd : Disjoint (D.reachIn h e.2 \ D.commonOut e)
        ((D.commonOut e).biUnion fun k => D.reachIn h k \ D.reachIn h e.2) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨k, _, hx⟩ := Finset.mem_biUnion.mp h2
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp h1).1
    have hc := congrArg Finset.card hsp
    rw [Finset.card_union_of_disjoint hd] at hc
    have hc_P : (D.reachIn h e.2 \ D.commonOut e).card + (D.commonOut e).card = (D.reachIn h e.2).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 h2)]
      congr 1; ext x; simp only [mem_union, mem_sdiff]; constructor
      · rintro (⟨h1, _⟩ | h2); exact h1; exact hU_sub_P h2
      · intro h1; by_cases hx : x ∈ D.commonOut e
        · exact Or.inr hx
        · exact Or.inl ⟨h1, hx⟩
    dsimp only [Om]; omega
  have hpart1 : (D.arcs.card : ℤ) * ((q : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ)) + Dcal =
      (∑ e ∈ D.arcs, ((h : ℤ) * (r : ℤ) + ((D.commonOut e).card : ℤ) -
        ((D.reachIn h e.2).card : ℤ) - w e)) + Hcal - ∑ e ∈ D.arcs, (Om e + gam e) := by
    rw [← hvar.1]
    have hpt : ∀ e ∈ D.arcs, D.arcS q r e =
        ((h : ℤ) * (r : ℤ) + ((D.commonOut e).card : ℤ) - ((D.reachIn h e.2).card : ℤ) - w e) +
        (w e - M e) - (Om e + gam e) := fun e he => by
      have hz := hZ_eq e he
      have hhq : (h : ℤ) = (q : ℤ) - 2 := by omega
      unfold arcS; dsimp only [gam]
      have hqm : ((q : ℤ) - 3) * (r : ℤ) = (h : ℤ) * (r : ℤ) - (r : ℤ) := by rw [hhq]; ring
      linarith only [hz, hqm]
    rw [Finset.sum_congr rfl hpt]
    dsimp only [Hcal]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Layer counting: `∑_{t=1}^{|V|} |Dt t| = ∑_f w_f` and `∑_{t=1}^{|V|} |pred t| = ∑_e M_e`!
  have hlayer : ∀ (a : ℕ), a ≤ Fintype.card V →
      (∑ t ∈ Finset.Icc 1 (Fintype.card V), if t ≤ a then (1 : ℤ) else 0) = (a : ℤ) := fun a ha => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have heq : (Finset.Icc 1 (Fintype.card V)).filter (· ≤ a) = Finset.Icc 1 a := by
      ext t; simp only [mem_filter, mem_Icc]; omega
    rw [heq, Nat.card_Icc]; omega
  have hDt_sum : ∑ t ∈ Finset.Icc 1 (Fintype.card V), ((Dt t).card : ℤ) = ∑ f ∈ D.arcs, w f := by
    calc ∑ t ∈ Finset.Icc 1 (Fintype.card V), ((Dt t).card : ℤ)
        = ∑ t ∈ Finset.Icc 1 (Fintype.card V), ∑ f ∈ D.arcs,
            if t ≤ (D.reachIn h f.2 \ D.reachIn h f.1).card then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun t _ => by
            dsimp only [Dt]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ f ∈ D.arcs, ∑ t ∈ Finset.Icc 1 (Fintype.card V),
            if t ≤ (D.reachIn h f.2 \ D.reachIn h f.1).card then (1 : ℤ) else 0 := Finset.sum_comm
      _ = ∑ f ∈ D.arcs, w f := Finset.sum_congr rfl fun f _ =>
          hlayer _ (Finset.card_le_univ _)
  have hpred_sum : ∑ t ∈ Finset.Icc 1 (Fintype.card V), ((pred t).card : ℤ) = ∑ e ∈ D.arcs, M e := by
    have hmem_pred : ∀ e ∈ D.arcs, ∀ t : ℕ, 1 ≤ t →
        (e ∈ pred t ↔ (t : ℤ) ≤ M e) := fun e he t ht1 => by
      dsimp only [pred, Dt, M]
      simp only [mem_filter, he, true_and]
      by_cases hne : (D.commonOut e).Nonempty
      · rw [dite_eq_left hne]
        constructor
        · rintro ⟨k, hk, _, htk⟩
          have hle : (D.reachIn h k \ D.reachIn h e.2).card ≤
              ((D.commonOut e).image fun k => (D.reachIn h k \ D.reachIn h e.2).card).max' (hne.image _) :=
            Finset.le_max' ((D.commonOut e).image fun k => (D.reachIn h k \ D.reachIn h e.2).card) _
              (Finset.mem_image_of_mem (fun k => (D.reachIn h k \ D.reachIn h e.2).card) hk)
          exact_mod_cast le_trans htk hle
        · intro hle
          have hmem := Finset.max'_mem ((D.commonOut e).image fun k => (D.reachIn h k \ D.reachIn h e.2).card) (hne.image _)
          obtain ⟨k, hk, hk_eq⟩ := Finset.mem_image.mp hmem
          have htk : t ≤ (D.reachIn h k \ D.reachIn h e.2).card := by
            have : (t : ℤ) ≤ (((D.reachIn h k \ D.reachIn h e.2).card : ℕ) : ℤ) := by rwa [hk_eq]
            exact_mod_cast this
          exact ⟨k, hk, (mem_arcs D).mpr (Finset.mem_inter.mp hk).2, htk⟩
      · rw [dite_eq_right hne]
        constructor
        · rintro ⟨k, hk, _⟩; exact (hne ⟨k, hk⟩).elim
        · intro hle; omega
    have hM_nn : ∀ e : V × V, 0 ≤ M e := fun e => by
      dsimp only [M]; split_ifs <;> positivity
    have hM_le : ∀ e : V × V, M e ≤ (Fintype.card V : ℤ) := fun e => by
      dsimp only [M]; split_ifs with hne
      · have hm := Finset.max'_mem ((D.commonOut e).image fun k => (D.reachIn h k \ D.reachIn h e.2).card) (hne.image _)
        obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hm
        rw [← hk_eq]; exact_mod_cast Finset.card_le_univ (D.reachIn h k \ D.reachIn h e.2)
      · omega
    calc ∑ t ∈ Finset.Icc 1 (Fintype.card V), ((pred t).card : ℤ)
        = ∑ t ∈ Finset.Icc 1 (Fintype.card V), ∑ e ∈ D.arcs,
            if e ∈ pred t then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun t _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact congrArg (fun s : Finset (V × V) => (s.card : ℤ)) (by
              ext e; simp only [pred, mem_filter]; tauto)
      _ = ∑ e ∈ D.arcs, ∑ t ∈ Finset.Icc 1 (Fintype.card V),
            if t ≤ (M e).toNat then (1 : ℤ) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun t ht => ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hiff := hmem_pred e he t ht1
          have hnn := hM_nn e
          congr 1; apply propext; rw [hiff]; omega
      _ = ∑ e ∈ D.arcs, M e := Finset.sum_congr rfl fun e _ => by
          have hnn := hM_nn e; have hle := hM_le e
          rw [hlayer (M e).toNat (by omega)]; omega
  have hpart2 : Hcal = ∑ t ∈ Finset.Icc 1 (Fintype.card V), ((Dt t).card - (pred t).card : ℤ) := by
    rw [Finset.sum_sub_distrib, hDt_sum, hpred_sum]
  exact ⟨hpart1, hpart2⟩

/-- **Turn 24 Theorem 2 (`dag_turn24_uhp_datg.md`, eq. `(6)`):**
Matching / expansion criterion at `q = 3` (`r`-outregular, `r > 0`)!
If `H_cal < 2 N + 2 G + ∑ c_i² + ∑ (Ω_e + γ_e)`, then `3 r + 1 ≤ |V|`! -/
theorem CH3_of_hall_deficiency_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {r : ℕ} (hr : 0 < r) (D : OrientedDigraph V) (hQF : D.QFree 3)
    (hreg : ∀ i : V, (D.out i).card = r)
    (hbound :
      let M (e : V × V) : ℤ :=
        if hne : (D.commonOut e).Nonempty
        then ((D.commonOut e).image fun k => (D.reachIn 1 k \ D.reachIn 1 e.2).card).max'
          (hne.image _)
        else 0
      let Om (e : V × V) : ℤ :=
        (((D.commonOut e).biUnion fun k => D.reachIn 1 k \ D.reachIn 1 e.2).card : ℤ) - M e
      let gam (e : V × V) : ℤ :=
        ((D.out e.2).card : ℤ) - ((D.commonOut e).card : ℤ) + ((D.Eminus e).card : ℤ) -
          ((D.expandY e 1 \ D.expandY e 0).card : ℤ)
      let Hcal : ℤ := (∑ f ∈ D.arcs, ((D.reachIn 1 f.2 \ D.reachIn 1 f.1).card : ℤ)) - ∑ e ∈ D.arcs, M e
      let G2 : ℤ := ∑ i : V, ∑ j ∈ D.out i, ((D.gapSet j ∩ D.out i).card : ℤ)
      Hcal < 2 * (D.arcs.card : ℤ) + G2 +
        (∑ i : V, (((D.inn i).card : ℤ) - (r : ℤ)) ^ 2) + ∑ e ∈ D.arcs, (Om e + gam e)) :
    3 * r + 1 ≤ Fintype.card V := by
  have hmin : ∀ i : V, r ≤ (D.out i).card := fun i => (hreg i).ge
  have hid := (level_set_hall_deficiency_identity (q := 3) le_rfl D hQF hmin).1
  have hvar := nonregular_arc_variance_identity (q := 3) le_rfl D hQF hmin
  -- At `q = 3`, `h = 1` and `reachIn 1 i = D.out i`.
  have hP1 : ∀ i : V, D.reachIn 1 i = D.out i := fun i => by simp [reachIn]
  have hw_eq : ∀ e ∈ D.arcs, ((D.reachIn 1 e.2 \ D.reachIn 1 e.1).card : ℤ) =
      (r : ℤ) - ((D.commonOut e).card : ℤ) := fun e _ => by
    rw [hP1, hP1]
    have hc : (D.out e.2 \ D.out e.1).card + (D.commonOut e).card = r := by
      dsimp only [commonOut]
      rw [← hreg e.2, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1)]
      congr 1; ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    omega
  -- `2 ∑_e u_e + G2 = N * (r - 1)`!
  have hsum_u : 2 * (∑ e ∈ D.arcs, ((D.commonOut e).card : ℤ)) +
      (∑ i : V, ∑ j ∈ D.out i, ((D.gapSet j ∩ D.out i).card : ℤ)) =
      (D.arcs.card : ℤ) * ((r : ℤ) - 1) := by
    have hpt : ∀ i : V, ∀ j ∈ D.out i,
        ((D.commonOut (i, j)).card : ℤ) + ((D.inn j ∩ D.out i).card : ℤ) +
        ((D.gapSet j ∩ D.out i).card : ℤ) = (r : ℤ) - 1 := fun i j hj => by
      have hd1 : Disjoint (D.commonOut (i, j)) (D.inn j ∩ D.out i) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          D.oriented j _ (Finset.mem_inter.mp h1).2 ((mem_inn D).mp (Finset.mem_inter.mp h2).1)
      have hd2 : Disjoint (D.commonOut (i, j) ∪ (D.inn j ∩ D.out i)) (D.gapSet j ∩ D.out i) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_union.mp h1 with h1 | h1
          · exact ((mem_gapSet D).mp (Finset.mem_inter.mp h2).1).2.1 (Finset.mem_inter.mp h1).2
          · exact ((mem_gapSet D).mp (Finset.mem_inter.mp h2).1).2.2 ((mem_inn D).mp (Finset.mem_inter.mp h1).1)
      have hu : D.commonOut (i, j) ∪ (D.inn j ∩ D.out i) ∪ (D.gapSet j ∩ D.out i) = (D.out i).erase j := by
        ext k; simp only [commonOut, mem_union, mem_inter, mem_inn, mem_gapSet, mem_erase]
        constructor
        · rintro ((⟨h1, h2⟩ | ⟨h2, h1⟩) | ⟨⟨hne, _, _⟩, h1⟩)
          · exact ⟨fun h => D.loopless j (h ▸ h2), h1⟩
          · exact ⟨fun h => D.loopless j (h ▸ h2), h1⟩
          · exact ⟨hne, h1⟩
        · rintro ⟨hne, h1⟩
          by_cases h2 : k ∈ D.out j
          · exact Or.inl (Or.inl ⟨h1, h2⟩)
          · by_cases h3 : j ∈ D.out k
            · exact Or.inl (Or.inr ⟨h3, h1⟩)
            · exact Or.inr ⟨⟨hne, h2, h3⟩, h1⟩
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          Finset.card_erase_of_mem hj, hreg i] at hc
      have : 1 ≤ r := hr; omega
    have hsym : ∀ i : V, ∑ j ∈ D.out i, (D.inn j ∩ D.out i).card = ∑ j ∈ D.out i, (D.commonOut (i, j)).card := by
      intro i
      have h1 : ∀ j : V, (D.inn j ∩ D.out i).card = ∑ k ∈ D.out i, if j ∈ D.out k then 1 else 0 := fun j => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext k; simp [mem_inn, and_comm]
      have h2 : ∀ k : V, (D.commonOut (i, k)).card = ∑ j ∈ D.out i, if j ∈ D.out k then 1 else 0 := fun k => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact congrArg Finset.card (by ext j; simp [commonOut])
      simp_rw [h1, h2]; exact Finset.sum_comm
    have hsum_arcs : ∑ e ∈ D.arcs, ((D.commonOut e).card : ℤ) =
        ∑ i : V, ∑ j ∈ D.out i, ((D.commonOut (i, j)).card : ℤ) := by
      rw [show D.arcs = univ.filter (fun e : V × V => e.2 ∈ D.out e.1) from rfl,
          Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ j : V, if j ∈ D.out i then ((D.commonOut (i, j)).card : ℤ) else 0) = _
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    have hN_eq : (D.arcs.card : ℤ) = ∑ i : V, ((D.out i).card : ℤ) := by
      have : D.arcs.card = ∑ i : V, (D.out i).card := by
        rw [show D.arcs = univ.filter (fun e : V × V => e.2 ∈ D.out e.1) from rfl,
            Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext j; simp
      exact_mod_cast this
    rw [hsum_arcs]
    have hs := Finset.sum_congr rfl fun i (_ : i ∈ univ) => Finset.sum_congr rfl (hpt i)
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hsym_z : ∀ i : V, ∑ j ∈ D.out i, ((D.inn j ∩ D.out i).card : ℤ) =
        ∑ j ∈ D.out i, ((D.commonOut (i, j)).card : ℤ) := fun i => by exact_mod_cast hsym i
    simp_rw [hsym_z] at hs
    rw [← Finset.sum_mul, ← hN_eq] at hs
    linarith only [hs]
  have hfirst_sum : ∑ e ∈ D.arcs, ((1 : ℤ) * (r : ℤ) + ((D.commonOut e).card : ℤ) -
        ((D.reachIn 1 e.2).card : ℤ) - ((D.reachIn 1 e.2 \ D.reachIn 1 e.1).card : ℤ)) =
      -(D.arcs.card : ℤ) - ∑ i : V, ∑ j ∈ D.out i, ((D.gapSet j ∩ D.out i).card : ℤ) := by
    rw [Finset.sum_congr rfl fun e he => show ((1 : ℤ) * (r : ℤ) + ((D.commonOut e).card : ℤ) -
          ((D.reachIn 1 e.2).card : ℤ) - ((D.reachIn 1 e.2 \ D.reachIn 1 e.1).card : ℤ)) =
          2 * ((D.commonOut e).card : ℤ) - (r : ℤ) by rw [hw_eq e he, hP1 e.2, hreg e.2]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    linarith only [hsum_u]
  have hD_ge : ∑ i : V, (((D.inn i).card : ℤ) - (r : ℤ)) ^ 2 ≤
      ∑ i : V, (((D.inn i).card : ℤ) - (r : ℤ)) * (((D.out i).card : ℤ) + ((D.inn i).card : ℤ)) := by
    have hL0 : ∑ i : V, (((D.out i).card : ℤ) - (r : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hreg i]; ring
    have := hvar.2.2; rw [hL0, mul_zero, zero_add] at this; exact this
  have hN_pos : 0 < (D.arcs.card : ℤ) := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hreg v0]; exact hr : 0 < (D.out v0).card)
    exact_mod_cast Finset.card_pos.mpr ⟨(v0, w0), (mem_arcs D).mpr hw0⟩
  have hlt_N : (D.arcs.card : ℤ) * ((3 : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ)) < (D.arcs.card : ℤ) := by
    have h32 : (3 - 2 : ℕ) = 1 := rfl
    have h3z : ((3 : ℕ) : ℤ) = 3 := rfl
    have h1z : ((1 : ℕ) : ℤ) = 1 := rfl
    rw [h32, h3z] at hid
    dsimp only at hid hbound
    rw [h1z] at hid
    rw [hfirst_sum] at hid
    linarith only [hid, hbound, hD_ge]
  have : (3 : ℤ) * (r : ℤ) + 1 - (Fintype.card V : ℤ) < 1 := by nlinarith only [hlt_N, hN_pos]
  omega

/-- **Turn 24 Theorem 4 Corollary 1 (Universal Sink):**
At `q = 3` (`B p = 1, p > 0`), if every nonempty `T_i = O_i ∩ X` (`i ∈ X`) has a universal sink
(receiving an arc from every other member of `T_i`), then `C(X) ≥ 0`! -/
theorem single_cut_universal_sink_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hBp : ∀ i, p i + 3 * D.outSum p i = 1)
    (X : Finset V)
    (huniv : ∀ i ∈ X, (D.out i ∩ X).Nonempty →
      ∃ j ∈ D.out i ∩ X, ∀ k ∈ D.out i ∩ X, k ≠ j → j ∈ D.out k) :
    0 ≤ ∑ i ∈ X, p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) := by
  let X' : Finset V := X.filter fun i => (D.out i).Nonempty
  have hno_sink_in_O : ∀ i u : V, u ∈ D.out i → (D.out u).Nonempty := fun i u hu => by
    by_contra hs
    have hpu1 : p u = 1 := by
      have hBu := hBp u; unfold outSum at hBu
      rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hBu; simpa using hBu
    have hle_u : p u ≤ D.outSum p i := Finset.single_le_sum (f := p) (fun _ _ => (hp_pos _).le) hu
    linarith only [hBp i, hle_u, hpu1, hp_pos i]
  have hX'_ge : 0 ≤ ∑ i ∈ X', p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X', p u) := by
    refine single_cut_global_sink_q3 D hQF hp_pos hBp X' ?_
    intro i hiX' hlt
    have hiX : i ∈ X := (Finset.mem_filter.mp hiX').1
    have hOi : (D.out i).Nonempty := (Finset.mem_filter.mp hiX').2
    have hTX_eq : D.out i ∩ X' = D.out i ∩ X := by
      ext u; simp only [X', mem_inter, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hno_sink_in_O i u h1⟩⟩
    rw [hTX_eq] at hlt
    by_cases hT : (D.out i ∩ X).Nonempty
    · obtain ⟨j, hjT, hjsink⟩ := huniv i hiX hT
      have hjO : j ∈ D.out i := (Finset.mem_inter.mp hjT).1
      by_cases hZ : (D.out j ∩ D.out i).Nonempty
      · exfalso
        obtain ⟨z, hzZ⟩ := hZ
        have hzj : z ∈ D.out j := (Finset.mem_inter.mp hzZ).1
        have hzi : z ∈ D.out i := (Finset.mem_inter.mp hzZ).2
        have hz_ext : z ∉ X := fun hzX =>
          D.oriented j z hzj (hjsink z (Finset.mem_inter.mpr ⟨hzi, hzX⟩) (fun h => D.loopless j (h ▸ hzj)))
        have hsub : insert z (D.out z) ⊆ (D.out i \ X) ∪ D.gapSet i := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hzu
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzi, hz_ext⟩)
          · by_cases hui : u ∈ D.out i
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hui, fun huX => ?_⟩)
              have hne : u ≠ j := fun h => D.oriented j z hzj (h ▸ hzu)
              exact qfree_no_triangle hQF le_rfl hzj hzu (hjsink u (Finset.mem_inter.mpr ⟨hui, huX⟩) hne)
            · exact Finset.mem_union_right _ ((mem_gapSet D).mpr
                ⟨fun h => D.oriented i z hzi (h ▸ hzu), hui,
                 fun hiu => qfree_no_triangle hQF le_rfl hzi hzu hiu⟩)
        have hdisj : Disjoint (D.out i \ X) (D.gapSet i) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            ((mem_gapSet D).mp h2).2.1 (Finset.mem_sdiff.mp h1).1
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub fun _ _ _ => (hp_pos _).le
        rw [Finset.sum_insert (D.loopless z), Finset.sum_union hdisj] at hle
        have hsp : (∑ u ∈ D.out i ∩ X, p u) + (∑ u ∈ D.out i \ X, p u) = D.outSum p i := by
          unfold outSum
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
          congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        have hBi := hBp i; have hBz := hBp z
        dsimp only [outSum, gapSum] at hBi hBz hle hsp hlt
        linarith only [hle, hsp, hBi, hBz, hlt, hp_pos i, hp_pos z]
      · exact ⟨j, hjO, Finset.not_nonempty_iff_eq_empty.mp hZ⟩
    · exfalso
      have hT0 : ∑ u ∈ D.out i ∩ X, p u = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp
      obtain ⟨z, hzO⟩ := hOi
      have hsub : insert z (D.out z) ⊆ (D.out i \ X) ∪ D.gapSet i := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hzu
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzO, fun hzX =>
            hT ⟨u, Finset.mem_inter.mpr ⟨hzO, hzX⟩⟩⟩)
        · by_cases hui : u ∈ D.out i
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hui, fun huX =>
              hT ⟨u, Finset.mem_inter.mpr ⟨hui, huX⟩⟩⟩)
          · exact Finset.mem_union_right _ ((mem_gapSet D).mpr
              ⟨fun h => D.oriented i z hzO (h ▸ hzu), hui,
               fun hiu => qfree_no_triangle hQF le_rfl hzO hzu hiu⟩)
      have hdisj : Disjoint (D.out i \ X) (D.gapSet i) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          ((mem_gapSet D).mp h2).2.1 (Finset.mem_sdiff.mp h1).1
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub fun _ _ _ => (hp_pos _).le
      rw [Finset.sum_insert (D.loopless z), Finset.sum_union hdisj] at hle
      have hsp : ∑ u ∈ D.out i \ X, p u = D.outSum p i := by
        unfold outSum; congr 1; ext u; simp only [mem_sdiff]
        exact ⟨fun h => h.1, fun h => ⟨h, fun hX => hT ⟨u, Finset.mem_inter.mpr ⟨h, hX⟩⟩⟩⟩
      have hBi := hBp i; have hBz := hBp z
      dsimp only [outSum, gapSum] at hBi hBz hle hsp hlt
      linarith only [hle, hsp, hBi, hBz, hlt, hT0, hp_pos i, hp_pos z]
  have hsplit_X : ∑ i ∈ X, p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) =
      (∑ i ∈ X', p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X', p u)) +
      ∑ i ∈ X.filter (fun i => ¬ (D.out i).Nonempty), p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) := by
    have hsp := Finset.sum_filter_add_sum_filter_not X (fun i => (D.out i).Nonempty)
      (fun i => p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u))
    rw [← hsp]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTX : D.out i ∩ X' = D.out i ∩ X := by
      ext u; simp only [X', mem_inter, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hno_sink_in_O i u h1⟩⟩
    rw [hTX]
  have hrem_nn : 0 ≤ ∑ i ∈ X.filter (fun i => ¬ (D.out i).Nonempty),
      p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) :=
    Finset.sum_nonneg fun i hi => by
      have h0 : D.out i = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hi).2
      rw [h0]; simp only [Finset.empty_inter, Finset.sum_empty, sub_zero]
      exact mul_nonneg (hp_pos i).le (Finset.sum_nonneg fun _ _ => (hp_pos _).le)
  linarith only [hsplit_X, hX'_ge, hrem_nn]

/-- **Turn 24 Theorem 4 Corollary 2 (Host Local Sinks):**
If every nonempty out-neighborhood `O_i` in the host `D` has a sink, then `C(X) ≥ 0`
for **EVERY** subset `X ⊆ V` (even cuts whose internal out-neighborhoods are sinkless)! -/
theorem single_cut_host_local_sinks_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hBp : ∀ i, p i + 3 * D.outSum p i = 1)
    (hhost : ∀ i : V, (D.out i).Nonempty → ∃ j ∈ D.out i, D.out j ∩ D.out i = ∅)
    (X : Finset V) :
    0 ≤ ∑ i ∈ X, p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) := by
  let X' : Finset V := X.filter fun i => (D.out i).Nonempty
  have hno_sink_in_O : ∀ i u : V, u ∈ D.out i → (D.out u).Nonempty := fun i u hu => by
    by_contra hs
    have hpu1 : p u = 1 := by
      have hBu := hBp u; unfold outSum at hBu
      rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hBu; simpa using hBu
    have hle_u : p u ≤ D.outSum p i := Finset.single_le_sum (f := p) (fun _ _ => (hp_pos _).le) hu
    linarith only [hBp i, hle_u, hpu1, hp_pos i]
  have hX'_ge : 0 ≤ ∑ i ∈ X', p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X', p u) :=
    single_cut_global_sink_q3 D hQF hp_pos hBp X' fun i hi _ => hhost i (Finset.mem_filter.mp hi).2
  have hsplit_X : ∑ i ∈ X, p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) =
      (∑ i ∈ X', p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X', p u)) +
      ∑ i ∈ X.filter (fun i => ¬ (D.out i).Nonempty), p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) := by
    have hsp := Finset.sum_filter_add_sum_filter_not X (fun i => (D.out i).Nonempty)
      (fun i => p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u))
    rw [← hsp]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTX : D.out i ∩ X' = D.out i ∩ X := by
      ext u; simp only [X', mem_inter, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hno_sink_in_O i u h1⟩⟩
    rw [hTX]
  have hrem_nn : 0 ≤ ∑ i ∈ X.filter (fun i => ¬ (D.out i).Nonempty),
      p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) :=
    Finset.sum_nonneg fun i hi => by
      have h0 : D.out i = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hi).2
      rw [h0]; simp only [Finset.empty_inter, Finset.sum_empty, sub_zero]
      exact mul_nonneg (hp_pos i).le (Finset.sum_nonneg fun _ _ => (hp_pos _).le)
  linarith only [hsplit_X, hX'_ge, hrem_nn]

/-- **Turn 24 Theorem 4 Corollary 3 (Unequal-Mass `C_{3d+1}^{1..d}` Transitive-Tournament Blowup):**
If `D` restricted to `X` is a blowup of `C_{3d+1}^{1..d}` with arbitrary transitive-tournament cells
(and arbitrary positive host weights `p`), then `C(X) ≥ 0`! -/
theorem single_cut_cyclic_interval_blowup_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hBp : ∀ i, p i + 3 * D.outSum p i = 1)
    (X : Finset V) {d : ℕ} (hd : 1 ≤ d)
    (cell : V → Fin (3 * d + 1)) (rk : V → ℕ)
    (hrk_inj : ∀ i ∈ X, ∀ j ∈ X, cell i = cell j → rk i = rk j → i = j)
    (harc_X : ∀ i ∈ X, ∀ j ∈ X,
      j ∈ D.out i ↔ (cell j = cell i ∧ rk i < rk j) ∨
        (1 ≤ (cell j - cell i).val ∧ (cell j - cell i).val ≤ d)) :
    0 ≤ ∑ i ∈ X, p i * (D.gapSum p i - ∑ u ∈ D.out i ∩ X, p u) := by
  have : NeZero (3 * d + 1) := ⟨by omega⟩
  refine single_cut_universal_sink_q3 D hQF hp_pos hBp X ?_
  intro i hiX hT
  -- Choose `j ∈ T_i` maximizing lexicographic key `(3d+1) * (cell u - cell i).val + ...`:
  -- First maximize `δ = (cell u - cell i).val`, then maximize `rk u` among ties!
  obtain ⟨j0, hj0, hj0_max⟩ := Finset.exists_max_image (D.out i ∩ X) (fun u => (cell u - cell i).val) hT
  let M_set : Finset V := (D.out i ∩ X).filter fun u => (cell u - cell i).val = (cell j0 - cell i).val
  have hM_ne : M_set.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨hj0, rfl⟩⟩
  obtain ⟨j, hjM, hj_max⟩ := Finset.exists_max_image M_set rk hM_ne
  have hjT : j ∈ D.out i ∩ X := (Finset.mem_filter.mp hjM).1
  have hj_d : (cell j - cell i).val = (cell j0 - cell i).val := (Finset.mem_filter.mp hjM).2
  refine ⟨j, hjT, fun k hkT hne => ?_⟩
  have hkX : k ∈ X := (Finset.mem_inter.mp hkT).2
  have hjX : j ∈ X := (Finset.mem_inter.mp hjT).2
  have hkd_le : (cell k - cell i).val ≤ (cell j - cell i).val := by
    rw [hj_d]; exact hj0_max k hkT
  have hsum : cell j - cell k = (cell j - cell i) - (cell k - cell i) := by rw [sub_sub_sub_cancel_right]
  rw [harc_X k hkX j hjX]
  by_cases heq_d : (cell k - cell i).val = (cell j - cell i).val
  · left
    have hc_eq : cell j = cell k := by
      have : cell k - cell i = cell j - cell i := Fin.ext heq_d
      exact (sub_left_inj.mp this).symm
    have hrk_le : rk k ≤ rk j := hj_max k (Finset.mem_filter.mpr ⟨hkT, heq_d.trans hj_d⟩)
    have hrk_ne : rk k ≠ rk j := fun h => hne (hrk_inj k hkX j hjX hc_eq.symm h)
    exact ⟨hc_eq, lt_of_le_of_ne hrk_le hrk_ne⟩
  · right
    have hlt_d : (cell k - cell i).val < (cell j - cell i).val := lt_of_le_of_ne hkd_le heq_d
    have hj_cap : (cell j - cell i).val ≤ d := by
      rcases (harc_X i hiX j hjX).mp (Finset.mem_inter.mp hjT).1 with ⟨hc, _⟩ | ⟨_, hle⟩
      · simp [hc]
      · exact hle
    have hval : (cell j - cell k).val = (cell j - cell i).val - (cell k - cell i).val := by
      rw [hsum]
      change ((3 * d + 1 - (cell k - cell i).val + (cell j - cell i).val) % (3 * d + 1)) =
        (cell j - cell i).val - (cell k - cell i).val
      have h1 : (cell k - cell i).val < (cell j - cell i).val := hlt_d
      have h2 : (cell j - cell i).val < 3 * d + 1 := (cell j - cell i).isLt
      have h3 : (cell k - cell i).val < 3 * d + 1 := (cell k - cell i).isLt
      have hadd : (3 * d + 1 - (cell k - cell i).val + (cell j - cell i).val) =
          (3 * d + 1) + ((cell j - cell i).val - (cell k - cell i).val) := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

end DATG.Turn24
