/-
  LeanCH/DATG/LocalSinkReductionAndOneSided.lean
  Standalone Lean 4.35 formalization of DATG Batch 4 — Module 10:
  Turn 20 (§§1, 3, 5, 6) & Turn 18 (§§1, 3):
    1. Turn 20 Lemma 1 & Theorem 1 (`§1 (1)–(5)`): One-charge fiber elimination
       and unconditional local-sink exclusion at a minimum-order `SatisfiesThreshold 3`
       failure (zero activity, reversal, or recursive assumptions!).
    2. Turn 20 Theorem 2 (`§3 (10)–(11)`): Universal unconstrained distribution
       obstruction for `SatisfiesThreshold q` at all `q ≥ 3`.
    3. Turn 20 Theorem 4 (`§5 (14)–(18)`): Exact Rayleigh-shifted reversal identity,
       paired unsigned probability equations at `s = 0`, and unclipped singular-value
       matrix identity `‖T_A z‖² - (q - 1)² ‖z‖² = q h (V^{ord} - b²)`.
    4. Turn 20 Theorem 5 (`§6`): Cut-Transfer Theorem and corollary that every
       directed `(q + 1)`-cycle in a least-order threshold failure has ≥ 2 exit tails.
    5. Turn 18 Theorem 1 (`§1 (1)–(2)`): Perron `A1` (`T v ≤ v ⇒ M ≥ 0 ⇒ P ≥ 1`)
       and AM–GM power identity proving scalar Green energy `p_Lᵀ (N v)_L ≥ 0 ⇒ P ≥ 1`.
    6. Turn 18 Theorem 4 (`§3 (10)`): Exact covariant moment lower bound `B_mom ≤ Φ_A3`
       with exact nonnegative remainder, and `B_mom ≥ 0 ⇒ P ≥ 1`.

  Self-contained (`import Mathlib`), 0 `sorry`, 0 `native_decide`, 0 `admit`,
  strict axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

open scoped BigOperators
open Finset

namespace DATG.Turn18_20

/-! ### 0. Core Definitions: Oriented Digraphs, Girth, and Threshold Functional -/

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

/-- Directed walk of length `k` from `u` to `v`. -/
inductive DirWalk (D : OrientedDigraph V) : ℕ → V → V → Prop
  | nil (u : V) : DirWalk D 0 u u
  | cons {k : ℕ} {u w v : V} : w ∈ D.out u → DirWalk D k w v → DirWalk D (k + 1) u v

def QFree (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ u, ¬ D.DirWalk k u u

omit [Fintype V] in
lemma qfree_no_triangle {q : ℕ} {D : OrientedDigraph V} (hQF : D.QFree q) (hq : 3 ≤ q)
    {a b c : V} (hab : b ∈ D.out a) (hbc : c ∈ D.out b) (hca : a ∈ D.out c) : False :=
  hQF 3 (by omega) hq a (DirWalk.cons hab (DirWalk.cons hbc (DirWalk.cons hca (DirWalk.nil a))))

/-- Induced subdigraph on `S : Finset V`. -/
def induced (D : OrientedDigraph V) (S : Finset V) : OrientedDigraph S where
  out i := univ.filter fun j : S => j.1 ∈ D.out i.1
  loopless i := by simp [D.loopless i.1]
  oriented i j h := by simp at h ⊢; exact D.oriented i.1 j.1 h

omit [Fintype V] in
@[simp] lemma mem_out_induced (D : OrientedDigraph V) (S : Finset V) (i j : S) :
    j ∈ (D.induced S).out i ↔ j.1 ∈ D.out i.1 := by simp [induced]

omit [Fintype V] in
lemma walk_induced {D : OrientedDigraph V} {S : Finset V} {k : ℕ} {u v : S}
    (w : (D.induced S).DirWalk k u v) : D.DirWalk k u.1 v.1 := by
  induction w with
  | nil a => exact DirWalk.nil a.1
  | cons h _ ih => exact DirWalk.cons ((mem_out_induced D S _ _).mp h) ih

omit [Fintype V] in
lemma qfree_induced {q : ℕ} {D : OrientedDigraph V} (hQF : D.QFree q) (S : Finset V) :
    (D.induced S).QFree q := fun k hk1 hkq u hw => hQF k hk1 hkq u.1 (walk_induced hw)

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

lemma gapQuad_eq_sq_sub (D : OrientedDigraph V) (x : V → ℝ) :
    D.gapQuad x = (∑ i : V, x i) ^ 2 - (∑ i : V, (x i) ^ 2) - 2 * ∑ i : V, x i * D.outSum x i := by
  unfold gapQuad
  have hpt : ∀ i : V, x i * D.gapSum x i =
      x i * (∑ j : V, x j) - (x i) ^ 2 - x i * D.outSum x i - x i * D.inSum x i := fun i => by
    have := D.partition_sum x i; rw [← this]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, D.sum_out_eq_sum_in x x]
  ring

omit [Fintype V] in
lemma outSum_induced (D : OrientedDigraph V) (S : Finset V) (x : V → ℝ) (i : S) :
    (D.induced S).outSum (fun u => x u.1) i = ∑ u ∈ D.out i.1 ∩ S, x u := by
  unfold outSum
  refine Finset.sum_bij (fun u _ => u.1)
    (fun u hu => Finset.mem_inter.mpr ⟨(mem_out_induced D S i u).mp hu, u.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, (Finset.mem_inter.mp hu).2⟩, (mem_out_induced D S i _).mpr (Finset.mem_inter.mp hu).1, rfl⟩)
    (fun _ _ => rfl)

lemma gapSum_induced (D : OrientedDigraph V) (S : Finset V) (x : V → ℝ) (i : S) :
    (D.induced S).gapSum (fun u => x u.1) i = ∑ u ∈ D.gapSet i.1 ∩ S, x u := by
  unfold gapSum
  refine Finset.sum_bij (fun u _ => u.1)
    (fun u hu => by
      have h := (mem_gapSet (D.induced S)).mp hu
      exact Finset.mem_inter.mpr ⟨(mem_gapSet D).mpr
        ⟨fun heq => h.1 (Subtype.ext heq),
         fun h1 => h.2.1 ((mem_out_induced D S i u).mpr h1),
         fun h2 => h.2.2 ((mem_out_induced D S u i).mpr h2)⟩, u.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => by
      have h := (mem_gapSet D).mp (Finset.mem_inter.mp hu).1
      exact ⟨⟨u, (Finset.mem_inter.mp hu).2⟩,
        (mem_gapSet (D.induced S)).mpr ⟨fun heq => h.1 (congrArg Subtype.val heq),
          fun h1 => h.2.1 ((mem_out_induced D S i ⟨u, (Finset.mem_inter.mp hu).2⟩).mp h1),
          fun h2 => h.2.2 ((mem_out_induced D S ⟨u, (Finset.mem_inter.mp hu).2⟩ i).mp h2)⟩, rfl⟩)
    (fun _ _ => rfl)

lemma gapQuad_induced_le (D : OrientedDigraph V) (S : Finset V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (D.induced S).gapQuad (fun u => x u.1) ≤ D.gapQuad x := by
  unfold gapQuad
  simp_rw [gapSum_induced]
  rw [Finset.sum_coe_sort S (fun i => x i * ∑ u ∈ D.gapSet i ∩ S, x u)]
  calc ∑ i ∈ S, x i * ∑ u ∈ D.gapSet i ∩ S, x u
      ≤ ∑ i ∈ S, x i * D.gapSum x i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => hx _) (hx i)
    _ ≤ ∑ i : V, x i * D.gapSum x i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) fun i _ _ =>
          mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)

/-- Threshold functional `V_D(x; b) = ∑_i (max(0, b - q * outSum x i))^2 + (q / (q - 2)) * gapQuad x`. -/
noncomputable def thresholdV (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) +
    ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x

def SatisfiesThreshold (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ∀ b : ℝ, 0 ≤ b → b ^ 2 ≤ thresholdV q D x b

/-- Scaling homogeneity of `thresholdV`. -/
lemma thresholdV_smul {q : ℕ} (D : OrientedDigraph V) (x : V → ℝ) (b c : ℝ) (hc : 0 ≤ c) :
    thresholdV q D (fun i => c * x i) (c * b) = c ^ 2 * thresholdV q D x b := by
  unfold thresholdV outSum gapQuad gapSum
  have h1 : ∑ i : V, (max 0 (c * b - (q : ℝ) * ∑ j ∈ D.out i, c * x j)) ^ 2 =
      c ^ 2 * ∑ i : V, (max 0 (b - (q : ℝ) * ∑ j ∈ D.out i, x j)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, show c * b - (q : ℝ) * (c * ∑ j ∈ D.out i, x j) =
      c * (b - (q : ℝ) * ∑ j ∈ D.out i, x j) by ring]
    rw [show max 0 (c * (b - (q : ℝ) * ∑ j ∈ D.out i, x j)) =
      c * max 0 (b - (q : ℝ) * ∑ j ∈ D.out i, x j) by
        rw [mul_max_of_nonneg _ _ hc, mul_zero], mul_pow]
  have h2 : ∑ i : V, c * x i * ∑ j ∈ D.gapSet i, c * x j =
      c ^ 2 * ∑ i : V, x i * ∑ j ∈ D.gapSet i, x j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [h1, h2]; ring

/-- Local minimum score `L_i = min_{k ∈ {i} ∪ O_i} (q * outSum x k + y k)`. -/
def localMinR (q : ℕ) (D : OrientedDigraph V) (x y : V → ℝ) (i : V) : ℝ :=
  (insert i (D.out i)).inf' (Finset.insert_nonempty _ _) fun k => (q : ℝ) * D.outSum x k + y k

end OrientedDigraph

open OrientedDigraph

private lemma rev_triangle_l2 {V : Type*} [Fintype V] (a b : V → ℝ) :
    Real.sqrt (∑ i : V, (a i) ^ 2) - Real.sqrt (∑ i : V, (b i) ^ 2) ≤
      Real.sqrt (∑ i : V, (a i - b i) ^ 2) := by
  have h1 : 0 ≤ ∑ i : V, (a i - b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : V, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ i : V, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => a i - b i) b
  have hexp : ∑ i : V, (a i) ^ 2 = (∑ i : V, (a i - b i) ^ 2) + (∑ i : V, (b i) ^ 2) +
      2 * ∑ i : V, (a i - b i) * b i := by
    have hpt : ∀ i : V, (a i) ^ 2 = (a i - b i) ^ 2 + (b i) ^ 2 + 2 * ((a i - b i) * b i) := fun _ => by ring
    calc ∑ i : V, (a i) ^ 2
        = ∑ i : V, ((a i - b i) ^ 2 + (b i) ^ 2 + 2 * ((a i - b i) * b i)) := Finset.sum_congr rfl fun i _ => hpt i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnn_ab : 0 ≤ Real.sqrt (∑ i : V, (a i - b i) ^ 2) * Real.sqrt (∑ i : V, (b i) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hdot : ∑ i : V, (a i - b i) * b i ≤
      Real.sqrt (∑ i : V, (a i - b i) ^ 2) * Real.sqrt (∑ i : V, (b i) ^ 2) := by
    have hsq : (Real.sqrt (∑ i : V, (a i - b i) ^ 2) * Real.sqrt (∑ i : V, (b i) ^ 2)) ^ 2 =
        (∑ i : V, (a i - b i) ^ 2) * (∑ i : V, (b i) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    nlinarith only [hcs, hsq, hnn_ab]
  have hsq : ∑ i : V, (a i) ^ 2 ≤
      (Real.sqrt (∑ i : V, (a i - b i) ^ 2) + Real.sqrt (∑ i : V, (b i) ^ 2)) ^ 2 := by
    have hr : (Real.sqrt (∑ i : V, (a i - b i) ^ 2) + Real.sqrt (∑ i : V, (b i) ^ 2)) ^ 2 =
        (∑ i : V, (a i - b i) ^ 2) + (∑ i : V, (b i) ^ 2) +
          2 * (Real.sqrt (∑ i : V, (a i - b i) ^ 2) * Real.sqrt (∑ i : V, (b i) ^ 2)) := by
      rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]; ring
    linarith only [hexp, hdot, hr]
  have hle : Real.sqrt (∑ i : V, (a i) ^ 2) ≤
      Real.sqrt (∑ i : V, (a i - b i) ^ 2) + Real.sqrt (∑ i : V, (b i) ^ 2) := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at this
  linarith only [hle]

private lemma jensen_log {α : Type*} (s : Finset α) (w f : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, 0 < f i) :
    ∑ i ∈ s, w i * Real.log (f i) ≤ Real.log (∑ i ∈ s, w i * f i) := by
  set m := ∑ i ∈ s, w i * f i
  have hm : 0 < m := by
    by_contra hle; push Not at hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi).le).mp
      (le_antisymm hle (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi).le))
    have hw0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi =>
      (mul_eq_zero.mp (h0 i hi)).resolve_right (hf i hi).ne'
    linarith
  have hstep : ∑ i ∈ s, w i * (Real.log (f i) - Real.log m) ≤ ∑ i ∈ s, w i * (f i / m - 1) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by
      rw [← Real.log_div (hf i hi).ne' hm.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hf i hi) hm)) (hw i hi)
  have hrhs : ∑ i ∈ s, w i * (f i / m - 1) = 0 := by
    have hpt : ∀ i, w i * (f i / m - 1) = (w i * f i) / m - w i := fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_div, hw1]
    change m / m - 1 = 0
    rw [div_self hm.ne', sub_self]
  have hlhs : ∑ i ∈ s, w i * (Real.log (f i) - Real.log m) =
      (∑ i ∈ s, w i * Real.log (f i)) - Real.log m := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  linarith

private lemma cs_l2 {V : Type*} [Fintype V] (a b : V → ℝ) :
    ∑ i : V, a i * b i ≤ Real.sqrt (∑ i : V, (a i) ^ 2) * Real.sqrt (∑ i : V, (b i) ^ 2) := by
  have h1 : 0 ≤ ∑ i : V, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : V, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ a b
  have hnn := mul_nonneg (Real.sqrt_nonneg (∑ i : V, (a i) ^ 2)) (Real.sqrt_nonneg (∑ i : V, (b i) ^ 2))
  have hsq : (Real.sqrt (∑ i : V, (a i) ^ 2) * Real.sqrt (∑ i : V, (b i) ^ 2)) ^ 2 =
      (∑ i : V, (a i) ^ 2) * (∑ i : V, (b i) ^ 2) := by rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  nlinarith only [hcs, hsq, hnn]

/-! ### 1. Turn 20 Lemma 1 & Theorem 1: One-Charge Fiber Elimination & Local-Sink Exclusion at `q = 3` -/

/-- **Turn 20 Lemma 1 (`dag_turn20_trackA.md`, eq. `(1)`):**
If every nonempty induced subdigraph of a `q`-free oriented digraph `H` satisfies
`SatisfiesThreshold q`, then for ALL nonnegative `x, y` on `H`:
`∑_i x_i * L_i ≤ (∑ x_i) * √((q / (q - 2)) * G + ∑ y_i²) + (q / 2) * G`. -/
theorem one_charge_fiber_elimination {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (H : OrientedDigraph V) (hQF : H.QFree q)
    (hhered : ∀ S : Finset V, S.Nonempty → SatisfiesThreshold q (H.induced S))
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    let X := ∑ i : V, x i
    let G := H.gapQuad x
    let w := Real.sqrt (((q : ℝ) / ((q : ℝ) - 2)) * G + ∑ i : V, (y i) ^ 2)
    ∑ i : V, x i * H.localMinR q x y i ≤ X * w + ((q : ℝ) / 2) * G := by
  intro X G w
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqh_nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 2) :=
    div_nonneg hq0.le (by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)
  have hwsq_nn : 0 ≤ ((q : ℝ) / ((q : ℝ) - 2)) * G + ∑ i : V, (y i) ^ 2 :=
    add_nonneg (mul_nonneg hqh_nn hG_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
  have hw_sq : w ^ 2 = ((q : ℝ) / ((q : ℝ) - 2)) * G + ∑ i : V, (y i) ^ 2 :=
    Real.sq_sqrt hwsq_nn
  -- Stronger inductive statement on any subset `U : Finset V`.
  have hind : ∀ (n : ℕ) (U : Finset V), U.card = n →
      ∑ i ∈ U, x i * H.localMinR q x y i ≤
        (∑ i ∈ U, x i) * w +
        (q : ℝ) * (∑ i ∈ U, x i * ∑ u ∈ H.gapSet i \ U, x u) +
        ((q : ℝ) / 2) * (∑ i ∈ U, x i * ∑ u ∈ H.gapSet i ∩ U, x u) := by
    intro n
    induction n with
    | zero =>
      intro U hcard
      rw [Finset.card_eq_zero.mp hcard]; simp
    | succ n ih =>
      intro U hcard
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      -- Show `∃ i ∈ U, L_i ≤ w + q * x(F_i \ U)`.
      have hex_i : ∃ i ∈ U, H.localMinR q x y i ≤ w + (q : ℝ) * ∑ u ∈ H.gapSet i \ U, x u := by
        by_contra hall; push Not at hall
        let score (i : V) : ℝ := H.localMinR q x y i - (q : ℝ) * ∑ u ∈ H.gapSet i \ U, x u
        obtain ⟨i0, hi0U, hi0_min⟩ := U.exists_min_image score hUne
        set t : ℝ := score i0
        have ht_gt : w < t := hall i0 hi0U |> fun h => by dsimp only [score, t]; linarith
        have ht_pos : 0 < t := lt_of_le_of_lt hw_nn ht_gt
        -- Set `T = U ∪ O(U)`.
        let T : Finset V := U ∪ U.biUnion H.out
        have hTne : T.Nonempty := hUne.mono Finset.subset_union_left
        have hT_bd : ∀ k : T, t - (q : ℝ) * (H.induced T).outSum (fun u => x u.1) k ≤ y k.1 := by
          intro k
          have hk_or : k.1 ∈ U ∨ k.1 ∈ U.biUnion H.out := Finset.mem_union.mp k.2
          have ⟨i, hiU, hki⟩ : ∃ i ∈ U, k.1 ∈ insert i (H.out i) := by
            rcases hk_or with hU | hO
            · exact ⟨k.1, hU, Finset.mem_insert_self _ _⟩
            · rcases Finset.mem_biUnion.mp hO with ⟨i, hiU, hik⟩
              exact ⟨i, hiU, Finset.mem_insert_of_mem hik⟩
          have hsub : H.out k.1 \ T ⊆ H.gapSet i \ U := fun u hu => by
            have huk : u ∈ H.out k.1 := (Finset.mem_sdiff.mp hu).1
            have hunT : u ∉ T := (Finset.mem_sdiff.mp hu).2
            have hunU : u ∉ U := fun h => hunT (Finset.mem_union_left _ h)
            refine Finset.mem_sdiff.mpr ⟨(mem_gapSet H).mpr ⟨?_, ?_, ?_⟩, hunU⟩
            · intro h; exact hunU (h ▸ hiU)
            · intro h; exact hunT (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiU, h⟩))
            · intro h
              rcases Finset.mem_insert.mp hki with rfl | hik
              · exact H.oriented u k.1 h huk
              · exact qfree_no_triangle hQF hq hik huk h
          have hout_split : H.outSum x k.1 =
              (H.induced T).outSum (fun u => x u.1) k + ∑ u ∈ H.out k.1 \ T, x u := by
            rw [OrientedDigraph.outSum_induced]; unfold OrientedDigraph.outSum
            have hdisj : Disjoint (H.out k.1 ∩ T) (H.out k.1 \ T) :=
              Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            rw [← Finset.sum_union hdisj]
            congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          have hle_gap : ∑ u ∈ H.out k.1 \ T, x u ≤ ∑ u ∈ H.gapSet i \ U, x u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hx _
          have hL_le : H.localMinR q x y i ≤ (q : ℝ) * H.outSum x k.1 + y k.1 :=
            Finset.inf'_le _ hki
          have ht_le : t ≤ score i := hi0_min i hiU
          dsimp only [score] at ht_le
          have hqgap := mul_le_mul_of_nonneg_left hle_gap hq0.le
          rw [hout_split] at hL_le
          linarith
        have hthr := hhered T hTne (fun u => x u.1) (fun u => hx u.1) t ht_pos.le
        unfold OrientedDigraph.thresholdV at hthr
        have hres_le : ∑ k : T, (max 0 (t - (q : ℝ) * (H.induced T).outSum (fun u => x u.1) k)) ^ 2 ≤
            ∑ i : V, (y i) ^ 2 := by
          calc _ ≤ ∑ k : T, (y k.1) ^ 2 := Finset.sum_le_sum fun k _ => by
                have hm : max 0 (t - (q : ℝ) * (H.induced T).outSum (fun u => x u.1) k) ≤ y k.1 :=
                  max_le (hy k.1) (hT_bd k)
                exact pow_le_pow_left₀ (le_max_left _ _) hm 2
            _ = ∑ k ∈ T, (y k) ^ 2 := Finset.sum_coe_sort T (fun k => (y k) ^ 2)
            _ ≤ ∑ i : V, (y i) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => sq_nonneg _
        have hgap_le := H.gapQuad_induced_le T hx
        have hlt_sq : w ^ 2 < t ^ 2 := by nlinarith
        linarith [hthr, hres_le, mul_le_mul_of_nonneg_left hgap_le hqh_nn, hw_sq, hlt_sq]
      obtain ⟨i, hiU, hi_bd⟩ := hex_i
      let U' := U.erase i
      have hcard' : U'.card = n := by rw [Finset.card_erase_of_mem hiU, hcard]; omega
      have hih := ih U' hcard'
      -- Exact accounting identity for removing `i` from `U`!
      have hlhs : ∑ j ∈ U, x j * H.localMinR q x y j =
          x i * H.localMinR q x y i + ∑ j ∈ U', x j * H.localMinR q x y j :=
        (Finset.add_sum_erase U _ hiU).symm
      have hx_split : ∑ j ∈ U, x j = x i + ∑ j ∈ U', x j := (Finset.add_sum_erase U x hiU).symm
      have hgap_ext : ∑ j ∈ U, x j * ∑ u ∈ H.gapSet j \ U, x u =
          x i * ∑ u ∈ H.gapSet i \ U, x u +
          (∑ j ∈ U', x j * ∑ u ∈ H.gapSet j \ U', x u) -
          x i * ∑ u ∈ H.gapSet i ∩ U', x u := by
        rw [← Finset.add_sum_erase U (fun j => x j * ∑ u ∈ H.gapSet j \ U, x u) hiU]
        have hdiff : ∑ j ∈ U', x j * ∑ u ∈ H.gapSet j \ U', x u -
            ∑ j ∈ U', x j * ∑ u ∈ H.gapSet j \ U, x u = x i * ∑ u ∈ H.gapSet i ∩ U', x u := by
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ j ∈ U', x j * ∑ u ∈ H.gapSet j \ U', x u -
              x j * ∑ u ∈ H.gapSet j \ U, x u = if j ∈ H.gapSet i then x j * x i else 0 := fun j _ => by
            by_cases hji : j ∈ H.gapSet i
            · have hij : i ∈ H.gapSet j := H.gapSet_symm.mp hji
              have hset : H.gapSet j \ U' = insert i (H.gapSet j \ U) := by
                ext u; simp only [U', mem_sdiff, mem_erase, mem_insert]
                constructor
                · rintro ⟨hu, h⟩; by_cases hui : u = i
                  · exact Or.inl hui
                  · exact Or.inr ⟨hu, fun hU => h ⟨hui, hU⟩⟩
                · rintro (rfl | ⟨hu, h⟩)
                  · exact ⟨hij, fun h => h.1 rfl⟩
                  · exact ⟨hu, fun h' => h h'.2⟩
              rw [hset, Finset.sum_insert (by simp [hiU]), ite_eq_left hji]; ring
            · have hij : i ∉ H.gapSet j := fun h => hji (H.gapSet_symm.mp h)
              have hset : H.gapSet j \ U' = H.gapSet j \ U := by
                ext u; simp only [U', mem_sdiff, mem_erase]
                exact ⟨fun ⟨hu, h⟩ => ⟨hu, fun hU => h ⟨fun heq => hij (heq ▸ hu), hU⟩⟩,
                  fun ⟨hu, h⟩ => ⟨hu, fun h' => h h'.2⟩⟩
              rw [hset, ite_eq_right hji, sub_self]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter,
              show U'.filter (fun j => j ∈ H.gapSet i) = H.gapSet i ∩ U' by ext u; simp [and_comm],
              Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        linarith
      have hgap_int : ∑ j ∈ U, x j * ∑ u ∈ H.gapSet j ∩ U, x u =
          (∑ j ∈ U', x j * ∑ u ∈ H.gapSet j ∩ U', x u) + 2 * (x i * ∑ u ∈ H.gapSet i ∩ U', x u) := by
        rw [← Finset.add_sum_erase U (fun j => x j * ∑ u ∈ H.gapSet j ∩ U, x u) hiU]
        have hi_eq : H.gapSet i ∩ U = H.gapSet i ∩ U' := by
          ext u; simp only [U', mem_inter, mem_erase]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ((mem_gapSet H).mp h1).1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        have hdiff : ∑ j ∈ U', x j * ∑ u ∈ H.gapSet j ∩ U, x u -
            ∑ j ∈ U', x j * ∑ u ∈ H.gapSet j ∩ U', x u = x i * ∑ u ∈ H.gapSet i ∩ U', x u := by
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ j ∈ U', x j * ∑ u ∈ H.gapSet j ∩ U, x u -
              x j * ∑ u ∈ H.gapSet j ∩ U', x u = if j ∈ H.gapSet i then x j * x i else 0 := fun j _ => by
            by_cases hji : j ∈ H.gapSet i
            · have hij : i ∈ H.gapSet j := H.gapSet_symm.mp hji
              have hset : H.gapSet j ∩ U = insert i (H.gapSet j ∩ U') := by
                ext u; simp only [U', mem_inter, mem_erase, mem_insert]
                constructor
                · rintro ⟨hu, hU⟩; by_cases hui : u = i
                  · exact Or.inl hui
                  · exact Or.inr ⟨hu, hui, hU⟩
                · rintro (rfl | ⟨hu, _, hU⟩)
                  · exact ⟨hij, hiU⟩
                  · exact ⟨hu, hU⟩
              rw [hset, Finset.sum_insert (by simp [U']), ite_eq_left hji]; ring
            · have hij : i ∉ H.gapSet j := fun h => hji (H.gapSet_symm.mp h)
              have hset : H.gapSet j ∩ U = H.gapSet j ∩ U' := by
                ext u; simp only [U', mem_inter, mem_erase]
                exact ⟨fun ⟨hu, hU⟩ => ⟨hu, fun heq => hij (heq ▸ hu), hU⟩, fun ⟨hu, _, hU⟩ => ⟨hu, hU⟩⟩
              rw [hset, ite_eq_right hji, sub_self]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter,
              show U'.filter (fun j => j ∈ H.gapSet i) = H.gapSet i ∩ U' by ext u; simp [and_comm],
              Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hi_eq]; linarith
      have hi_mul := mul_le_mul_of_nonneg_left hi_bd (hx i)
      rw [hlhs, hx_split, hgap_ext, hgap_int]
      linarith
  have hfinal := hind (Fintype.card V) univ Finset.card_univ
  have hsdiff : ∀ i : V, H.gapSet i \ univ = ∅ := fun i => Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  have hinter : ∀ i : V, H.gapSet i ∩ univ = H.gapSet i := fun i => Finset.inter_univ _
  simp only [hsdiff, hinter, Finset.sum_empty, mul_zero] at hfinal
  simpa [X, G, OrientedDigraph.gapQuad, OrientedDigraph.gapSum] using hfinal

/-- Existence of a normalized stationary minimizer for a failing `SatisfiesThreshold q` instance. -/
lemma exists_normalized_threshold_violator {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (hfail : ¬ SatisfiesThreshold q D) :
    ∃ (x y s : V → ℝ) (b : ℝ),
      (∀ i, 0 ≤ x i) ∧ (∑ i : V, x i = 1) ∧ 0 < b ∧
      (∀ i, y i = max 0 (b - (q : ℝ) * D.outSum x i)) ∧
      (∀ i, s i = max 0 ((q : ℝ) * D.outSum x i - b)) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, (q : ℝ) * D.outSum x i + y i = b + s i) ∧
      (∑ i : V, y i < b) ∧
      ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x + ∑ i : V, (y i) ^ 2 < b ^ 2 := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqh_pos : (0 : ℝ) < (q : ℝ) / ((q : ℝ) - 2) :=
    div_pos hq_pos (by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith)
  unfold SatisfiesThreshold at hfail; push Not at hfail
  obtain ⟨x0, hx0_nn, b0, hb0_nn, hlt0⟩ := hfail
  have hb0_pos : 0 < b0 := by
    by_contra hle; have hb0z : b0 = 0 := le_antisymm (le_of_not_gt hle) hb0_nn
    subst hb0z; norm_num at hlt0
    have : 0 ≤ thresholdV q D x0 0 := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hqh_pos.le (Finset.sum_nonneg fun i _ => mul_nonneg (hx0_nn i) (Finset.sum_nonneg fun _ _ => hx0_nn _)))
    linarith
  -- Rescale to threshold `1`.
  let x1 : V → ℝ := fun i => x0 i / b0
  have hx1_nn : ∀ i, 0 ≤ x1 i := fun i => div_nonneg (hx0_nn i) hb0_pos.le
  have hlt1 : thresholdV q D x1 1 < 1 := by
    have hs := D.thresholdV_smul (q := q) x0 b0 (1 / b0) (by positivity)
    have h1 : (fun i => 1 / b0 * x0 i) = x1 := by ext i; dsimp only [x1]; ring
    have h2 : 1 / b0 * b0 = 1 := by field_simp [hb0_pos.ne']
    rw [h1, h2] at hs
    have : (1 / b0) ^ 2 * thresholdV q D x0 b0 < (1 / b0) ^ 2 * b0 ^ 2 :=
      mul_lt_mul_of_pos_left hlt0 (by positivity)
    have h3 : (1 / b0) ^ 2 * b0 ^ 2 = 1 := by field_simp [hb0_pos.ne']
    linarith
  -- Minimize `thresholdV q D · 1` over the compact box `[0, 1/q]^V`.
  let Kbox : Set (V → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (1 / (q : ℝ))
  have hK_comp : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
  let x1c : V → ℝ := fun i => min (x1 i) (1 / (q : ℝ))
  have hx1c_mem : x1c ∈ Kbox := fun i _ => ⟨le_min (hx1_nn i) (by positivity), min_le_right _ _⟩
  have hcont : Continuous (fun x : V → ℝ => thresholdV q D x 1) := by
    unfold thresholdV OrientedDigraph.outSum OrientedDigraph.gapQuad OrientedDigraph.gapSum
    fun_prop
  obtain ⟨xm, hxm_mem, hxm_min⟩ := hK_comp.exists_isMinOn ⟨x1c, hx1c_mem⟩ hcont.continuousOn
  -- Truncating any coordinate above `1/q` cannot increase `thresholdV q D · 1` (since `i` is not in `out i` and gaps decrease).
  have htrunc : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) →
      thresholdV q D (fun i => min (x i) (1 / (q : ℝ))) 1 ≤ thresholdV q D x 1 := by
    intro x hx
    have hstep : ∀ (s : Finset V) (u : V → ℝ), (∀ i, 0 ≤ u i) →
        thresholdV q D (fun i => if i ∈ s then min (u i) (1 / (q : ℝ)) else u i) 1 ≤ thresholdV q D u 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro u _; simp
      | @insert a s ha ih =>
        intro u hu
        let u' : V → ℝ := fun i => if i = a then min (u a) (1 / (q : ℝ)) else u i
        have hstep1 : thresholdV q D u' 1 ≤ thresholdV q D u 1 := by
          by_cases hle : u a ≤ 1 / (q : ℝ)
          · have : u' = u := by
              ext i; dsimp only [u']
              by_cases h : i = a
              · subst h; rw [ite_eq_left rfl, min_eq_left hle]
              · simp [h]
            rw [this]
          · push Not at hle
            unfold thresholdV
            have hu'_a : u' a = 1 / (q : ℝ) := by
              dsimp only [u']; rw [ite_eq_left rfl, min_eq_right hle.le]
            have hres_eq : ∑ i : V, (max 0 (1 - (q : ℝ) * D.outSum u' i)) ^ 2 =
                ∑ i : V, (max 0 (1 - (q : ℝ) * D.outSum u i)) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases ha_i : a ∈ D.out i
              · have h1 : 1 ≤ (q : ℝ) * D.outSum u' i := by
                  have hs1 := Finset.single_le_sum (f := u') (fun j _ => by
                    dsimp only [u']
                    by_cases h : j = a
                    · subst h; rw [ite_eq_left rfl]; exact le_min (hu j) (by positivity)
                    · simp [h, hu j]) ha_i
                  have hqa : (q : ℝ) * u' a = 1 := by rw [hu'_a]; field_simp [hq_pos.ne']
                  have hmul := mul_le_mul_of_nonneg_left hs1 hq_pos.le
                  change 1 ≤ (q : ℝ) * ∑ x ∈ D.out i, u' x
                  linarith
                have h2 : 1 ≤ (q : ℝ) * D.outSum u i := by
                  have hs2 := Finset.single_le_sum (f := u) (fun j _ => hu j) ha_i
                  have hmul := mul_le_mul_of_nonneg_left hs2 hq_pos.le
                  have hqa : 1 ≤ (q : ℝ) * u a := by
                    have := mul_le_mul_of_nonneg_left hle.le hq_pos.le
                    have heq : (q : ℝ) * (1 / (q : ℝ)) = 1 := by field_simp [hq_pos.ne']
                    linarith
                  change 1 ≤ (q : ℝ) * ∑ x ∈ D.out i, u x
                  linarith
                rw [max_eq_left (by linarith), max_eq_left (by linarith)]
              · have : D.outSum u' i = D.outSum u i := Finset.sum_congr rfl fun j hj => by
                  dsimp only [u']; rw [ite_eq_right (fun heq => ha_i (by rwa [← heq]))]
                rw [this]
            have hle_pt : ∀ j : V, u' j ≤ u j := fun j => by
              dsimp only [u']
              by_cases h : j = a
              · subst h; rw [ite_eq_left rfl]; exact min_le_left _ _
              · simp [h]
            have hnn_pt : ∀ j : V, 0 ≤ u' j := fun j => by
              dsimp only [u']
              by_cases h : j = a
              · subst h; rw [ite_eq_left rfl]; exact le_min (hu j) (by positivity)
              · simp [h, hu j]
            have hgap_le : D.gapQuad u' ≤ D.gapQuad u := Finset.sum_le_sum fun i _ => by
              have hs : D.gapSum u' i ≤ D.gapSum u i := Finset.sum_le_sum fun j _ => hle_pt j
              have hnn : 0 ≤ D.gapSum u' i := Finset.sum_nonneg fun j _ => hnn_pt j
              exact mul_le_mul (hle_pt i) hs hnn (hu i)
            linarith [mul_le_mul_of_nonneg_left hgap_le hqh_pos.le]
        have heq_f : (fun i => if i ∈ insert a s then min (u i) (1 / (q : ℝ)) else u i) =
            (fun i => if i ∈ s then min (u' i) (1 / (q : ℝ)) else u' i) := by
          ext i; dsimp only [u']
          by_cases h1 : i = a
          · subst h1; simp [ha]
          · simp [h1]
        rw [heq_f]
        have hu'_nn : ∀ i : V, 0 ≤ u' i := fun i => by
          dsimp only [u']
          by_cases h : i = a
          · subst h; rw [ite_eq_left rfl]; exact le_min (hu i) (by positivity)
          · simp [h, hu i]
        exact le_trans (ih u' hu'_nn) hstep1
    have := hstep univ x hx
    have hfun : (fun i => if i ∈ (univ : Finset V) then min (x i) (1 / (q : ℝ)) else x i) =
        (fun i => min (x i) (1 / (q : ℝ))) := by ext i; simp
    rwa [hfun] at this
  have hxm_nn : ∀ i, 0 ≤ xm i := fun i => (hxm_mem i (Set.mem_univ i)).1
  have hxm_lt1 : thresholdV q D xm 1 < 1 :=
    lt_of_le_of_lt (le_trans (hxm_min hx1c_mem) (htrunc x1 hx1_nn)) hlt1
  have hxm_glob : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → thresholdV q D xm 1 ≤ thresholdV q D x 1 := fun x hx =>
    le_trans (hxm_min fun i _ => ⟨le_min (hx i) (by positivity), min_le_right _ _⟩) (htrunc x hx)
  -- Radial differentiation at `t = 1`: `∑ y_i ≤ thresholdV q D xm 1 < 1`!
  have hrad : ∑ i : V, max 0 (1 - (q : ℝ) * D.outSum xm i) ≤ thresholdV q D xm 1 := by
    let ym : V → ℝ := fun i => max 0 (1 - (q : ℝ) * D.outSum xm i)
    -- For every `ε > 0`, `f(1 + ε) - f(1) ≥ 0`, where `f(t) = thresholdV q D (t • xm) 1`.
    have hf_ge : ∀ ε : ℝ, 0 < ε → 0 ≤ thresholdV q D (fun i => (1 + ε) * xm i) 1 - thresholdV q D xm 1 :=
      fun ε hε => by linarith [hxm_glob (fun i => (1 + ε) * xm i) (fun i => mul_nonneg (by linarith) (hxm_nn i))]
    have hupper : ∀ ε : ℝ, 0 < ε →
        thresholdV q D (fun i => (1 + ε) * xm i) 1 - thresholdV q D xm 1 ≤
        2 * ε * (thresholdV q D xm 1 - ∑ i : V, ym i) +
        ε ^ 2 * (((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad xm + ∑ i : V, ((q : ℝ) * D.outSum xm i) ^ 2) := by
      intro ε hε
      unfold thresholdV
      have hres : ∀ i : V,
          (max 0 (1 - (q : ℝ) * D.outSum (fun j => (1 + ε) * xm j) i)) ^ 2 - (ym i) ^ 2 ≤
          2 * ε * ((ym i) ^ 2 - ym i) + ε ^ 2 * ((q : ℝ) * D.outSum xm i) ^ 2 := fun i => by
        have hout : D.outSum (fun j => (1 + ε) * xm j) i = (1 + ε) * D.outSum xm i := by
          unfold OrientedDigraph.outSum; rw [Finset.mul_sum]
        rw [hout]
        set c := (q : ℝ) * D.outSum xm i
        have hqc : (q : ℝ) * ((1 + ε) * D.outSum xm i) = (1 + ε) * c := by dsimp only [c]; ring
        rw [hqc]
        by_cases h1 : 0 ≤ 1 - c
        · have hy : ym i = 1 - c := max_eq_right h1
          have hsq : (max 0 (1 - (1 + ε) * c)) ^ 2 ≤ (1 - (1 + ε) * c) ^ 2 := by
            by_cases h2 : 0 ≤ 1 - (1 + ε) * c
            · rw [max_eq_right h2]
            · rw [max_eq_left (le_of_not_ge h2)]; norm_num; exact sq_nonneg _
          rw [hy]
          have halg : (1 - (1 + ε) * c) ^ 2 - (1 - c) ^ 2 =
              2 * ε * ((1 - c) ^ 2 - (1 - c)) + ε ^ 2 * c ^ 2 := by ring
          linarith only [hsq, halg]
        · have hy : ym i = 0 := max_eq_left (le_of_not_ge h1)
          have h2 : 1 - (1 + ε) * c ≤ 0 := by
            have hc0 : 0 ≤ c := mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => hxm_nn _)
            have : c ≤ (1 + ε) * c := by nlinarith only [hε, hc0]
            linarith
          rw [max_eq_left h2, hy]
          have hnn : 0 ≤ ε ^ 2 * c ^ 2 := by positivity
          have : (0 : ℝ) ^ 2 - 0 ^ 2 = 0 := by ring
          have : 2 * ε * ((0 : ℝ) ^ 2 - 0) = 0 := by ring
          linarith
      have hgap : D.gapQuad (fun j => (1 + ε) * xm j) = (1 + ε) ^ 2 * D.gapQuad xm := by
        unfold OrientedDigraph.gapQuad OrientedDigraph.gapSum
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; ring
      have hsum_res := Finset.sum_le_sum fun i (_ : i ∈ univ) => hres i
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_res
      rw [Finset.sum_sub_distrib] at hsum_res
      rw [hgap]
      have halg : (1 + ε) ^ 2 * ((q : ℝ) / ((q : ℝ) - 2) * D.gapQuad xm) -
          (q : ℝ) / ((q : ℝ) - 2) * D.gapQuad xm =
          2 * ε * ((q : ℝ) / ((q : ℝ) - 2) * D.gapQuad xm) +
          ε ^ 2 * ((q : ℝ) / ((q : ℝ) - 2) * D.gapQuad xm) := by ring
      have hsp_rhs : 2 * ε * ((∑ i : V, (ym i) ^ 2 + (q : ℝ) / ((q : ℝ) - 2) * D.gapQuad xm) - ∑ i : V, ym i) =
          2 * ε * ((∑ i : V, (ym i) ^ 2) - ∑ i : V, ym i) +
          2 * ε * ((q : ℝ) / ((q : ℝ) - 2) * D.gapQuad xm) := by ring
      dsimp only [ym] at hsum_res hsp_rhs ⊢
      linarith only [hsum_res, halg, hsp_rhs]
    by_contra hgt; push Not at hgt
    set δ := ∑ i : V, ym i - thresholdV q D xm 1
    have hδ_pos : 0 < δ := by linarith
    set C := ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad xm + ∑ i : V, ((q : ℝ) * D.outSum xm i) ^ 2 + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ D.gapQuad xm := Finset.sum_nonneg fun i _ =>
        mul_nonneg (hxm_nn i) (Finset.sum_nonneg fun _ _ => hxm_nn _)
      positivity
    let ε := δ / C
    have hε_pos : 0 < ε := div_pos hδ_pos hC_pos
    have h1 := hf_ge ε hε_pos
    have h2 := hupper ε hε_pos
    have h3 : ε * C = δ := by dsimp only [ε]; field_simp
    nlinarith
  set W := ∑ i : V, xm i
  have hW_pos : 0 < W := by
    by_contra hle; push Not at hle
    have hxz : ∀ i, xm i = 0 := fun i => by
      by_contra hne
      have := Finset.sum_pos' (fun j _ => hxm_nn j) ⟨i, mem_univ i, lt_of_le_of_ne (hxm_nn i) (Ne.symm hne)⟩
      linarith
    have hc1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    unfold thresholdV at hxm_lt1
    have h0 : ∑ i : V, (max 0 (1 - (q : ℝ) * D.outSum xm i)) ^ 2 = (Fintype.card V : ℝ) := by
      simp [OrientedDigraph.outSum, hxz]
    have hg0 : D.gapQuad xm = 0 := by
      simp [OrientedDigraph.gapQuad, hxz]
    rw [h0, hg0] at hxm_lt1
    linarith
  let x : V → ℝ := fun i => xm i / W
  let b : ℝ := 1 / W
  let y : V → ℝ := fun i => max 0 (b - (q : ℝ) * D.outSum x i)
  let s : V → ℝ := fun i => max 0 ((q : ℝ) * D.outSum x i - b)
  refine ⟨x, y, s, b, fun i => div_nonneg (hxm_nn i) hW_pos.le,
    by dsimp only [x]; rw [← Finset.sum_div, div_self hW_pos.ne'],
    by positivity, fun _ => rfl, fun _ => rfl,
    fun _ => le_max_left _ _, fun _ => le_max_left _ _,
    fun i => by
      dsimp only [y, s]
      by_cases h : (q : ℝ) * D.outSum x i ≤ b
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring,
    ?_, ?_⟩
  · have hys : ∑ i : V, y i = (∑ i : V, max 0 (1 - (q : ℝ) * D.outSum xm i)) / W := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y, b, x, OrientedDigraph.outSum]
      rw [← Finset.sum_div, show 1 / W - (q : ℝ) * ((∑ j ∈ D.out i, xm j) / W) =
        (1 / W) * (1 - (q : ℝ) * ∑ j ∈ D.out i, xm j) by ring]
      rw [show (0 : ℝ) = (1 / W) * 0 by ring, ← mul_max_of_nonneg _ _ (by positivity)]
      ring
    rw [hys]; dsimp only [b]; rw [div_lt_div_iff_of_pos_right hW_pos]
    linarith
  · have hs := D.thresholdV_smul (q := q) xm 1 (1 / W) (by positivity)
    have h1 : (fun i => 1 / W * xm i) = x := by ext i; dsimp only [x]; ring
    have h2 : 1 / W * 1 = b := by dsimp only [b]; ring
    rw [h1, h2] at hs
    unfold thresholdV at hs
    have : (1 / W) ^ 2 * thresholdV q D xm 1 < (1 / W) ^ 2 * 1 :=
      mul_lt_mul_of_pos_left hxm_lt1 (by positivity)
    have hb2 : b ^ 2 = (1 / W) ^ 2 := by dsimp only [b]
    unfold thresholdV at this; dsimp only [y]
    linarith only [hs, this, hb2]

/-- **Turn 20 Theorem 1 (`dag_turn20_trackA.md`, §1):**
At `q = 3`, suppose `D` is a `3`-free oriented digraph in which every nonempty `O_i` has an
internal sink `σ(i)` and every nonempty induced subdigraph of each fiber `S_j = {i | σ(i) = j}`
satisfies `SatisfiesThreshold 3`. Then `SatisfiesThreshold 3 D`! -/
private lemma local_sinks_case2_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {x y v w : V → ℝ} {b a G G0 E A0 K Dval : ℝ}
    (hA0_eq : A0 = ∑ j : V, (v j) ^ 2)
    (hA0_lt : A0 < 1 - b / 3)
    (hD_eq : Dval = 3 * G + (∑ i : V, (y i) ^ 2) - b ^ 2)
    (hD_neg : Dval < 0)
    (hE_nn : 0 ≤ E) (hK_nn : 0 ≤ K) (hG0_le_E : G0 ≤ E)
    (h2xA : 2 * ∑ i : V, x i * D.outSum x i = 1 - (∑ i : V, (x i) ^ 2) - G)
    (hxr : b ≤ 3 * (∑ i : V, x i * D.outSum x i) + ∑ i : V, x i * y i)
    (hvr : b ≤ 3 * (G - E) + ∑ j : V, v j * y j)
    (h3 : (∑ j : V, (v j - w j) ^ 2) + 2 * (∑ j : V, (v j - y j) ^ 2) +
        6 * E - 3 * G0 + 4 * K ≤ 3 * (Dval + a ^ 2))
    (h4 : 3 * a + 3 * A0 ≤ 2 * (∑ j : V, v j * w j) + (∑ j : V, v j * y j) + 3 * E - K)
    (ha_def : a = b - 1) (ha_pos : 0 < a) : False := by
  have h2b_le : 2 * b ≤ (3 / 2) * (1 - (∑ i : V, (x i) ^ 2) + G) - 3 * E +
      (∑ i : V, x i * y i) + (∑ j : V, v j * y j) := by
    have h3A : 3 * ∑ i : V, x i * D.outSum x i = (3 / 2) * (1 - (∑ i : V, (x i) ^ 2) - G) := by
      linarith only [h2xA]
    linarith only [hxr, hvr, h3A]
  have hsq_xy : -3 * (∑ i : V, (x i) ^ 2) - (∑ i : V, (y i) ^ 2) +
      2 * (∑ i : V, x i * y i) + 2 * (∑ j : V, v j * y j) ≤ (3 / 2) * A0 := by
    have h1 : 0 ≤ ∑ i : V, (x i + v i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : V, (x i - (1 / 2) * v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he1 : ∑ i : V, (x i + v i - y i) ^ 2 =
        (∑ i : V, (x i) ^ 2) + A0 + (∑ i : V, (y i) ^ 2) +
        2 * (∑ i : V, x i * v i) - 2 * (∑ i : V, x i * y i) - 2 * (∑ i : V, v i * y i) := by
      rw [hA0_eq]
      have hpt : ∀ i, (x i + v i - y i) ^ 2 = (x i) ^ 2 + (v i) ^ 2 + (y i) ^ 2 +
          2 * (x i * v i) - 2 * (x i * y i) - 2 * (v i * y i) := fun _ => by ring
      rw [Finset.sum_congr rfl fun i _ => hpt i,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have he2 : 2 * ∑ i : V, (x i - (1 / 2) * v i) ^ 2 =
        2 * (∑ i : V, (x i) ^ 2) - 2 * (∑ i : V, x i * v i) + (1 / 2) * A0 := by
      rw [hA0_eq]
      have hpt : ∀ i, 2 * (x i - (1 / 2) * v i) ^ 2 =
          2 * (x i) ^ 2 - 2 * (x i * v i) + (1 / 2) * (v i) ^ 2 := fun _ => by ring
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hpt i,
        Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [h1, h2, he1, he2]
  have hA0_nn : 0 ≤ A0 := by rw [hA0_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha_lt_half : a < 1 / 2 := by
    have hprod : (b - 1) * (3 - b) < (3 / 2) * A0 := by
      have hbd_alg : 4 * b - 3 - b ^ 2 = (b - 1) * (3 - b) := by ring
      linarith only [h2b_le, hD_eq, hD_neg, hsq_xy, hE_nn, hbd_alg]
    have h3b_pos : 0 < 3 - b := by linarith only [hA0_lt, hA0_nn]
    have hcmp : (b - 1) * (3 - b) < (3 / 2) * (1 - b / 3) := by linarith only [hprod, hA0_lt]
    have hfac : (3 / 2) * (1 - b / 3) - (b - 1) * (3 - b) = (b - 3 / 2) * (b - 3) := by ring
    have hpos_prod : 0 < (b - 3 / 2) * (b - 3) := by linarith only [hcmp, hfac]
    have hb_lt : b < 3 / 2 := by nlinarith only [hpos_prod, h3b_pos]
    linarith only [ha_def, hb_lt]
  have hA0_lt_23 : A0 < 2 / 3 := by linarith only [hA0_lt, ha_def, ha_pos]
  have hE_le : E ≤ a ^ 2 := by
    have hnn1 : 0 ≤ ∑ j : V, (v j - w j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ j : V, (v j - y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h3, hD_neg, hG0_le_E, hK_nn, hnn1, hnn2]
  have hsum_norm : ∑ j : V, (w j - v j) ^ 2 + 2 * ∑ j : V, (y j - v j) ^ 2 < 3 * a ^ 2 - 3 * E := by
    have e1 : ∑ j : V, (w j - v j) ^ 2 = ∑ j : V, (v j - w j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ j : V, (y j - v j) ^ 2 = ∑ j : V, (v j - y j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    linarith only [h3, hD_neg, hG0_le_E, hK_nn]
  have hpos_rhs : 0 < 3 * a ^ 2 - 3 * E := by
    have hnn : 0 ≤ ∑ j : V, (w j - v j) ^ 2 + 2 * ∑ j : V, (y j - v j) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    linarith only [hsum_norm, hnn]
  have hcs_final : 2 * (∑ j : V, v j * (w j - v j)) + ∑ j : V, v j * (y j - v j) ≤
      Real.sqrt ((9 / 2) * A0) * Real.sqrt (3 * a ^ 2 - 3 * E) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => 2 * v j) (fun j => w j - v j)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => v j / Real.sqrt 2)
      (fun j => Real.sqrt 2 * (y j - v j))
    have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc1 : ∑ j : V, (2 * v j) ^ 2 = 4 * A0 := by
      rw [hA0_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hc2 : ∑ j : V, (v j / Real.sqrt 2) ^ 2 = (1 / 2) * A0 := by
      rw [hA0_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [div_pow, hs2_sq]; ring
    have hw2 : ∑ j : V, (Real.sqrt 2 * (y j - v j)) ^ 2 = 2 * ∑ j : V, (y j - v j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [mul_pow, hs2_sq]
    have hdot1 : ∑ j : V, 2 * v j * (w j - v j) = 2 * ∑ j : V, v j * (w j - v j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hdot2 : ∑ j : V, (v j / Real.sqrt 2) * (Real.sqrt 2 * (y j - v j)) =
        ∑ j : V, v j * (y j - v j) :=
      Finset.sum_congr rfl fun _ _ => by field_simp
    rw [hc1, hdot1] at h1; rw [hc2, hw2, hdot2] at h2
    set X1 := 2 * ∑ j : V, v j * (w j - v j)
    set X2 := ∑ j : V, v j * (y j - v j)
    set N1 := ∑ j : V, (w j - v j) ^ 2
    set N2 := 2 * ∑ j : V, (y j - v j) ^ 2
    have hN1_nn : 0 ≤ N1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hN2_nn : 0 ≤ N2 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hmix : 2 * X1 * X2 ≤ 4 * A0 * N2 + ((1 / 2) * A0) * N1 := by
      have hprod : (X1 * X2) ^ 2 ≤ (4 * A0 * N2) * (((1 / 2) * A0) * N1) := by
        rw [show (X1 * X2) ^ 2 = X1 ^ 2 * X2 ^ 2 by ring]
        calc X1 ^ 2 * X2 ^ 2 ≤ (4 * A0 * N1) * (((1 / 2) * A0) * N2) :=
              mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (by linarith only [hA0_nn]) hN1_nn)
          _ = (4 * A0 * N2) * (((1 / 2) * A0) * N1) := by ring
      have hrt : (Real.sqrt (4 * A0 * N2)) ^ 2 = 4 * A0 * N2 :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hA0_nn) hN2_nn)
      have hrt2 : (Real.sqrt (((1 / 2) * A0) * N1)) ^ 2 = ((1 / 2) * A0) * N1 :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hA0_nn) hN1_nn)
      have hmnn := mul_nonneg (Real.sqrt_nonneg (4 * A0 * N2)) (Real.sqrt_nonneg (((1 / 2) * A0) * N1))
      nlinarith only [hprod, hrt, hrt2, hmnn,
        sq_nonneg (Real.sqrt (4 * A0 * N2) - Real.sqrt (((1 / 2) * A0) * N1))]
    have h2pair : (X1 + X2) ^ 2 ≤ ((9 / 2) * A0) * (N1 + N2) := by nlinarith only [h1, h2, hmix]
    have hle_rhs : ((9 / 2) * A0) * (N1 + N2) ≤ ((9 / 2) * A0) * (3 * a ^ 2 - 3 * E) :=
      mul_le_mul_of_nonneg_left hsum_norm.le (by linarith only [hA0_nn])
    have hrt_sq : (Real.sqrt ((9 / 2) * A0) * Real.sqrt (3 * a ^ 2 - 3 * E)) ^ 2 =
        ((9 / 2) * A0) * (3 * a ^ 2 - 3 * E) := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [hA0_nn]), Real.sq_sqrt hpos_rhs.le]
    nlinarith only [h2pair, hle_rhs, hrt_sq,
      mul_nonneg (Real.sqrt_nonneg ((9 / 2) * A0)) (Real.sqrt_nonneg (3 * a ^ 2 - 3 * E))]
  have h3a_le : 3 * a ≤ 2 * (∑ j : V, v j * (w j - v j)) + ∑ j : V, v j * (y j - v j) + 3 * E := by
    have e1 : ∑ j : V, v j * (w j - v j) = (∑ j : V, v j * w j) - A0 := by
      rw [hA0_eq]; simp_rw [mul_sub, Finset.sum_sub_distrib, sq]
    have e2 : ∑ j : V, v j * (y j - v j) = (∑ j : V, v j * y j) - A0 := by
      rw [hA0_eq]; simp_rw [mul_sub, Finset.sum_sub_distrib, sq]
    rw [e1, e2]; linarith only [h4, hK_nn]
  have h3a_strict : 3 * a - 3 * E < 3 * Real.sqrt (a ^ 2 - E) := by
    have hA_le3 : (9 / 2) * A0 < 3 := by linarith only [hA0_lt_23]
    have hprod_lt : Real.sqrt ((9 / 2) * A0) * Real.sqrt (3 * a ^ 2 - 3 * E) <
        Real.sqrt 3 * Real.sqrt (3 * a ^ 2 - 3 * E) :=
      mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by linarith only [hA0_nn]) hA_le3)
        (Real.sqrt_pos.mpr hpos_rhs)
    have hsimp : Real.sqrt 3 * Real.sqrt (3 * a ^ 2 - 3 * E) = 3 * Real.sqrt (a ^ 2 - E) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
          show 3 * (3 * a ^ 2 - 3 * E) = 9 * (a ^ 2 - E) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show Real.sqrt 9 = 3 by norm_num]
    linarith only [h3a_le, hcs_final, hprod_lt, hsimp]
  have hsq_final : (3 * Real.sqrt (a ^ 2 - E)) ^ 2 ≤ (3 * a - 3 * E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith only [hE_le])]
    have hfac : (3 * a - 3 * E) ^ 2 - 9 * (a ^ 2 - E) = 9 * E * (1 - 2 * a + E) := by ring
    have hpos_f : 0 ≤ 9 * E * (1 - 2 * a + E) :=
      mul_nonneg (by linarith only [hE_nn]) (by linarith only [ha_lt_half, hE_nn])
    linarith only [hfac, hpos_f]
  have h3aE_nn : 0 ≤ 3 * a - 3 * E := by
    have : E ≤ a := by nlinarith only [hE_le, ha_pos, ha_lt_half]
    linarith only [this]
  nlinarith only [h3a_strict, hsq_final, h3aE_nn, Real.sqrt_nonneg (a ^ 2 - E)]

theorem threshold_of_local_sinks_in_threshold_fibers_q3 {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : OrientedDigraph V) (hQF : D.QFree 3)
    (σ : V → V)
    (hσ_mem : ∀ i, (D.out i).Nonempty → σ i ∈ D.out i)
    (hσ_sink : ∀ i, (D.out i).Nonempty → D.out (σ i) ∩ D.out i = ∅)
    (hσ_held : ∀ i, D.out i = ∅ → σ i = i)
    (hfib : ∀ j : V, ∀ S : Finset V, S.Nonempty → S ⊆ univ.filter (fun i => σ i = j) →
      SatisfiesThreshold 3 (D.induced S)) :
    SatisfiesThreshold 3 D := by
  classical
  let _ := hσ_held
  -- First note: if `D` has an actual sink `u` (`D.out u = ∅`), `SatisfiesThreshold 3 D` is immediate!
  by_cases hsink : ∃ u : V, D.out u = ∅
  · obtain ⟨u, hu⟩ := hsink
    intro x _ b hb
    unfold OrientedDigraph.thresholdV
    have h1 : b ^ 2 ≤ (max 0 (b - 3 * D.outSum x u)) ^ 2 := by
      simp [OrientedDigraph.outSum, hu, max_eq_right hb]
    have h2 : (max 0 (b - 3 * D.outSum x u)) ^ 2 ≤ ∑ i : V, (max 0 (b - 3 * D.outSum x i)) ^ 2 :=
      Finset.single_le_sum (f := fun i => (max 0 (b - 3 * D.outSum x i)) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ u)
    have h3 : 0 ≤ ((3 : ℝ) / ((3 : ℝ) - 2)) * D.gapQuad x :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (by linarith [‹∀ i, 0 ≤ x i› i]) (Finset.sum_nonneg fun _ _ => ‹∀ i, 0 ≤ x i› _))
    linarith
  push Not at hsink
  have hσ_mem' : ∀ i, σ i ∈ D.out i := fun i => hσ_mem i (hsink i)
  have hσ_disj : ∀ i, Disjoint (D.out i) (D.out (σ i)) := fun i =>
    Finset.disjoint_left.mpr fun w h1 h2 =>
      Finset.notMem_empty w (hσ_sink i (hsink i) ▸ Finset.mem_inter.mpr ⟨h2, h1⟩)
  by_contra hfail
  obtain ⟨x, y, s, b, hx_nn, hx_sum, hb_pos, hy_eq, _, hy_nn, hs_nn, hr_eq, hy_sum_lt, hD_lt⟩ :=
    exists_normalized_threshold_violator (q := 3) le_rfl D hfail
  norm_num at hD_lt
  set G : ℝ := D.gapQuad x
  set Dval : ℝ := 3 * G + ∑ i : V, (y i) ^ 2 - b ^ 2
  have hD_neg : Dval < 0 := by linarith
  let S (j : V) : Finset V := univ.filter fun i => σ i = j
  let Wf (i : V) : Finset V := D.out i \ S (σ i)
  let g (i : V) : ℝ := ∑ u ∈ D.gapSet i ∩ S (σ i), x u
  let e (i : V) : ℝ := ∑ u ∈ D.gapSet i \ D.out (σ i), x u
  let v (j : V) : ℝ := ∑ i ∈ S j, x i
  let wsq (j : V) : ℝ := ∑ i ∈ S j, ((y i) ^ 2 + 3 * x i * g i)
  let w (j : V) : ℝ := Real.sqrt (wsq j)
  let r (i : V) : ℝ := 3 * D.outSum x i + y i
  have hsum_fib : ∀ f : V → ℝ, ∑ j : V, ∑ i ∈ S j, f i = ∑ i : V, f i := fun f => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp [S]
    · intro j1 _ j2 _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  set G0 : ℝ := ∑ i : V, x i * g i
  set E : ℝ := ∑ i : V, x i * e i
  set A0 : ℝ := ∑ j : V, (v j) ^ 2
  set K : ℝ := ∑ j : V, v j * s j
  set R : ℝ := ∑ i : V, x i * (b - 3 * ∑ u ∈ Wf i, x u)
  have hv_nn : ∀ j, 0 ≤ v j := fun j => Finset.sum_nonneg fun _ _ => hx_nn _
  have hv_sum : ∑ j : V, v j = 1 := by dsimp only [v]; rw [hsum_fib, hx_sum]
  have hg_nn : ∀ i, 0 ≤ g i := fun i => Finset.sum_nonneg fun _ _ => hx_nn _
  have he_nn : ∀ i, 0 ≤ e i := fun i => Finset.sum_nonneg fun _ _ => hx_nn _
  have hG0_nn : 0 ≤ G0 := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (hg_nn i)
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (he_nn i)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun j _ => mul_nonneg (hv_nn j) (hs_nn j)
  have hwsq_nn : ∀ j, 0 ≤ wsq j := fun j => Finset.sum_nonneg fun i _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (hx_nn i)) (hg_nn i))
  have hw_nn : ∀ j, 0 ≤ w j := fun _ => Real.sqrt_nonneg _
  have hw_sq_sum : ∑ j : V, (w j) ^ 2 = (∑ i : V, (y i) ^ 2) + 3 * G0 := by
    simp_rw [w, Real.sq_sqrt (hwsq_nn _), wsq, Finset.sum_add_distrib, hsum_fib]
    congr 1; dsimp only [G0]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Key set relations: `O_{σ i} ⊆ F_i` and `O_{σ i} ∩ S_{σ i} = ∅`, hence `G0 ≤ E` and `vᵀ A x = G - E`.
  have hOσ_sub_F : ∀ i, D.out (σ i) ⊆ D.gapSet i := fun i u hu => by
    refine (mem_gapSet D).mpr ⟨?_, ?_, ?_⟩
    · intro h; exact D.oriented i (σ i) (hσ_mem' i) (h ▸ hu)
    · intro h; exact Finset.disjoint_left.mp (hσ_disj i) h hu
    · intro h; exact qfree_no_triangle hQF le_rfl (hσ_mem' i) hu h
  have hS_disj_Oσ : ∀ j, Disjoint (S j) (D.out j) := fun j =>
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have hσi : σ i = j := (Finset.mem_filter.mp h1).2
      exact D.oriented i j (hσi ▸ hσ_mem' i) h2
  have hg_le_e : ∀ i, g i ≤ e i := fun i => Finset.sum_le_sum_of_subset_of_nonneg
    (fun u hu => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1,
      fun h => Finset.disjoint_left.mp (hS_disj_Oσ (σ i)) (Finset.mem_inter.mp hu).2 h⟩)
    fun _ _ _ => hx_nn _
  have hG0_le_E : G0 ≤ E := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_le_e i) (hx_nn i)
  have hG_sub_E : ∑ j : V, v j * D.outSum x j = G - E := by
    have hv_out : ∑ j : V, v j * D.outSum x j = ∑ i : V, x i * D.outSum x (σ i) := by
      calc ∑ j : V, v j * D.outSum x j
          = ∑ j : V, ∑ i ∈ S j, x i * D.outSum x (σ i) := Finset.sum_congr rfl fun j _ => by
            dsimp only [v]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = _ := hsum_fib _
    rw [hv_out]; dsimp only [G, E, OrientedDigraph.gapQuad]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub]; congr 1
    unfold OrientedDigraph.outSum OrientedDigraph.gapSum; dsimp only [e]
    have hsplit : D.gapSet i = (D.gapSet i \ D.out (σ i)) ∪ D.out (σ i) := by
      ext u; simp only [mem_union, mem_sdiff]
      exact ⟨fun h => by
        by_cases hu : u ∈ D.out (σ i)
        · exact Or.inr hu
        · exact Or.inl ⟨h, hu⟩,
        fun h => by
        rcases h with ⟨h, _⟩ | h
        · exact h
        · exact hOσ_sub_F i h⟩
    have hd : Disjoint (D.gapSet i \ D.out (σ i)) (D.out (σ i)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
    have hsp : (∑ u ∈ D.gapSet i, x u) =
        (∑ u ∈ D.gapSet i \ D.out (σ i), x u) + ∑ u ∈ D.out (σ i), x u := by
      rw [← Finset.sum_union hd, ← hsplit]
    linarith only [hsp]
  -- Apply Lemma 1 (`one_charge_fiber_elimination`) on each fiber `S j` to prove `(2)`!
  have h2 : R ≤ (∑ j : V, v j * w j) + 3 * (E - G0) + (3 / 2) * G0 := by
    have hfib_bd : ∀ j : V,
        ∑ i ∈ S j, x i * (b - 3 * ∑ u ∈ Wf i, x u) ≤
          v j * w j + 3 * (∑ i ∈ S j, x i * (e i - g i)) + (3 / 2) * ∑ i ∈ S j, x i * g i := by
      intro j
      by_cases hSne : (S j).Nonempty
      · let Hj := D.induced (S j)
        let xj : S j → ℝ := fun i => x i.1
        let yj : S j → ℝ := fun i => y i.1
        have hlem1 := one_charge_fiber_elimination (q := 3) le_rfl Hj
          (OrientedDigraph.qfree_induced hQF (S j))
          (fun T hTne => by
            -- Pull back `T : Finset (S j)` to `T' : Finset V`, `T' ⊆ S j`!
            let T' : Finset V := T.image Subtype.val
            have hT'ne : T'.Nonempty := hTne.image Subtype.val
            have hT'sub : T' ⊆ S j := fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩; exact a.2
            have hthr := hfib j T' hT'ne hT'sub
            intro z hz c hc
            let z' : T' → ℝ := fun u => z ⟨⟨u.1, hT'sub u.2⟩, by
              rcases Finset.mem_image.mp u.2 with ⟨a, ha, heq⟩
              convert ha using 1; exact Subtype.ext heq.symm⟩
            have h1 := hthr z' (fun u => hz _) c hc
            have hbij : ∀ (u : T),
                (Hj.induced T).outSum z u = (D.induced T').outSum z' ⟨u.1.1, Finset.mem_image_of_mem _ u.2⟩ := by
              intro u; unfold OrientedDigraph.outSum
              refine Finset.sum_bij (fun a _ => ⟨a.1.1, Finset.mem_image_of_mem _ a.2⟩)
                (fun a ha => (mem_out_induced D T' _ _).mpr ((mem_out_induced D (S j) _ _).mp ((mem_out_induced Hj T _ _).mp ha)))
                (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : T' → V) h)))
                (fun b hb => by
                  rcases Finset.mem_image.mp b.2 with ⟨a, ha, heq⟩
                  refine ⟨⟨a, ha⟩, ?_, Subtype.ext heq⟩
                  have h' : b.1 ∈ D.out u.1.1 := (mem_out_induced D T' _ _).mp hb
                  exact (mem_out_induced Hj T _ _).mpr ((mem_out_induced D (S j) _ _).mpr (heq ▸ h')))
                (fun _ _ => rfl)
            have hbij_g : ∀ (u : T),
                (Hj.induced T).gapSum z u = (D.induced T').gapSum z' ⟨u.1.1, Finset.mem_image_of_mem _ u.2⟩ := by
              intro u; unfold OrientedDigraph.gapSum
              refine Finset.sum_bij (fun a _ => ⟨a.1.1, Finset.mem_image_of_mem _ a.2⟩)
                (fun a ha => by
                  have h := (mem_gapSet (Hj.induced T)).mp ha
                  exact (mem_gapSet (D.induced T')).mpr
                    ⟨fun heq => h.1 (Subtype.ext (Subtype.ext (congrArg (Subtype.val : T' → V) heq))),
                     fun h1 => h.2.1 ((mem_out_induced Hj T _ _).mpr ((mem_out_induced D (S j) _ _).mpr ((mem_out_induced D T' _ _).mp h1))),
                     fun h2 => h.2.2 ((mem_out_induced Hj T _ _).mpr ((mem_out_induced D (S j) _ _).mpr ((mem_out_induced D T' _ _).mp h2)))⟩)
                (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : T' → V) h)))
                (fun b hb => by
                  rcases Finset.mem_image.mp b.2 with ⟨a, ha, heq⟩
                  have h := (mem_gapSet (D.induced T')).mp hb
                  refine ⟨⟨a, ha⟩, (mem_gapSet (Hj.induced T)).mpr
                    ⟨fun heq' => h.1 (Subtype.ext (by rw [← heq]; exact congrArg (fun p => p.1.1) heq')),
                     fun h1 => h.2.1 ((mem_out_induced D T' _ _).mpr (heq ▸ (mem_out_induced D (S j) _ _).mp ((mem_out_induced Hj T _ _).mp h1))),
                     fun h2 => h.2.2 ((mem_out_induced D T' _ _).mpr (heq ▸ (mem_out_induced D (S j) _ _).mp ((mem_out_induced Hj T _ _).mp h2)))⟩, Subtype.ext heq⟩)
                (fun _ _ => rfl)
            have heq_V : thresholdV 3 (Hj.induced T) z c = thresholdV 3 (D.induced T') z' c := by
              unfold thresholdV; congr 1
              · refine Finset.sum_bij (fun u _ => ⟨u.1.1, Finset.mem_image_of_mem _ u.2⟩)
                  (fun _ _ => mem_univ _)
                  (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : T' → V) h)))
                  (fun b _ => by
                    rcases Finset.mem_image.mp b.2 with ⟨a, ha, heq⟩
                    exact ⟨⟨a, ha⟩, mem_univ _, Subtype.ext heq⟩)
                  (fun u _ => by rw [hbij u])
              · congr 1; unfold OrientedDigraph.gapQuad
                refine Finset.sum_bij (fun u _ => ⟨u.1.1, Finset.mem_image_of_mem _ u.2⟩)
                  (fun _ _ => mem_univ _)
                  (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : T' → V) h)))
                  (fun b _ => by
                    rcases Finset.mem_image.mp b.2 with ⟨a, ha, heq⟩
                    exact ⟨⟨a, ha⟩, mem_univ _, Subtype.ext heq⟩)
                  (fun u _ => by rw [hbij_g u])
            rw [heq_V]; exact h1)
          xj yj (fun i => hx_nn i.1) (fun i => hy_nn i.1)
        norm_num at hlem1
        have hG_eq : Hj.gapQuad xj = ∑ i ∈ S j, x i * g i := by
          unfold OrientedDigraph.gapQuad
          have hgs : ∀ i : S j, Hj.gapSum xj i = ∑ u ∈ D.gapSet i.1 ∩ S j, x u := fun i =>
            OrientedDigraph.gapSum_induced D (S j) x i
          simp_rw [hgs]
          rw [Finset.sum_coe_sort (S j) (fun i => x i * ∑ u ∈ D.gapSet i ∩ S j, x u)]
          exact Finset.sum_congr rfl fun i hi => by
            dsimp only [g]; rw [(Finset.mem_filter.mp hi).2]
        have hy_eq_j : ∑ i : S j, (yj i) ^ 2 = ∑ i ∈ S j, (y i) ^ 2 :=
          Finset.sum_coe_sort (S j) (fun i => (y i) ^ 2)
        have hX_eq : ∑ i : S j, xj i = v j := Finset.sum_coe_sort (S j) x
        have hw_eq_j : Real.sqrt (3 * Hj.gapQuad xj + ∑ i : S j, (yj i) ^ 2) = w j := by
          congr 1; rw [hG_eq, hy_eq_j]; dsimp only [wsq]
          rw [Finset.sum_add_distrib, Finset.mul_sum, add_comm]
          exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => by ring)
        have hX_att : ∑ i ∈ (S j).attach, xj i = v j := by
          simpa [xj, v] using Finset.sum_attach (S j) x
        have hy_att : ∑ i ∈ (S j).attach, (yj i) ^ 2 = ∑ i ∈ S j, (y i) ^ 2 := by
          simpa [yj] using Finset.sum_attach (S j) (fun i => (y i) ^ 2)
        have hsum_L_eq : ∑ i ∈ (S j).attach, xj i * Hj.localMinR 3 xj yj i =
            ∑ i : S j, xj i * Hj.localMinR 3 xj yj i := by
          simp
        rw [hX_att, hy_att] at hlem1
        have hw_eq_j' : Real.sqrt (3 * Hj.gapQuad xj + ∑ i ∈ S j, (y i) ^ 2) = w j := by
          congr 1; rw [hG_eq]; dsimp only [wsq]
          rw [Finset.sum_add_distrib, Finset.mul_sum, add_comm]
          exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => by ring)
        rw [hw_eq_j', hG_eq] at hlem1
        -- Pointwise lower bound: `b - 3 * x(Wf i) - 3 * (e i - g i) ≤ Hj.localMinR 3 xj yj i`.
        have hL_lb : ∀ i : S j, b - 3 * ∑ u ∈ Wf i.1, x u - 3 * (e i.1 - g i.1) ≤ Hj.localMinR 3 xj yj i := by
          intro i
          apply Finset.le_inf'
          intro k hk
          have hσi : σ i.1 = j := (Finset.mem_filter.mp i.2).2
          have hσk : σ k.1 = j := (Finset.mem_filter.mp k.2).2
          have hsub_W : Wf k.1 ⊆ Wf i.1 ∪ ((D.gapSet i.1 \ D.out j) \ S j) := fun u hu => by
            have huk : u ∈ D.out k.1 := (Finset.mem_sdiff.mp hu).1
            have hunS : u ∉ S j := by have h := (Finset.mem_sdiff.mp hu).2; rwa [hσk] at h
            by_cases hui : u ∈ D.out i.1
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hui, by rwa [hσi]⟩)
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hunS⟩)
              · rcases Finset.mem_insert.mp hk with rfl | hik
                · exact absurd huk hui
                · have hik' : k.1 ∈ D.out i.1 := (OrientedDigraph.mem_out_induced D (S j) i k).mp hik
                  refine (mem_gapSet D).mpr ⟨fun heq => D.oriented i.1 k.1 hik' (heq ▸ huk), hui, ?_⟩
                  intro h; exact qfree_no_triangle hQF le_rfl hik' huk h
              · intro h; exact Finset.disjoint_left.mp (hσ_disj k.1) huk (by rwa [hσk])
          have hW_le : ∑ u ∈ Wf k.1, x u ≤ (∑ u ∈ Wf i.1, x u) + (e i.1 - g i.1) := by
            have hdisj_W : Disjoint (Wf i.1) ((D.gapSet i.1 \ D.out j) \ S j) :=
              Finset.disjoint_left.mpr fun u h1 h2 =>
                ((mem_gapSet D).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).2.1
                  (Finset.mem_sdiff.mp h1).1
            have hdiff_eq : ∑ u ∈ (D.gapSet i.1 \ D.out j) \ S j, x u = e i.1 - g i.1 := by
              dsimp only [e, g]; rw [hσi]
              have hsp : D.gapSet i.1 \ D.out j =
                  ((D.gapSet i.1 \ D.out j) \ S j) ∪ (D.gapSet i.1 ∩ S j) := by
                ext u; simp only [mem_union, mem_sdiff, mem_inter]
                constructor
                · rintro ⟨h1, h2⟩; by_cases hu : u ∈ S j
                  · exact Or.inr ⟨h1, hu⟩
                  · exact Or.inl ⟨⟨h1, h2⟩, hu⟩
                · rintro (⟨⟨h1, h2⟩, _⟩ | ⟨h1, h2⟩)
                  · exact ⟨h1, h2⟩
                  · exact ⟨h1, fun h => Finset.disjoint_left.mp (hS_disj_Oσ j) h2 h⟩
              have hd : Disjoint ((D.gapSet i.1 \ D.out j) \ S j) (D.gapSet i.1 ∩ S j) :=
                Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
              have := congrArg (fun s : Finset V => ∑ u ∈ s, x u) hsp
              rw [Finset.sum_union hd] at this; linarith
            calc ∑ u ∈ Wf k.1, x u
                ≤ ∑ u ∈ Wf i.1 ∪ ((D.gapSet i.1 \ D.out j) \ S j), x u :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_W fun _ _ _ => hx_nn _
              _ = (∑ u ∈ Wf i.1, x u) + ∑ u ∈ (D.gapSet i.1 \ D.out j) \ S j, x u :=
                  Finset.sum_union hdisj_W
              _ = _ := by rw [hdiff_eq]
          have hout_k : D.outSum x k.1 = Hj.outSum xj k + ∑ u ∈ Wf k.1, x u := by
            rw [OrientedDigraph.outSum_induced]; unfold OrientedDigraph.outSum; dsimp only [Wf]; rw [hσk]
            rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
            congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          have hrk : b ≤ 3 * D.outSum x k.1 + y k.1 := by
            have := hr_eq k.1; norm_num at this; linarith only [this, hs_nn k.1]
          change b - 3 * ∑ u ∈ Wf i.1, x u - 3 * (e i.1 - g i.1) ≤ ((3 : ℕ) : ℝ) * Hj.outSum xj k + yj k
          dsimp only [yj]; push_cast; linarith only [hrk, hout_k, hW_le]
        have hlhs : (∑ i ∈ S j, x i * (b - 3 * ∑ u ∈ Wf i, x u)) - 3 * ∑ i ∈ S j, x i * (e i - g i) ≤
            ∑ i : S j, xj i * Hj.localMinR 3 xj yj i := by
          calc _ = ∑ i ∈ S j, x i * (b - 3 * ∑ u ∈ Wf i, x u - 3 * (e i - g i)) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ i : S j, xj i * (b - 3 * ∑ u ∈ Wf i.1, x u - 3 * (e i.1 - g i.1)) :=
                  (Finset.sum_coe_sort (S j) _).symm
            _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL_lb i) (hx_nn i.1)
        linarith
      · dsimp only [v, w, wsq]
        simp [Finset.not_nonempty_iff_eq_empty.mp hSne]
    calc R = ∑ j : V, ∑ i ∈ S j, x i * (b - 3 * ∑ u ∈ Wf i, x u) := (hsum_fib _).symm
      _ ≤ ∑ j : V, (v j * w j + 3 * (∑ i ∈ S j, x i * (e i - g i)) + (3 / 2) * ∑ i ∈ S j, x i * g i) :=
          Finset.sum_le_sum fun j _ => hfib_bd j
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fib]
          have : ∑ i : V, x i * (e i - g i) = E - G0 := by
            dsimp only [E, G0]; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this]
  -- Two exact identities:
  set d : ℝ := 1 - b
  have h1_id : Dval = b * d + (∑ i : V, (y i) ^ 2) - (∑ j : V, v j * y j) + K + 3 * E := by
    have hv_r : ∑ j : V, v j * r j = b + K := by
      have : ∀ j, v j * r j = b * v j + v j * s j := fun j => by
        dsimp only [r]; linear_combination v j * hr_eq j
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum]; ring
    have hv_r_eq : ∑ j : V, v j * r j = 3 * (G - E) + ∑ j : V, v j * y j := by
      have : ∀ j, v j * r j = 3 * (v j * D.outSum x j) + v j * y j := fun j => by dsimp only [r]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hG_sub_E]
    dsimp only [Dval, d]; linarith
  have h2_id : 3 * d = 3 * A0 - 2 * R - 3 * G0 - (∑ j : V, v j * y j) + K + 3 * E := by
    have h2xA : 2 * ∑ i : V, x i * D.outSum x i = 1 - (∑ i : V, (x i) ^ 2) - G := by
      have hgq := D.gapQuad_eq_sq_sub x; rw [hx_sum] at hgq; dsimp only [G]
      linarith only [hgq]
    have hfibA : 2 * ∑ i : V, x i * (∑ u ∈ D.out i ∩ S (σ i), x u) = A0 - (∑ i : V, (x i) ^ 2) - G0 := by
      have := Finset.sum_congr rfl fun j (_ : j ∈ univ) =>
        (D.induced (S j)).gapQuad_eq_sq_sub (fun i => x i.1)
      have hG_s : ∑ j : V, (D.induced (S j)).gapQuad (fun i => x i.1) = G0 := by
        dsimp only [G0]; rw [← hsum_fib (fun i => x i * g i)]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold OrientedDigraph.gapQuad
        have hgs : ∀ i : S j, (D.induced (S j)).gapSum (fun u => x u.1) i = ∑ u ∈ D.gapSet i.1 ∩ S j, x u :=
          fun i => OrientedDigraph.gapSum_induced D (S j) x i
        rw [Finset.sum_congr rfl fun i _ => congrArg (x i.1 * ·) (hgs i)]
        rw [Finset.sum_coe_sort (S j) (fun i => x i * ∑ u ∈ D.gapSet i ∩ S j, x u)]
        exact Finset.sum_congr rfl fun i hi => by
          dsimp only [g]; rw [(Finset.mem_filter.mp hi).2]
      have hA0_s : ∑ j : V, (∑ i : S j, x i.1) ^ 2 = A0 :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_coe_sort (S j) x]
      have hx2_s : ∑ j : V, ∑ i : S j, (x i.1) ^ 2 = ∑ i : V, (x i) ^ 2 := by
        simp_rw [Finset.sum_coe_sort _ (fun i => (x i) ^ 2)]; exact hsum_fib _
      have hout_s : ∑ j : V, ∑ i : S j, x i.1 * (D.induced (S j)).outSum (fun u => x u.1) i =
          ∑ i : V, x i * ∑ u ∈ D.out i ∩ S (σ i), x u := by
        rw [← hsum_fib (fun i => x i * ∑ u ∈ D.out i ∩ S (σ i), x u)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hos : ∀ i : S j, (D.induced (S j)).outSum (fun u => x u.1) i = ∑ u ∈ D.out i.1 ∩ S j, x u :=
          fun i => OrientedDigraph.outSum_induced D (S j) x i
        rw [Finset.sum_congr rfl fun i _ => congrArg (x i.1 * ·) (hos i)]
        rw [Finset.sum_coe_sort (S j) (fun i => x i * ∑ u ∈ D.out i ∩ S j, x u)]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      have hsum_eq := Finset.sum_congr rfl fun j (_ : j ∈ univ) =>
        (D.induced (S j)).gapQuad_eq_sq_sub (fun i => x i.1)
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_eq
      rw [hG_s, hA0_s, hx2_s, hout_s] at hsum_eq; linarith
    have hR_eq : R = b - 3 * ∑ i : V, x i * ∑ u ∈ Wf i, x u := by
      dsimp only [R]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx_sum, one_mul,
        show ∀ i, x i * (3 * ∑ u ∈ Wf i, x u) = 3 * (x i * ∑ u ∈ Wf i, x u) from fun _ => by ring,
        ← Finset.mul_sum]
    have hW_split : ∑ i : V, x i * D.outSum x i =
        (∑ i : V, x i * ∑ u ∈ D.out i ∩ S (σ i), x u) + (∑ i : V, x i * ∑ u ∈ Wf i, x u) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add]; congr 1; unfold OrientedDigraph.outSum; dsimp only [Wf]
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
      congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    dsimp only [d]; linarith [h1_id, h2xA, hfibA, hR_eq, hW_split]
  -- Derive `(3)` and `(4)`!
  have h3 : ∑ j : V, (v j - w j) ^ 2 + 2 * ∑ j : V, (v j - y j) ^ 2 + 6 * E - 3 * G0 + 4 * K ≤
      3 * (Dval + d ^ 2) := by
    have hvw_sq : ∑ j : V, (v j - w j) ^ 2 = A0 - 2 * (∑ j : V, v j * w j) + ∑ j : V, (w j) ^ 2 := by
      dsimp only [A0]; simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hvy_sq : ∑ j : V, (v j - y j) ^ 2 = A0 - 2 * (∑ j : V, v j * y j) + ∑ j : V, (y j) ^ 2 := by
      dsimp only [A0]; simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hbd_eq : b * d = d - d ^ 2 := by dsimp only [d]; ring
    linarith [h1_id, h2_id, h2, hvw_sq, hvy_sq, hw_sq_sum, hbd_eq]
  have h4 : 3 * (b - 1) + 3 * A0 ≤ 2 * (∑ j : V, v j * w j) + (∑ j : V, v j * y j) + 3 * E - K := by
    dsimp only [d] at h2_id; linarith [h2, h2_id]
  -- Case 1: `d ≥ 0` (`b ≤ 1`).
  by_cases hd_nn : 0 ≤ d
  · have hy_norm_pos : 0 < Real.sqrt (∑ i : V, (y i) ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : ∑ i : V, (y i) ^ 2 = 0 := by
        have := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (y i))
        nlinarith [Real.sqrt_nonneg (∑ i : V, (y i) ^ 2)]
      have hvy0 : ∑ j : V, v j * y j = 0 := Finset.sum_eq_zero fun j _ => by
        have hyj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i)).mp h0 j (mem_univ j)
        rw [sq_eq_zero_iff.mp hyj0, mul_zero]
      linarith [h1_id, hD_neg, mul_nonneg hb_pos.le hd_nn, hK_nn, hE_nn]
    set ny := Real.sqrt (∑ i : V, (y i) ^ 2)
    set nv := Real.sqrt A0
    set nw := Real.sqrt (∑ j : V, (w j) ^ 2)
    have hcs_vy : ∑ j : V, v j * y j ≤ nv * ny := cs_l2 v y
    have hnv_gt : ny + (b * d + 3 * E) / ny < nv := by
      have hlt : ny ^ 2 + b * d + 3 * E < nv * ny := by
        rw [show ny ^ 2 = ∑ i : V, (y i) ^ 2 from Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        linarith [h1_id, hD_neg, hK_nn, hcs_vy]
      have : (ny + (b * d + 3 * E) / ny) * ny = ny ^ 2 + b * d + 3 * E := by
        have hny_ne : ny ≠ 0 := hy_norm_pos.ne'; field_simp [hny_ne]; ring
      nlinarith only [hlt, this, hy_norm_pos]
    have hnw_le : nw ≤ ny + 3 * G0 / (2 * ny) := by
      have hsq : nw ^ 2 ≤ (ny + 3 * G0 / (2 * ny)) ^ 2 := by
        rw [show nw ^ 2 = ∑ j : V, (w j) ^ 2 from Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            hw_sq_sum]
        have hny_ne : ny ≠ 0 := hy_norm_pos.ne'
        have hsq_r : (ny + 3 * G0 / (2 * ny)) ^ 2 = ny ^ 2 + 3 * G0 + (3 * G0 / (2 * ny)) ^ 2 := by
          field_simp [hny_ne]; ring
        rw [hsq_r, show ny ^ 2 = ∑ i : V, (y i) ^ 2 from Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        linarith only [sq_nonneg (3 * G0 / (2 * ny))]
      have hnw_nn : 0 ≤ nw := Real.sqrt_nonneg _
      have hrhs_nn : 0 ≤ ny + 3 * G0 / (2 * ny) :=
        add_nonneg hy_norm_pos.le (div_nonneg (by linarith only [hG0_nn]) (by linarith only [hy_norm_pos]))
      nlinarith only [hsq, hnw_nn, hrhs_nn]
    have hbd_ge : d * ny ≤ b * d := by
      have hG_nn : 0 ≤ G := Finset.sum_nonneg fun i _ =>
        mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
      have hny_lt_b : ny < b := by
        have h1 : ny ^ 2 < b ^ 2 := by
          rw [show ny ^ 2 = ∑ i : V, (y i) ^ 2 from Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          linarith only [hD_neg, hG_nn]
        nlinarith only [h1, hy_norm_pos, hb_pos]
      nlinarith only [hny_lt_b, hd_nn]
    have hnv_gt_w : nw + d < nv := by
      have h1 : 3 * G0 / (2 * ny) ≤ 3 * E / ny := by
        rw [div_le_div_iff₀ (by linarith only [hy_norm_pos]) hy_norm_pos]
        nlinarith only [hG0_le_E, hG0_nn, hy_norm_pos]
      have h2' : d ≤ b * d / ny := by
        rw [le_div_iff₀ hy_norm_pos]; exact hbd_ge
      have hsp : (b * d + 3 * E) / ny = b * d / ny + 3 * E / ny := add_div _ _ _
      linarith only [hnv_gt, hnw_le, h1, h2', hsp]
    -- Reverse triangle inequality: `nv - nw ≤ ‖v - w‖` and `nv - ny ≤ ‖v - y‖`.
    have hvw_lb : nv - nw ≤ Real.sqrt (∑ j : V, (v j - w j) ^ 2) := rev_triangle_l2 v w
    have hvy_lb : nv - ny ≤ Real.sqrt (∑ j : V, (v j - y j) ^ 2) := rev_triangle_l2 v y
    have hsq1 : d ^ 2 < ∑ j : V, (v j - w j) ^ 2 := by
      have hnn := Finset.sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (v j - w j)
      have hlt' : d < Real.sqrt (∑ j : V, (v j - w j) ^ 2) := by linarith only [hnv_gt_w, hvw_lb]
      have := Real.sq_sqrt hnn
      nlinarith only [hlt', this, hd_nn]
    have hsq2 : d ^ 2 < ∑ j : V, (v j - y j) ^ 2 := by
      have hnn := Finset.sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (v j - y j)
      have hnv_gt_y : ny + d < nv := by
        have h1 : d ≤ b * d / ny := by rw [le_div_iff₀ hy_norm_pos]; exact hbd_ge
        have h2 : 0 ≤ 3 * E / ny := div_nonneg (by linarith only [hE_nn]) hy_norm_pos.le
        have hsp : (b * d + 3 * E) / ny = b * d / ny + 3 * E / ny := add_div _ _ _
        linarith only [hnv_gt, h1, h2, hsp]
      have hlt' : d < Real.sqrt (∑ j : V, (v j - y j) ^ 2) := by linarith only [hnv_gt_y, hvy_lb]
      have := Real.sq_sqrt hnn
      nlinarith only [hlt', this, hd_nn]
    linarith [h3, hD_neg, hsq1, hsq2, hG0_le_E, hE_nn, hK_nn]
  -- Case 2: `a = b - 1 > 0` (`b > 1`).
  push Not at hd_nn
  set a : ℝ := b - 1
  have ha_pos : 0 < a := by dsimp only [a, d] at *; linarith
  -- `(5)`: `v_i < 1 - b / 3`, hence `A0 < 1 - b / 3` and `b < 3`.
  have hv_lt : ∀ i : V, v i < 1 - b / 3 := fun i => by
    have hsub_in : S i ⊆ D.inn i := fun u hu => by
      have := (Finset.mem_filter.mp hu).2; exact (mem_inn D).mpr (this ▸ hσ_mem' u)
    have hv_le_in : v i ≤ D.inSum x i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun _ _ _ => hx_nn _
    have hd1 : Disjoint (D.out i) (D.out (σ i)) := hσ_disj i
    have hsub_disj : D.out i ∪ D.out (σ i) ⊆ univ \ D.inn i := fun u hu => by
      refine Finset.mem_sdiff.mpr ⟨mem_univ u, fun h => ?_⟩
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact D.oriented i u h1 ((mem_inn D).mp h)
      · exact qfree_no_triangle hQF le_rfl (hσ_mem' i) h2 ((mem_inn D).mp h)
    have hsum_out : D.outSum x i + D.outSum x (σ i) ≤ 1 - D.inSum x i := by
      have hle_s := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub_disj fun _ _ _ => hx_nn _
      rw [Finset.sum_union hd1] at hle_s
      have hun : ∑ u ∈ univ \ D.inn i, x u = 1 - D.inSum x i := by
        have hsp := Finset.sum_union (s₁ := univ \ D.inn i) (s₂ := D.inn i) (f := x)
          (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
        rw [Finset.sdiff_union_of_subset (Finset.subset_univ _), hx_sum] at hsp
        unfold OrientedDigraph.inSum; linarith only [hsp]
      unfold OrientedDigraph.outSum; linarith only [hle_s, hun]
    have hr_le : ∀ u : V, b ≤ 3 * D.outSum x u + y u := fun u => by
      have := hr_eq u; norm_num at this; linarith only [this, hs_nn u]
    have hr1 : b ≤ 3 * D.outSum x i + y i := hr_le i
    have hr2 : b ≤ 3 * D.outSum x (σ i) + y (σ i) := hr_le (σ i)
    have hy_pair : y i + y (σ i) ≤ ∑ u : V, y u := by
      have hne : i ≠ σ i := fun h => by
        have hm := hσ_mem' i; rw [← h] at hm; exact D.loopless i hm
      calc y i + y (σ i) = ∑ u ∈ ({i, σ i} : Finset V), y u := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ u : V, y u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hy_nn _
    linarith [hy_sum_lt]
  have hA0_lt : A0 < 1 - b / 3 := by
    calc A0 = ∑ j : V, v j * v j := Finset.sum_congr rfl fun _ _ => sq _
      _ < ∑ j : V, v j * (1 - b / 3) := by
          obtain ⟨j0, hj0_pos⟩ : ∃ j0 : V, 0 < v j0 := by
            by_contra hall; push Not at hall
            linarith [hv_sum, Finset.sum_nonpos fun j (_ : j ∈ univ) => hall j]
          exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hv_lt j).le (hv_nn j))
            ⟨j0, mem_univ j0, mul_lt_mul_of_pos_left (hv_lt j0) hj0_pos⟩
      _ = 1 - b / 3 := by rw [← Finset.sum_mul, hv_sum, one_mul]
  -- Score test at `x, v` yields contradiction via extracted `local_sinks_case2_contradiction`!
  have hr_le : ∀ u : V, b ≤ r u := fun u => by
    have := hr_eq u; norm_num at this; dsimp only [r]; linarith only [this, hs_nn u]
  have hxr : b ≤ 3 * (∑ i : V, x i * D.outSum x i) + ∑ i : V, x i * y i := by
    have h1 : b ≤ ∑ i : V, x i * r i := by
      calc b = ∑ i : V, x i * b := by rw [← Finset.sum_mul, hx_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr_le i) (hx_nn i)
    have hxr_eq : ∑ i : V, x i * r i = 3 * (∑ i : V, x i * D.outSum x i) + ∑ i : V, x i * y i := by
      rw [Finset.sum_congr rfl fun i _ => show x i * r i = 3 * (x i * D.outSum x i) + x i * y i by dsimp only [r]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hxr_eq] at h1; exact h1
  have hvr : b ≤ 3 * (G - E) + ∑ j : V, v j * y j := by
    have h1 : b ≤ ∑ j : V, v j * r j := by
      calc b = ∑ j : V, v j * b := by rw [← Finset.sum_mul, hv_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr_le j) (hv_nn j)
    have hvr_eq : ∑ j : V, v j * r j = 3 * (G - E) + ∑ j : V, v j * y j := by
      rw [Finset.sum_congr rfl fun j _ => show v j * r j = 3 * (v j * D.outSum x j) + v j * y j by dsimp only [r]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hG_sub_E]
    rw [hvr_eq] at h1; exact h1
  have h2xA : 2 * ∑ i : V, x i * D.outSum x i = 1 - (∑ i : V, (x i) ^ 2) - G := by
    have hgq := D.gapQuad_eq_sq_sub x; rw [hx_sum] at hgq; dsimp only [G]
    linarith only [hgq]
  have hda_sq : d ^ 2 = a ^ 2 := by dsimp only [a, d]; ring
  have h3a : (∑ j : V, (v j - w j) ^ 2) + 2 * (∑ j : V, (v j - y j) ^ 2) +
      6 * E - 3 * G0 + 4 * K ≤ 3 * (Dval + a ^ 2) := by rwa [hda_sq] at h3
  exact local_sinks_case2_contradiction D rfl hA0_lt rfl hD_neg
    hE_nn hK_nn hG0_le_E h2xA hxr hvr h3a h4 rfl ha_pos

/-- **Turn 20 Theorem 1 Corollary:** Every minimum-order failure of `SatisfiesThreshold 3`
has a sinkless nonempty out-neighborhood! -/
theorem min_threshold_failure_has_sinkless_out_q3 {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : OrientedDigraph V) (hQF : D.QFree 3)
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ univ → SatisfiesThreshold 3 (D.induced S))
    (hfail : ¬ SatisfiesThreshold 3 D) :
    ∃ i : V, (D.out i).Nonempty ∧ ∀ z ∈ D.out i, (D.out z ∩ D.out i).Nonempty := by
  by_contra hall; push Not at hall
  have hex : ∀ i : V, (D.out i).Nonempty → ∃ z ∈ D.out i, D.out z ∩ D.out i = ∅ := fun i hi => by
    obtain ⟨z, hz, hemp⟩ := hall i hi
    exact ⟨z, hz, hemp⟩
  let σ : V → V := fun i =>
    if hi : (D.out i).Nonempty then Classical.choose (hex i hi) else i
  have hσ_mem : ∀ i, (D.out i).Nonempty → σ i ∈ D.out i := fun i hi => by
    dsimp only [σ]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hex i hi)).1
  have hσ_sink : ∀ i, (D.out i).Nonempty → D.out (σ i) ∩ D.out i = ∅ := fun i hi => by
    dsimp only [σ]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hex i hi)).2
  have hσ_held : ∀ i, D.out i = ∅ → σ i = i := fun i hi => by
    dsimp only [σ]; rw [dite_eq_right (by simp [hi])]
  have hfib : ∀ j : V, ∀ S : Finset V, S.Nonempty → S ⊆ univ.filter (fun i => σ i = j) →
      SatisfiesThreshold 3 (D.induced S) := fun j S hSne hsub => by
    by_cases hfull : S = univ
    · exfalso
      have hj_in : j ∈ univ.filter (fun i => σ i = j) := hsub (hfull ▸ mem_univ j)
      have hσj : σ j = j := (Finset.mem_filter.mp hj_in).2
      by_cases hj_nh : (D.out j).Nonempty
      · have hm := hσ_mem j hj_nh; rw [hσj] at hm; exact D.loopless j hm
      · -- `j` is an actual sink, contradicting `hfail`!
        rw [Finset.not_nonempty_iff_eq_empty] at hj_nh
        apply hfail; intro x hx b hb
        unfold OrientedDigraph.thresholdV
        have h1 : b ^ 2 ≤ (max 0 (b - 3 * D.outSum x j)) ^ 2 := by
          simp [OrientedDigraph.outSum, hj_nh, max_eq_right hb]
        have h2 : (max 0 (b - 3 * D.outSum x j)) ^ 2 ≤ ∑ i : V, (max 0 (b - 3 * D.outSum x i)) ^ 2 :=
          Finset.single_le_sum (f := fun i => (max 0 (b - 3 * D.outSum x i)) ^ 2)
            (fun _ _ => sq_nonneg _) (mem_univ j)
        have h3 : 0 ≤ ((3 : ℝ) / ((3 : ℝ) - 2)) * D.gapQuad x :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _))
        linarith
    · exact hproper S hSne hfull
  exact hfail (threshold_of_local_sinks_in_threshold_fibers_q3 D hQF σ hσ_mem hσ_sink hσ_held hfib)

/-! ### 2. Turn 20 Theorem 2 (`§3 (10)–(11)`): Universal Distribution Obstruction -/

/-- **Turn 20 Theorem 2 (`dag_turn20_trackA.md`, eqs. `(10)–(11)`):**
No normalized violating threshold point `x` (`∑ x = 1, b > 0, ∑ y < b, V < b²`) can admit
a distribution `u ≥ 0` with `∑ u = 1`, `∑ u² ≤ ∑ x²`, `u_i ≤ 1 - x_i`, and
`(q - 2) * ∑ u_i * outSum x i ≤ gapQuad x`! -/
private lemma dist_obs_case2_contradiction {V : Type*} [Fintype V]
    {qr h b a qEK : ℝ} {x y u : V → ℝ}
    (hq3 : 3 ≤ qr) (hh_def : h = qr - 2) (ha_def : a = b - 1) (ha_pos : 0 < a)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : V, x i = 1)
    (hy_nn : ∀ i, 0 ≤ y i) (hy_sum_lt : ∑ i : V, y i < b)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_norm : ∑ i : V, (u i) ^ 2 ≤ ∑ i : V, (x i) ^ 2)
    (hu_cap : ∀ i, u i ≤ 1 - x i) (hqEK_nn : 0 ≤ qEK)
    (hnorm_lt : (∑ i : V, (x i - y i) ^ 2) + (qr - 1) * (∑ i : V, (u i - y i) ^ 2) < qr * a ^ 2)
    (hqa_le : qr * a ≤ 2 * (∑ i : V, x i * (y i - x i)) + h * (∑ i : V, u i * (y i - u i)))
    (h2_id : -qr * a ≥ qr * (∑ i : V, (x i) ^ 2) - 2 * (∑ i : V, x i * y i) - h * (∑ i : V, u i * y i) + qEK) :
    False := by
  have hh_pos : 0 < h := by linarith only [hq3, hh_def]
  have hq_pos : 0 < qr := by linarith only [hq3]
  have hq1_pos : 0 < qr - 1 := by linarith only [hq3]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => 2 * x i) (fun i => y i - x i)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => h * u i / Real.sqrt (qr - 1)) (fun i => Real.sqrt (qr - 1) * (y i - u i))
  have hs_sq : (Real.sqrt (qr - 1)) ^ 2 = qr - 1 := Real.sq_sqrt hq1_pos.le
  have hc1 : ∑ i : V, (2 * x i) ^ 2 = 4 * ∑ i : V, (x i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hc2 : ∑ i : V, (h * u i / Real.sqrt (qr - 1)) ^ 2 =
      (h ^ 2 / (qr - 1)) * ∑ i : V, (u i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [div_pow, hs_sq]; ring
  have hw2 : ∑ i : V, (Real.sqrt (qr - 1) * (y i - u i)) ^ 2 =
      (qr - 1) * ∑ i : V, (y i - u i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [mul_pow, hs_sq]
  have hd1 : ∑ i : V, 2 * x i * (y i - x i) = 2 * ∑ i : V, x i * (y i - x i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hd2 : ∑ i : V, (h * u i / Real.sqrt (qr - 1)) * (Real.sqrt (qr - 1) * (y i - u i)) =
      h * ∑ i : V, u i * (y i - u i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    have hs_ne : Real.sqrt (qr - 1) ≠ 0 := (Real.sqrt_pos.mpr hq1_pos).ne'
    field_simp [hs_ne]
  rw [hc1, hd1] at h1; rw [hc2, hw2, hd2] at h2
  set X1 := 2 * ∑ i : V, x i * (y i - x i)
  set X2 := h * ∑ i : V, u i * (y i - u i)
  set N1 := ∑ i : V, (y i - x i) ^ 2
  set N2 := (qr - 1) * ∑ i : V, (y i - u i) ^ 2
  set C1 := 4 * ∑ i : V, (x i) ^ 2
  set C2 := (h ^ 2 / (qr - 1)) * ∑ i : V, (u i) ^ 2
  have hC1_nn : 0 ≤ C1 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hC2_nn : 0 ≤ C2 := mul_nonneg (div_nonneg (sq_nonneg _) hq1_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hN1_nn : 0 ≤ N1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN2_nn : 0 ≤ N2 := mul_nonneg hq1_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmix : 2 * X1 * X2 ≤ C1 * N2 + C2 * N1 := by
    have hprod : (X1 * X2) ^ 2 ≤ (C1 * N2) * (C2 * N1) := by
      rw [show (X1 * X2) ^ 2 = X1 ^ 2 * X2 ^ 2 by ring]
      calc X1 ^ 2 * X2 ^ 2 ≤ (C1 * N1) * (C2 * N2) :=
            mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hC1_nn hN1_nn)
        _ = (C1 * N2) * (C2 * N1) := by ring
    have hmnn := mul_nonneg (Real.sqrt_nonneg (C1 * N2)) (Real.sqrt_nonneg (C2 * N1))
    have hsq1 := Real.sq_sqrt (mul_nonneg hC1_nn hN2_nn)
    have hsq2 := Real.sq_sqrt (mul_nonneg hC2_nn hN1_nn)
    nlinarith only [hprod, hsq1, hsq2, sq_nonneg (Real.sqrt (C1 * N2) - Real.sqrt (C2 * N1)), hmnn]
  have hsq_sum : (X1 + X2) ^ 2 ≤ (C1 + C2) * (N1 + N2) := by nlinarith only [h1, h2, hmix]
  have hC_le : C1 + C2 ≤ (qr ^ 2 / (qr - 1)) * ∑ i : V, (x i) ^ 2 := by
    dsimp only [C1, C2]
    have hid : 4 + h ^ 2 / (qr - 1) = qr ^ 2 / (qr - 1) := by
      rw [hh_def]; field_simp [hq1_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hu_norm (div_nonneg (sq_nonneg h) hq1_pos.le)
    have hdist := congrArg (· * ∑ i : V, (x i) ^ 2) hid
    linarith only [hmul, hdist]
  have hN_lt : N1 + N2 < qr * a ^ 2 := by
    have e1 : N1 = ∑ i : V, (x i - y i) ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
    have e2 : N2 = (qr - 1) * ∑ i : V, (u i - y i) ^ 2 :=
      congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    rw [e1, e2]; exact hnorm_lt
  have hC_pos : 0 < (qr ^ 2 / (qr - 1)) * ∑ i : V, (x i) ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : ∑ i : V, (x i) ^ 2 = 0 := by
      have hs_nn : 0 ≤ ∑ i : V, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
      have hpos_q : 0 < qr ^ 2 / (qr - 1) := div_pos (sq_pos_of_pos hq_pos) hq1_pos
      nlinarith only [hle, hpos_q, hs_nn]
    have hxz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp hx0
    have : ∑ i : V, x i = 0 := Finset.sum_eq_zero fun i _ => sq_eq_zero_iff.mp (hxz i (mem_univ i))
    linarith only [hx_sum, this]
  have hlt_all : (qr * a) ^ 2 < (qr ^ 2 / (qr - 1)) * (∑ i : V, (x i) ^ 2) * (qr * a ^ 2) := by
    have h1' : (qr * a) ^ 2 ≤ (X1 + X2) ^ 2 := pow_le_pow_left₀ (by positivity) hqa_le 2
    have h2' : (C1 + C2) * (N1 + N2) ≤ (qr ^ 2 / (qr - 1)) * (∑ i : V, (x i) ^ 2) * (N1 + N2) :=
      mul_le_mul_of_nonneg_right hC_le (add_nonneg hN1_nn hN2_nn)
    have h3' : (qr ^ 2 / (qr - 1)) * (∑ i : V, (x i) ^ 2) * (N1 + N2) <
        (qr ^ 2 / (qr - 1)) * (∑ i : V, (x i) ^ 2) * (qr * a ^ 2) :=
      mul_lt_mul_of_pos_left hN_lt hC_pos
    linarith only [h1', hsq_sum, h2', h3']
  have hcancel : 1 < qr / (qr - 1) * ∑ i : V, (x i) ^ 2 := by
    have ha2_pos : 0 < qr ^ 2 * a ^ 2 := by positivity
    have hrew : (qr ^ 2 * a ^ 2) * 1 <
        (qr ^ 2 * a ^ 2) * (qr / (qr - 1) * ∑ i : V, (x i) ^ 2) := by
      have hl : (qr ^ 2 * a ^ 2) * 1 = (qr * a) ^ 2 := by ring
      have hr : (qr ^ 2 * a ^ 2) * (qr / (qr - 1) * ∑ i : V, (x i) ^ 2) =
          (qr ^ 2 / (qr - 1)) * (∑ i : V, (x i) ^ 2) * (qr * a ^ 2) := by
        field_simp [hq1_pos.ne']
      rw [hl, hr]; exact hlt_all
    exact lt_of_mul_lt_mul_left hrew ha2_pos.le
  have hx2_gt : (qr - 1) / qr < ∑ i : V, (x i) ^ 2 := by
    rw [div_lt_iff₀ hq_pos]
    have hmul := mul_lt_mul_of_pos_left hcancel hq1_pos
    have hsimp : (qr - 1) * (qr / (qr - 1) * ∑ i : V, (x i) ^ 2) = qr * ∑ i : V, (x i) ^ 2 := by
      field_simp [hq1_pos.ne']
    linarith only [hmul, hsimp]
  have hcap_pt : ∀ i : V, 2 * x i + h * u i ≤ max 2 h := fun i => by
    have h1 := hu_cap i
    by_cases h2 : h ≤ 2
    · rw [max_eq_left h2]
      have hm : h * u i ≤ 2 * u i := mul_le_mul_of_nonneg_right h2 (hu_nn i)
      linarith only [h1, hm]
    · rw [max_eq_right (le_of_not_ge h2)]
      have hh2 : 2 ≤ h := le_of_not_ge h2
      have hm : 2 * x i ≤ h * x i := mul_le_mul_of_nonneg_right hh2 (hx_nn i)
      have hsu : h * (x i + u i) ≤ h * 1 := mul_le_mul_of_nonneg_left (by linarith only [h1]) hh_pos.le
      linarith only [hm, hsu]
  have hdot_le : 2 * (∑ i : V, x i * y i) + h * (∑ i : V, u i * y i) ≤ max 2 h * b := by
    calc 2 * (∑ i : V, x i * y i) + h * (∑ i : V, u i * y i)
        = ∑ i : V, (2 * x i + h * u i) * y i := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ ∑ i : V, max 2 h * y i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcap_pt i) (hy_nn i)
      _ = max 2 h * ∑ i : V, y i := (Finset.mul_sum _ _ _).symm
      _ ≤ max 2 h * b := mul_le_mul_of_nonneg_left hy_sum_lt.le (by positivity)
  have hfinal_lt : (qr - max 2 h) * b < 1 := by
    have h1' : qr * (1 - ∑ i : V, (x i) ^ 2) < 1 := by
      have hm := mul_lt_mul_of_pos_left hx2_gt hq_pos
      have hs : qr * ((qr - 1) / qr) = qr - 1 := by field_simp [hq_pos.ne']
      linarith only [hm, hs]
    have hqa_eq : qr * a = qr * b - qr := by rw [ha_def]; ring
    linarith only [h2_id, hdot_le, hqEK_nn, h1', hqa_eq]
  have hb_gt1 : 1 < b := by linarith only [ha_def, ha_pos]
  have hcoeff_ge1 : 1 ≤ qr - max 2 h := by
    by_cases h2 : h ≤ 2
    · rw [max_eq_left h2]; linarith only [hq3]
    · rw [max_eq_right (le_of_not_ge h2)]; linarith only [hh_def]
  nlinarith only [hfinal_lt, hb_gt1, hcoeff_ge1]

theorem distribution_obstruction_threshold {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x y s u : V → ℝ} {b : ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : V, x i = 1) (hb_pos : 0 < b)
    (hy_nn : ∀ i, 0 ≤ y i) (hs_nn : ∀ i, 0 ≤ s i)
    (hr_eq : ∀ i, (q : ℝ) * D.outSum x i + y i = b + s i)
    (hy_sum_lt : ∑ i : V, y i < b)
    (hD_neg : ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x + ∑ i : V, (y i) ^ 2 - b ^ 2 < 0)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i : V, u i = 1)
    (hu_norm : ∑ i : V, (u i) ^ 2 ≤ ∑ i : V, (x i) ^ 2)
    (hu_cap : ∀ i, u i ≤ 1 - x i)
    (hu_gap : ((q : ℝ) - 2) * ∑ i : V, u i * D.outSum x i ≤ D.gapQuad x) :
    False := by
  set h : ℝ := (q : ℝ) - 2
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set G := D.gapQuad x
  set E := G - h * ∑ i : V, u i * D.outSum x i
  set K := h * ∑ i : V, u i * s i
  set d := 1 - b
  set Dval := ((q : ℝ) / h) * G + ∑ i : V, (y i) ^ 2 - b ^ 2
  have hE_nn : 0 ≤ E := by linarith
  have hK_nn : 0 ≤ K := mul_nonneg hh_pos.le (Finset.sum_nonneg fun i _ => mul_nonneg (hu_nn i) (hs_nn i))
  have h1_id : Dval = b * d + (∑ i : V, (y i) ^ 2) - (∑ i : V, u i * y i) + ((q : ℝ) * E + K) / h := by
    have hu_r : h * ∑ i : V, u i * (q * D.outSum x i + y i) = h * b + K := by
      have hpt : ∀ i : V, u i * ((q : ℝ) * D.outSum x i + y i) = u i * b + u i * s i := fun i => by
        rw [hr_eq i]; ring
      calc h * ∑ i : V, u i * ((q : ℝ) * D.outSum x i + y i)
          = h * ∑ i : V, (u i * b + u i * s i) := by rw [Finset.sum_congr rfl fun i _ => hpt i]
        _ = h * (∑ i : V, u i * b + ∑ i : V, u i * s i) := by rw [Finset.sum_add_distrib]
        _ = h * ((∑ i : V, u i) * b + ∑ i : V, u i * s i) := by rw [← Finset.sum_mul]
        _ = h * b + K := by rw [hu_sum, one_mul, mul_add]
    have hsplit : h * ∑ i : V, u i * ((q : ℝ) * D.outSum x i + y i) =
        h * (q : ℝ) * ∑ i : V, u i * D.outSum x i + h * ∑ i : V, u i * y i := by
      have hpt : ∀ i : V, u i * ((q : ℝ) * D.outSum x i + y i) =
          (q : ℝ) * (u i * D.outSum x i) + u i * y i := fun _ => by ring
      calc h * ∑ i : V, u i * ((q : ℝ) * D.outSum x i + y i)
          = h * ∑ i : V, ((q : ℝ) * (u i * D.outSum x i) + u i * y i) := by rw [Finset.sum_congr rfl fun i _ => hpt i]
        _ = h * ((q : ℝ) * ∑ i : V, u i * D.outSum x i + ∑ i : V, u i * y i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = _ := by ring
    have hdiv_eq : ∑ i : V, u i * y i = b + K / h - (q : ℝ) * ∑ i : V, u i * D.outSum x i := by
      have hlin : h * ∑ i : V, u i * y i = h * b + K - h * (q : ℝ) * ∑ i : V, u i * D.outSum x i := by
        linarith only [hu_r, hsplit]
      have h1 : h * ∑ i : V, u i * y i = h * (b + K / h - (q : ℝ) * ∑ i : V, u i * D.outSum x i) := by
        rw [hlin]; field_simp [hh_pos.ne']
      exact mul_left_cancel₀ hh_pos.ne' h1
    have hGE : ((q : ℝ) / h) * G = ((q : ℝ) * E) / h + (q : ℝ) * ∑ i : V, u i * D.outSum x i := by
      dsimp only [E]; field_simp [hh_pos.ne']; ring
    have hdiv : ((q : ℝ) * E + K) / h = (q : ℝ) * E / h + K / h := add_div _ _ _
    dsimp only [Dval, d]; linarith only [hdiv_eq, hGE, hdiv]
  have h2_id : (q : ℝ) * d ≥ (q : ℝ) * (∑ i : V, (x i) ^ 2) -
      2 * (∑ i : V, x i * y i) - h * (∑ i : V, u i * y i) + (q : ℝ) * E + K := by
    have h2xA : 2 * ∑ i : V, x i * D.outSum x i = 1 - (∑ i : V, (x i) ^ 2) - G := by
      have hgq := D.gapQuad_eq_sq_sub x; rw [hx_sum] at hgq; dsimp only [G]
      linarith only [hgq]
    have hxr : b ≤ ∑ i : V, x i * ((q : ℝ) * D.outSum x i + y i) := by
      calc b = ∑ i : V, x i * b := by rw [← Finset.sum_mul, hx_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [hr_eq i, hs_nn i]) (hx_nn i)
    have hxr_sp : ∑ i : V, x i * ((q : ℝ) * D.outSum x i + y i) =
        (q : ℝ) * ∑ i : V, x i * D.outSum x i + ∑ i : V, x i * y i := by
      have hpt : ∀ i : V, x i * ((q : ℝ) * D.outSum x i + y i) =
          (q : ℝ) * (x i * D.outSum x i) + x i * y i := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hu_r : h * (∑ i : V, u i * y i) = h * b + K - h * (q : ℝ) * ∑ i : V, u i * D.outSum x i := by
      have h1 : h * ∑ i : V, u i * ((q : ℝ) * D.outSum x i + y i) = h * b + K := by
        have hpt : ∀ i : V, u i * ((q : ℝ) * D.outSum x i + y i) = u i * b + u i * s i := fun i => by
          rw [hr_eq i]; ring
        calc h * ∑ i : V, u i * ((q : ℝ) * D.outSum x i + y i)
            = h * ∑ i : V, (u i * b + u i * s i) := by rw [Finset.sum_congr rfl fun i _ => hpt i]
          _ = h * ((∑ i : V, u i) * b + ∑ i : V, u i * s i) := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = h * b + K := by rw [hu_sum, one_mul, mul_add]
      have hsp : h * ∑ i : V, u i * ((q : ℝ) * D.outSum x i + y i) =
          h * (q : ℝ) * ∑ i : V, u i * D.outSum x i + h * ∑ i : V, u i * y i := by
        have hpt : ∀ i : V, u i * ((q : ℝ) * D.outSum x i + y i) =
            (q : ℝ) * (u i * D.outSum x i) + u i * y i := fun _ => by ring
        calc h * ∑ i : V, u i * ((q : ℝ) * D.outSum x i + y i)
            = h * ∑ i : V, ((q : ℝ) * (u i * D.outSum x i) + u i * y i) := by rw [Finset.sum_congr rfl fun i _ => hpt i]
          _ = h * ((q : ℝ) * ∑ i : V, u i * D.outSum x i + ∑ i : V, u i * y i) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = _ := by ring
      linarith only [h1, hsp]
    have hq_2xA : 2 * (q : ℝ) * ∑ i : V, x i * D.outSum x i =
        (q : ℝ) - (q : ℝ) * (∑ i : V, (x i) ^ 2) - (q : ℝ) * G := by
      have := congrArg ((q : ℝ) * ·) h2xA
      linarith only [this]
    have hq_E : (q : ℝ) * E = (q : ℝ) * G - h * (q : ℝ) * ∑ i : V, u i * D.outSum x i := by
      dsimp only [E]; ring
    have hbd_mul : 2 * b = 2 - 2 * d := by dsimp only [d]; ring
    have hqb : (q : ℝ) * b = (q : ℝ) - (q : ℝ) * d := by dsimp only [d]; ring
    have hb_mul : h * b = (q : ℝ) * b - 2 * b := by dsimp only [h]; ring
    linarith only [hxr, hxr_sp, hq_2xA, hu_r, hq_E, hbd_mul, hqb, hb_mul]
  -- Equation `(11)`!
  have h11 : (∑ i : V, (x i - y i) ^ 2) + ((q : ℝ) - 1) * (∑ i : V, (u i - y i) ^ 2) +
      ((q : ℝ) - 1) * ((∑ i : V, (x i) ^ 2) - ∑ i : V, (u i) ^ 2) +
      (1 + (q : ℝ) / h) * ((q : ℝ) * E + K) ≤ (q : ℝ) * (Dval + d ^ 2) := by
    have he1 : ∑ i : V, (x i - y i) ^ 2 =
        (∑ i : V, (x i) ^ 2) - 2 * (∑ i : V, x i * y i) + ∑ i : V, (y i) ^ 2 := by
      have hpt : ∀ i : V, (x i - y i) ^ 2 = (x i) ^ 2 - 2 * (x i * y i) + (y i) ^ 2 := fun _ => by ring
      calc ∑ i : V, (x i - y i) ^ 2
          = ∑ i : V, ((x i) ^ 2 - 2 * (x i * y i) + (y i) ^ 2) := Finset.sum_congr rfl fun i _ => hpt i
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have he2 : ∑ i : V, (u i - y i) ^ 2 =
        (∑ i : V, (u i) ^ 2) - 2 * (∑ i : V, u i * y i) + ∑ i : V, (y i) ^ 2 := by
      have hpt : ∀ i : V, (u i - y i) ^ 2 = (u i) ^ 2 - 2 * (u i * y i) + (y i) ^ 2 := fun _ => by ring
      calc ∑ i : V, (u i - y i) ^ 2
          = ∑ i : V, ((u i) ^ 2 - 2 * (u i * y i) + (y i) ^ 2) := Finset.sum_congr rfl fun i _ => hpt i
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hbd : b * d = d - d ^ 2 := by dsimp only [d]; ring
    have hdiv : (1 + (q : ℝ) / h) * ((q : ℝ) * E + K) =
        ((q : ℝ) * E + K) + (q : ℝ) * (((q : ℝ) * E + K) / h) := by field_simp [hh_pos.ne']
    have hq1 : (q : ℝ) - 1 = h + 1 := by dsimp only [h]; ring
    have hmul_id := congrArg ((q : ℝ) * ·) h1_id
    have hmul_h := congrArg (h * ·) h1_id
    have hsum_coef : (q : ℝ) * Dval = (q : ℝ) * (b * d) + (q : ℝ) * (∑ i : V, (y i) ^ 2) -
        (q : ℝ) * (∑ i : V, u i * y i) + (q : ℝ) * (((q : ℝ) * E + K) / h) := by
      linarith only [hmul_id]
    have hlhs_exp : (∑ i : V, (x i - y i) ^ 2) + ((q : ℝ) - 1) * (∑ i : V, (u i - y i) ^ 2) +
        ((q : ℝ) - 1) * ((∑ i : V, (x i) ^ 2) - ∑ i : V, (u i) ^ 2) +
        (1 + (q : ℝ) / h) * ((q : ℝ) * E + K) =
        (q : ℝ) * (∑ i : V, (x i) ^ 2) - 2 * (∑ i : V, x i * y i) -
        2 * ((q : ℝ) - 1) * (∑ i : V, u i * y i) + (q : ℝ) * (∑ i : V, (y i) ^ 2) +
        ((q : ℝ) * E + K) + (q : ℝ) * (((q : ℝ) * E + K) / h) := by
      rw [he1, he2, hdiv]; ring
    rw [hlhs_exp]
    have hq_d : (q : ℝ) * d = (q : ℝ) * (b * d) + (q : ℝ) * d ^ 2 := by
      linear_combination (q : ℝ) * hbd
    have hcoef_uy : 2 * ((q : ℝ) - 1) = h + (q : ℝ) := by dsimp only [h]; ring
    linear_combination h2_id - hsum_coef + hq_d + hcoef_uy * (∑ i : V, u i * y i)
  have hqEK_nn : 0 ≤ (q : ℝ) * E + K := add_nonneg (mul_nonneg hq_pos.le hE_nn) hK_nn
  -- Case 1: `d ≥ 0` (`b ≤ 1`).
  by_cases hd_nn : 0 ≤ d
  · set nu := Real.sqrt (∑ i : V, (u i) ^ 2)
    set ny := Real.sqrt (∑ i : V, (y i) ^ 2)
    have hcs_uy : ∑ i : V, u i * y i ≤ nu * ny := cs_l2 u y
    have hlt_ny : ny ^ 2 + b * d < nu * ny := by
      rw [show ny ^ 2 = ∑ i : V, (y i) ^ 2 from Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hdiv_nn : 0 ≤ ((q : ℝ) * E + K) / h := div_nonneg hqEK_nn hh_pos.le
      linarith [h1_id, hD_neg, hdiv_nn, hcs_uy]
    have hny_pos : 0 < ny := by
      by_contra hle; push Not at hle
      have hny0 : ny = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      rw [hny0] at hlt_ny; nlinarith [mul_nonneg hb_pos.le hd_nn]
    have hny_lt_b : ny < b := by
      have h1 : ny ^ 2 < b ^ 2 := by
        rw [show ny ^ 2 = ∑ i : V, (y i) ^ 2 from Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hG_nn : 0 ≤ G := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
        nlinarith [hD_neg, div_pos hq_pos hh_pos, hG_nn]
      nlinarith
    have hnu_gt : ny + d < nu := by nlinarith
    have hnx_gt : ny + d < Real.sqrt (∑ i : V, (x i) ^ 2) :=
      lt_of_lt_of_le hnu_gt (Real.sqrt_le_sqrt hu_norm)
    have hrev : ∀ z : V → ℝ, Real.sqrt (∑ i : V, (z i) ^ 2) - ny ≤ Real.sqrt (∑ i : V, (z i - y i) ^ 2) :=
      fun z => rev_triangle_l2 z y
    have hdx : d ^ 2 < ∑ i : V, (x i - y i) ^ 2 := by
      have h1 := hrev x
      have h2 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (x i - y i))
      have hlt : d < Real.sqrt (∑ i : V, (x i - y i) ^ 2) := by linarith only [hnx_gt, h1]
      nlinarith only [hlt, h2, hd_nn]
    have hdu : d ^ 2 < ∑ i : V, (u i - y i) ^ 2 := by
      have h1 := hrev u
      have h2 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (u i - y i))
      have hlt : d < Real.sqrt (∑ i : V, (u i - y i) ^ 2) := by linarith only [hnu_gt, h1]
      nlinarith only [hlt, h2, hd_nn]
    have hdiff_nn : 0 ≤ ((q : ℝ) - 1) * ((∑ i : V, (x i) ^ 2) - ∑ i : V, (u i) ^ 2) :=
      mul_nonneg (by linarith only [hq3]) (by linarith only [hu_norm])
    have hrest_nn : 0 ≤ (1 + (q : ℝ) / h) * ((q : ℝ) * E + K) :=
      mul_nonneg (by positivity) hqEK_nn
    have hqd_lt : (q : ℝ) * d ^ 2 < (∑ i : V, (x i - y i) ^ 2) + ((q : ℝ) - 1) * (∑ i : V, (u i - y i) ^ 2) := by
      have hq1_pos : 0 < (q : ℝ) - 1 := by linarith only [hq3]
      nlinarith only [hdx, hdu, hq1_pos]
    nlinarith only [h11, hD_neg, hqd_lt, hdiff_nn, hrest_nn, hq_pos]
  -- Case 2: `a = b - 1 > 0` (`b > 1`).
  push Not at hd_nn
  set a : ℝ := b - 1
  have ha_pos : 0 < a := by dsimp only [a, d] at *; linarith
  have hnorm_lt : (∑ i : V, (x i - y i) ^ 2) + ((q : ℝ) - 1) * (∑ i : V, (u i - y i) ^ 2) < (q : ℝ) * a ^ 2 := by
    have hdiff_nn : 0 ≤ ((q : ℝ) - 1) * ((∑ i : V, (x i) ^ 2) - ∑ i : V, (u i) ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hrest_nn : 0 ≤ (1 + (q : ℝ) / h) * ((q : ℝ) * E + K) :=
      mul_nonneg (by positivity) hqEK_nn
    have hda : d ^ 2 = a ^ 2 := by dsimp only [a, d]; ring
    nlinarith only [h11, hD_neg, hdiff_nn, hrest_nn, hda, hq_pos]
  have hqa_le : (q : ℝ) * a ≤ 2 * (∑ i : V, x i * (y i - x i)) + h * (∑ i : V, u i * (y i - u i)) := by
    have e1 : ∑ i : V, x i * (y i - x i) = (∑ i : V, x i * y i) - ∑ i : V, (x i) ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, sq]
    have e2 : ∑ i : V, u i * (y i - u i) = (∑ i : V, u i * y i) - ∑ i : V, (u i) ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, sq]
    have hdiff_nn : 0 ≤ h * ((∑ i : V, (x i) ^ 2) - ∑ i : V, (u i) ^ 2) := mul_nonneg hh_pos.le (by linarith)
    have hq_sp : (q : ℝ) * (∑ i : V, (x i) ^ 2) = 2 * (∑ i : V, (x i) ^ 2) + h * (∑ i : V, (x i) ^ 2) := by
      dsimp only [h]; ring
    have had : d = -a := by dsimp only [a, d]; ring
    have hqd : (q : ℝ) * d = -(q : ℝ) * a := by rw [had]; ring
    rw [hqd] at h2_id
    rw [e1, e2]
    have hq_sp' : (q : ℝ) * (∑ i : V, (x i) ^ 2) = 2 * (∑ i : V, (x i) ^ 2) + h * (∑ i : V, (x i) ^ 2) := hq_sp
    have hdiff' : 0 ≤ h * (∑ i : V, (x i) ^ 2) - h * (∑ i : V, (u i) ^ 2) := by
      have : h * (∑ i : V, (x i) ^ 2) - h * (∑ i : V, (u i) ^ 2) = h * ((∑ i : V, (x i) ^ 2) - ∑ i : V, (u i) ^ 2) := by ring
      linarith only [hdiff_nn, this]
    linarith only [h2_id, hqEK_nn, hdiff', hq_sp']
  have h2_id' : -(q : ℝ) * a ≥ (q : ℝ) * (∑ i : V, (x i) ^ 2) - 2 * (∑ i : V, x i * y i) -
      h * (∑ i : V, u i * y i) + ((q : ℝ) * E + K) := by
    have hqd : (q : ℝ) * d = -(q : ℝ) * a := by dsimp only [a, d]; ring
    rw [hqd, add_assoc] at h2_id; exact h2_id
  exact dist_obs_case2_contradiction hq3 rfl rfl ha_pos hx_nn hx_sum hy_nn hy_sum_lt
    hu_nn hu_norm hu_cap hqEK_nn hnorm_lt hqa_le h2_id'

/-! ### 3. Turn 20 Theorem 4 (`§5 (14)–(18)`): Rayleigh-Shifted Reversal & Singular-Value Identity -/

/-- **Turn 20 Theorem 4 (`dag_turn20_trackA.md`, eq. `(15)`):**
Exact Rayleigh-shifted reversal identity at any shifted stationary point. -/
theorem rayleigh_shifted_reversal_identity {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x y s : V → ℝ} {ε : ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hε_lt1 : ε < 1)
    (hstat : ∀ i, D.gapSum x i + ε * x i = ((q : ℝ) - 2) * D.inSum y i)
    (hy_eq : ∀ i, y i = max 0 (1 - (q : ℝ) * D.outSum x i))
    (hs_eq : ∀ i, s i = max 0 ((q : ℝ) * D.outSum x i - 1))
    (hY : ∑ i : V, y i = 1 - ε) :
    let h : ℝ := (q : ℝ) - 2
    let c : ℝ := 1 - ε
    let W : ℝ := ∑ i : V, x i
    let a : V → ℝ := fun i => x i + h * y i
    let B : ℝ := (q : ℝ) * W - 1
    let Drev : OrientedDigraph V :=
      ⟨D.inn, fun i h' => D.loopless i (by simpa using h'),
        fun i j h1 h2 => D.oriented j i (by simpa using h1) (by simpa using h2)⟩
    let Φrev := thresholdV q Drev a B - c * B ^ 2 + ((q : ℝ) / h) * ε * ∑ i : V, (a i) ^ 2
    Φrev = (∑ i : V, (s i) ^ 2) - ∑ i : V, (max 0 (y i - (q : ℝ) * c * x i)) ^ 2 := by
  intro h c W a B Drev Φrev
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hc_pos : 0 < c := by linarith
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by rw [hy_eq i]; exact le_max_left _ _
  have hs_nn : ∀ i, 0 ≤ s i := fun i => by rw [hs_eq i]; exact le_max_left _ _
  have hys_zero : ∀ i, y i * s i = 0 := fun i => by
    rw [hy_eq i, hs_eq i]
    by_cases h1 : (q : ℝ) * D.outSum x i ≤ 1
    · rw [max_eq_left (by linarith : (q : ℝ) * D.outSum x i - 1 ≤ 0), mul_zero]
    · have : 1 - (q : ℝ) * D.outSum x i ≤ 0 := by linarith
      rw [max_eq_left this, zero_mul]
  have hqAx : ∀ i, (q : ℝ) * D.outSum x i = 1 - y i + s i := fun i => by
    rw [hy_eq i, hs_eq i]
    by_cases h1 : (q : ℝ) * D.outSum x i ≤ 1
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  -- `B - q * (Aᵀ a)_i = q * c * x_i - y_i + s_i`!
  have hu_eq : ∀ i, B - (q : ℝ) * Drev.outSum a i = (q : ℝ) * c * x i - y i + s i := fun i => by
    have hout_rev : Drev.outSum a i = D.inSum x i + h * D.inSum y i := by
      unfold OrientedDigraph.outSum OrientedDigraph.inSum; dsimp only [Drev, a]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpart := D.partition_sum x i
    have hs_i := hstat i
    have hq_i := hqAx i
    rw [hout_rev]; dsimp only [B, c, W, h] at *
    have hmul : (q : ℝ) * (x i + D.outSum x i + D.inSum x i + D.gapSum x i) = (q : ℝ) * ∑ j : V, x j :=
      congrArg ((q : ℝ) * ·) hpart
    have hms : (q : ℝ) * (D.gapSum x i + ε * x i) = (q : ℝ) * (((q : ℝ) - 2) * D.inSum y i) :=
      congrArg ((q : ℝ) * ·) hs_i
    have hqcx : (q : ℝ) * (1 - ε) * x i = (q : ℝ) * x i - (q : ℝ) * (ε * x i) := by ring
    linear_combination -hmul + hms + hq_i - hqcx
  -- Gap identity: `F(Drev) = F(D)`!
  have hgap_rev : ∀ i, Drev.gapSet i = D.gapSet i := fun i => by
    ext j; simp only [OrientedDigraph.mem_gapSet, OrientedDigraph.mem_inn, Drev]; tauto
  -- Direct clean computation of `Φrev` via `hF_rev_id`!
  have hF_rev_id : ∀ i, Drev.gapSum a i + ε * a i - h * D.outSum (fun j => (q : ℝ) * c * x j - y j + s j) i =
      -h * (c * s i + D.outSum s i) := fun i => by
    have hg_eq : Drev.gapSum a i = D.gapSum x i + h * D.gapSum y i := by
      unfold OrientedDigraph.gapSum; rw [hgap_rev i]
      dsimp only [a]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hFy : D.gapSum y i = c - y i - D.outSum y i - D.inSum y i := by
      have := D.partition_sum y i; linarith
    have hFx := hstat i
    have hOA : D.outSum (fun j => (q : ℝ) * c * x j - y j + s j) i =
        (q : ℝ) * c * D.outSum x i - D.outSum y i + D.outSum s i := by
      unfold OrientedDigraph.outSum
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hqx := hqAx i
    rw [hg_eq, hFy, hOA]; dsimp only [a, c, h] at *
    have hmul : (q : ℝ) * c * D.outSum x i = c * (1 - y i + s i) := by rw [← hqx]; ring
    have hmul_h : h * ((q : ℝ) * c * D.outSum x i) = h * (c * (1 - y i + s i)) := by rw [hmul]
    linarith only [hFx, hmul_h]
  let u : V → ℝ := fun i => (q : ℝ) * c * x i - y i + s i
  have hclip : ∀ i, (max 0 (u i)) ^ 2 = (u i) ^ 2 - (max 0 (y i - (q : ℝ) * c * x i)) ^ 2 := fun i => by
    dsimp only [u]
    by_cases hsi : s i = 0
    · rw [hsi, add_zero]
      by_cases hpos : 0 ≤ (q : ℝ) * c * x i - y i
      · rw [max_eq_right hpos, max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · have hyi : y i = 0 := by
        have := hys_zero i; exact (mul_eq_zero.mp this).resolve_right hsi
      rw [hyi, sub_zero, zero_sub]
      have h1 : 0 ≤ (q : ℝ) * c * x i + s i :=
        add_nonneg (mul_nonneg (mul_nonneg hq_pos.le hc_pos.le) (hx_nn i)) (hs_nn i)
      have h2 : -((q : ℝ) * c * x i) ≤ 0 := by linarith [mul_nonneg (mul_nonneg hq_pos.le hc_pos.le) (hx_nn i)]
      rw [max_eq_right h1, max_eq_left h2]; ring
  have hsum_u : ∑ i : V, u i = c * B + ∑ i : V, s i := by
    have h1 : ∑ i : V, (q : ℝ) * D.outSum x i = (Fintype.card V : ℝ) - (1 - ε) + ∑ i : V, s i := by
      simp_rw [hqAx, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hY]
    dsimp only [u, B, c, W]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hY]; ring
  have hq_a_cs : (q : ℝ) * ∑ i : V, a i * (c * s i + D.outSum s i) = B * (∑ i : V, s i) - ∑ i : V, (s i) ^ 2 := by
    have h1 : ∑ i : V, a i * D.outSum s i = ∑ j : V, s j * D.inSum a j := D.sum_out_eq_sum_in a s
    have h2 : ∀ j, (q : ℝ) * D.inSum a j = B - (q : ℝ) * c * x j + y j - s j := fun j => by
      have := hu_eq j
      have hout_rev : Drev.outSum a j = D.inSum a j := rfl
      rw [hout_rev] at this; linarith
    calc (q : ℝ) * ∑ i : V, a i * (c * s i + D.outSum s i)
        = (q : ℝ) * c * (∑ i : V, a i * s i) + ∑ j : V, s j * ((q : ℝ) * D.inSum a j) := by
          have h1' : (q : ℝ) * ∑ i : V, a i * (c * s i + D.outSum s i) =
              (q : ℝ) * c * (∑ i : V, a i * s i) + (q : ℝ) * ∑ i : V, a i * D.outSum s i := by
            have hpt : ∀ i : V, a i * (c * s i + D.outSum s i) =
                c * (a i * s i) + a i * D.outSum s i := fun _ => by ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          rw [h1', h1]; congr 1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (q : ℝ) * c * (∑ i : V, (x i + h * y i) * s i) +
            ∑ j : V, s j * (B - (q : ℝ) * c * x j + y j - s j) := by
          congr 1; exact Finset.sum_congr rfl fun j _ => by rw [h2 j]
      _ = B * (∑ j : V, s j) - ∑ j : V, (s j) ^ 2 := by
          have hpt : ∀ j, (q : ℝ) * c * ((x j + h * y j) * s j) +
              s j * (B - (q : ℝ) * c * x j + y j - s j) = B * s j - (s j) ^ 2 := fun j => by
            have h0 := hys_zero j
            have h0' : (q : ℝ) * c * h * (y j * s j) = 0 := by rw [h0, mul_zero]
            have halg : (q : ℝ) * c * ((x j + h * y j) * s j) +
                s j * (B - (q : ℝ) * c * x j + y j - s j) =
                B * s j - (s j) ^ 2 + (q : ℝ) * c * h * (y j * s j) + y j * s j := by ring
            linarith only [halg, h0, h0']
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hpt j,
              Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_a_Au : (∑ i : V, a i * D.outSum u i) = (∑ i : V, u i * Drev.outSum a i) :=
    D.sum_out_eq_sum_in a u
  have hdot_u : (q : ℝ) * ∑ i : V, u i * Drev.outSum a i = B * (∑ i : V, u i) - ∑ i : V, (u i) ^ 2 := by
    rw [Finset.mul_sum]
    have hpt : ∀ i, (q : ℝ) * (u i * Drev.outSum a i) = B * u i - (u i) ^ 2 := fun i => by
      have h1 : (q : ℝ) * Drev.outSum a i = B - u i := by dsimp only [u]; linarith only [hu_eq i]
      calc (q : ℝ) * (u i * Drev.outSum a i)
          = u i * ((q : ℝ) * Drev.outSum a i) := by ring
        _ = u i * (B - u i) := by rw [h1]
        _ = B * u i - (u i) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hord_id : ((q : ℝ) / h) * (Drev.gapQuad a + ε * ∑ i : V, (a i) ^ 2) +
      (∑ i : V, (u i) ^ 2) - c * B ^ 2 = ∑ i : V, (s i) ^ 2 := by
    have hmul : Drev.gapQuad a + ε * ∑ i : V, (a i) ^ 2 =
        h * (∑ i : V, a i * D.outSum u i) - h * (∑ i : V, a i * (c * s i + D.outSum s i)) := by
      unfold OrientedDigraph.gapQuad
      have hsq_sum : ε * ∑ i : V, (a i) ^ 2 = ∑ i : V, ε * (a i) ^ 2 := Finset.mul_sum _ _ _
      rw [hsq_sum, ← Finset.sum_add_distrib]
      have hpt : ∀ i, a i * Drev.gapSum a i + ε * (a i) ^ 2 =
          h * (a i * D.outSum u i - a i * (c * s i + D.outSum s i)) := fun i => by
        have h1 := hF_rev_id i
        have h2 := congrArg (a i * ·) h1
        linarith only [h2]
      calc ∑ i : V, (a i * Drev.gapSum a i + ε * (a i) ^ 2)
          = ∑ i : V, h * (a i * D.outSum u i - a i * (c * s i + D.outSum s i)) :=
            Finset.sum_congr rfl fun i _ => hpt i
        _ = h * ∑ i : V, (a i * D.outSum u i - a i * (c * s i + D.outSum s i)) := (Finset.mul_sum _ _ _).symm
        _ = h * (∑ i : V, a i * D.outSum u i - ∑ i : V, a i * (c * s i + D.outSum s i)) := by
            rw [Finset.sum_sub_distrib]
        _ = _ := by ring
    rw [hmul, hsum_a_Au]
    have hsimp : ((q : ℝ) / h) * (h * (∑ i : V, u i * Drev.outSum a i) -
        h * (∑ i : V, a i * (c * s i + D.outSum s i))) =
        (q : ℝ) * (∑ i : V, u i * Drev.outSum a i) -
        (q : ℝ) * (∑ i : V, a i * (c * s i + D.outSum s i)) := by field_simp
    rw [hsimp, hdot_u, hq_a_cs, hsum_u]; ring
  dsimp only [Φrev]; unfold OrientedDigraph.thresholdV
  have hres_eq : ∑ i : V, (max 0 (B - (q : ℝ) * Drev.outSum a i)) ^ 2 =
      ∑ i : V, (u i) ^ 2 - ∑ i : V, (max 0 (y i - (q : ℝ) * c * x i)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hu_eq i]; exact hclip i
  rw [hres_eq]
  linarith only [hord_id]

/-- **Turn 20 Theorem 4 (`dag_turn20_trackA.md`, eqs. `(16)–(17)`):**
When `s = 0` and `Φ_{Dᵀ}(a; B) ≥ 0`, the pair `(x, y)` and `(x', y')` satisfy the
exact unsigned probability equations `(16)–(17)`. -/
theorem paired_unsigned_equations_of_all_active {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x y : V → ℝ} {ε : ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hε_pos : 0 < ε) (hε_lt1 : ε < 1)
    (hstat : ∀ i, D.gapSum x i + ε * x i = ((q : ℝ) - 2) * D.inSum y i)
    (hy_eq : ∀ i, y i = max 0 (1 - (q : ℝ) * D.outSum x i))
    (hs_zero : ∀ i, max 0 ((q : ℝ) * D.outSum x i - 1) = 0)
    (hY : ∑ i : V, y i = 1 - ε)
    (hB_pos : 0 < (q : ℝ) * (∑ i : V, x i) - 1)
    (hrev_nn :
      let h : ℝ := (q : ℝ) - 2
      let c : ℝ := 1 - ε
      let a : V → ℝ := fun i => x i + h * y i
      let B : ℝ := (q : ℝ) * (∑ i : V, x i) - 1
      let Drev : OrientedDigraph V :=
        ⟨D.inn, fun i h' => D.loopless i (by simpa using h'),
          fun i j h1 h2 => D.oriented j i (by simpa using h1) (by simpa using h2)⟩
      0 ≤ thresholdV q Drev a B - c * B ^ 2 + ((q : ℝ) / h) * ε * ∑ i : V, (a i) ^ 2) :
    let h : ℝ := (q : ℝ) - 2
    let c : ℝ := 1 - ε
    let B : ℝ := (q : ℝ) * (∑ i : V, x i) - 1
    let x' : V → ℝ := fun i => (x i + h * y i) / B
    let y' : V → ℝ := fun i => ((q : ℝ) * c * x i - y i) / B
    let B' : ℝ := (q : ℝ) * (∑ i : V, x' i) - 1
    let p : V → ℝ := fun i => y i / c
    let p' : V → ℝ := fun i => y' i / c
    (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ y' i) ∧
    (∑ i : V, y' i = c) ∧
    B * B' = 1 + (q : ℝ) * h * c ∧
    (∀ i, B * x' i = x i + h * y i) ∧
    (∀ i, B' * x i = x' i + h * y' i) ∧
    (∀ i, (q : ℝ) * x i = p i + B * p' i) ∧
    (∀ i, (q : ℝ) * x' i = p' i + B' * p i) ∧
    (∀ i, D.outSum (fun j => p j + B * p' j) i + c * p i = 1) ∧
    (∀ i, D.inSum (fun j => p' j + B' * p j) i + c * p' i = 1) := by
  intro h c B x' y' B' p p'
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hc_pos : 0 < c := by linarith
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by rw [hy_eq i]; exact le_max_left _ _
  have hrev_id := rayleigh_shifted_reversal_identity hq D hx_nn hε_lt1 hstat hy_eq (fun _ => rfl) hY
  dsimp only at hrev_id
  have hs0_sum : ∑ i : V, (max 0 ((q : ℝ) * D.outSum x i - 1)) ^ 2 = 0 := by
    simp [hs_zero]
  have hmax_zero : ∀ i, max 0 (y i - (q : ℝ) * c * x i) = 0 := fun i => by
    have hsum0 : ∑ j : V, (max 0 (y j - (q : ℝ) * c * x j)) ^ 2 = 0 := by
      have : 0 ≤ ∑ j : V, (max 0 (y j - (q : ℝ) * c * x j)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith [hrev_id, hrev_nn, hs0_sum]
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (mem_univ i))
  have hqcx_ge : ∀ i, y i ≤ (q : ℝ) * c * x i := fun i => by
    have := hmax_zero i; linarith [le_max_right 0 (y i - (q : ℝ) * c * x i)]
  have hBB' : B * B' = 1 + (q : ℝ) * h * c := by
    have hsum_x' : B * ∑ i : V, x' i = (∑ i : V, x i) + h * c := by
      dsimp only [x']; rw [Finset.mul_sum]
      calc ∑ i : V, B * ((x i + h * y i) / B)
          = ∑ i : V, (x i + h * y i) := Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ hB_pos.ne'
        _ = (∑ i : V, x i) + h * c := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hY]
    dsimp only [B', B]
    have hmul : B * ((q : ℝ) * ∑ i : V, x' i - 1) = (q : ℝ) * (B * ∑ i : V, x' i) - B := by ring
    rw [show ((q : ℝ) * ∑ i : V, x i - 1) = B from rfl, hmul, hsum_x']; dsimp only [B]; ring
  have hBx' : ∀ i, B * x' i = x i + h * y i := fun i => mul_div_cancel₀ _ hB_pos.ne'
  have hB'x : ∀ i, B' * x i = x' i + h * y' i := fun i => by
    apply mul_left_cancel₀ hB_pos.ne'
    have h1 : B * (B' * x i) = (1 + (q : ℝ) * h * c) * x i := by rw [← mul_assoc, hBB']
    have h2 : B * (x' i + h * y' i) = (x i + h * y i) + h * ((q : ℝ) * c * x i - y i) := by
      rw [mul_add, hBx' i, mul_left_comm B h (y' i)]
      dsimp only [y']; rw [mul_div_cancel₀ _ hB_pos.ne']
    linarith only [h1, h2]
  have hsum_y' : ∑ i : V, y' i = c := by
    apply mul_left_cancel₀ hB_pos.ne'
    rw [Finset.mul_sum]; dsimp only [y']
    calc ∑ i : V, B * (((q : ℝ) * c * x i - y i) / B)
        = ∑ i : V, ((q : ℝ) * c * x i - y i) := Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ hB_pos.ne'
      _ = (q : ℝ) * c * (∑ i : V, x i) - c := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hY]
      _ = B * c := by dsimp only [B]; ring
  have hqx_pp' : ∀ i, (q : ℝ) * x i = p i + B * p' i := fun i => by
    dsimp only [p, p', y']; rw [mul_div_assoc', mul_div_cancel₀ _ hB_pos.ne']
    field_simp [hc_pos.ne']; ring
  have hqx'_p'p : ∀ i, (q : ℝ) * x' i = p' i + B' * p i := fun i => by
    apply mul_left_cancel₀ (mul_pos hB_pos hc_pos).ne'
    have h1 : B * c * ((q : ℝ) * x' i) = (q : ℝ) * c * (x i + h * y i) := by
      calc B * c * ((q : ℝ) * x' i) = (q : ℝ) * c * (B * x' i) := by ring
        _ = _ := by rw [hBx' i]
    have h2 : B * c * (p' i + B' * p i) = ((q : ℝ) * c * x i - y i) + B * B' * y i := by
      dsimp only [p, p', y']
      have hB_ne : B ≠ 0 := hB_pos.ne'
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp [hB_ne, hc_ne]
    rw [h1, h2, hBB']; ring
  have hA_eq : ∀ i, D.outSum (fun j => p j + B * p' j) i + c * p i = 1 := fun i => by
    have h1 : D.outSum (fun j => p j + B * p' j) i = (q : ℝ) * D.outSum x i := by
      unfold OrientedDigraph.outSum; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (hqx_pp' j).symm
    have h2 : c * p i = y i := mul_div_cancel₀ _ hc_pos.ne'
    have h3 : (q : ℝ) * D.outSum x i + y i = 1 := by
      have hs := hs_zero i
      have hq_le : (q : ℝ) * D.outSum x i ≤ 1 := by linarith [le_max_right 0 ((q : ℝ) * D.outSum x i - 1)]
      rw [hy_eq i, max_eq_right (by linarith)]; ring
    linarith
  have hAT_eq : ∀ i, D.inSum (fun j => p' j + B' * p j) i + c * p' i = 1 := fun i => by
    have h1 : D.inSum (fun j => p' j + B' * p j) i = (q : ℝ) * D.inSum x' i := by
      unfold OrientedDigraph.inSum; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (hqx'_p'p j).symm
    have h2 : c * p' i = y' i := mul_div_cancel₀ _ hc_pos.ne'
    have h3 : B * ((q : ℝ) * D.inSum x' i + y' i) = B := by
      have hsum_in : B * D.inSum x' i = D.inSum x i + h * D.inSum y i := by
        unfold OrientedDigraph.inSum; rw [Finset.mul_sum]
        simp_rw [hBx', Finset.sum_add_distrib, ← Finset.mul_sum]
      have hBy' : B * y' i = (q : ℝ) * c * x i - y i := mul_div_cancel₀ _ hB_pos.ne'
      have hpart := D.partition_sum x i
      have hst := hstat i
      have hq_le : (q : ℝ) * D.outSum x i ≤ 1 := by
        linarith [hs_zero i, le_max_right 0 ((q : ℝ) * D.outSum x i - 1)]
      have hy_val : y i = 1 - (q : ℝ) * D.outSum x i := by
        rw [hy_eq i, max_eq_right (by linarith)]
      have hmul := congrArg ((q : ℝ) * ·) hpart
      have hms := congrArg ((q : ℝ) * ·) hst
      have hqsin := congrArg ((q : ℝ) * ·) hsum_in
      have hqcx : (q : ℝ) * c * x i = (q : ℝ) * x i - (q : ℝ) * (ε * x i) := by
        dsimp only [c]; ring
      dsimp only [B, c, h] at *
      linear_combination hqsin + hBy' + hmul - hms - hy_val + hqcx
    have := mul_left_cancel₀ hB_pos.ne' (by linarith [h3] : B * ((q : ℝ) * D.inSum x' i + y' i) = B * 1)
    linarith
  exact ⟨hy_nn, fun i => div_nonneg (by linarith [hqcx_ge i]) hB_pos.le,
    hsum_y', hBB', hBx', hB'x, hqx_pp', hqx'_p'p, hA_eq, hAT_eq⟩

/-- **Turn 20 Theorem 4 (`dag_turn20_trackA.md`, eq. `(18)`):**
Exact unclipped singular-value matrix identity without any inverse! -/
theorem singular_value_matrix_identity {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) :
    let h : ℝ := (q : ℝ) - 2
    let z_sq : ℝ := ((q : ℝ) / h) * (∑ i : V, (x i) ^ 2) + b ^ 2
    let T_top (i : V) : ℝ :=
      Real.sqrt ((q : ℝ) / h) * x i - (q : ℝ) * Real.sqrt ((q : ℝ) * h) * D.outSum x i +
        Real.sqrt ((q : ℝ) * h) * b
    let T_bot : ℝ := (q : ℝ) * (∑ i : V, x i) - b
    let Vord : ℝ := (∑ i : V, (b - (q : ℝ) * D.outSum x i) ^ 2) + ((q : ℝ) / h) * D.gapQuad x
    (∑ i : V, (T_top i) ^ 2) + T_bot ^ 2 - ((q : ℝ) - 1) ^ 2 * z_sq =
      (q : ℝ) * h * (Vord - b ^ 2) := by
  intro h z_sq T_top T_bot Vord
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsq1 : (Real.sqrt ((q : ℝ) / h)) ^ 2 = (q : ℝ) / h := Real.sq_sqrt (div_nonneg hq_pos.le hh_pos.le)
  have hsq2 : (Real.sqrt ((q : ℝ) * h)) ^ 2 = (q : ℝ) * h := Real.sq_sqrt (mul_nonneg hq_pos.le hh_pos.le)
  have hsq_prod : Real.sqrt ((q : ℝ) / h) * Real.sqrt ((q : ℝ) * h) = (q : ℝ) := by
    rw [← Real.sqrt_mul (div_nonneg hq_pos.le hh_pos.le),
        show (q : ℝ) / h * ((q : ℝ) * h) = (q : ℝ) ^ 2 by field_simp,
        Real.sqrt_sq hq_pos.le]
  have hpt : ∀ i : V, (T_top i) ^ 2 =
      ((q : ℝ) / h) * (x i) ^ 2 +
      (q : ℝ) * h * (b - (q : ℝ) * D.outSum x i) ^ 2 +
      2 * (q : ℝ) * b * x i -
      2 * (q : ℝ) ^ 2 * (x i * D.outSum x i) := fun i => by
    dsimp only [T_top]
    have hrew : Real.sqrt ((q : ℝ) / h) * x i - (q : ℝ) * Real.sqrt ((q : ℝ) * h) * D.outSum x i +
        Real.sqrt ((q : ℝ) * h) * b =
        Real.sqrt ((q : ℝ) / h) * x i + Real.sqrt ((q : ℝ) * h) * (b - (q : ℝ) * D.outSum x i) := by ring
    rw [hrew, add_sq, mul_pow, mul_pow, hsq1, hsq2]
    have hmid : 2 * (Real.sqrt ((q : ℝ) / h) * x i) * (Real.sqrt ((q : ℝ) * h) * (b - (q : ℝ) * D.outSum x i)) =
        2 * (q : ℝ) * x i * (b - (q : ℝ) * D.outSum x i) := by
      calc _ = 2 * (Real.sqrt ((q : ℝ) / h) * Real.sqrt ((q : ℝ) * h)) * x i * (b - (q : ℝ) * D.outSum x i) := by ring
        _ = 2 * (q : ℝ) * x i * (b - (q : ℝ) * D.outSum x i) := by rw [hsq_prod]
    linarith only [hmid]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2xA := D.gapQuad_eq_sq_sub x
  dsimp only [T_bot, z_sq, Vord]
  have hid : (q : ℝ) * h * ((q : ℝ) / h) = (q : ℝ) ^ 2 := by field_simp [hh_pos.ne']
  have hcoef : ((q : ℝ) / h) - ((q : ℝ) - 1) ^ 2 * ((q : ℝ) / h) + (q : ℝ) ^ 2 = 0 := by
    have hne : (q : ℝ) - 2 ≠ 0 := hh_pos.ne'
    dsimp only [h]; field_simp [hne]; ring
  have hbc : 1 - ((q : ℝ) - 1) ^ 2 = -(q : ℝ) * h := by dsimp only [h]; ring
  have hgap_q : (q : ℝ) * h * (((q : ℝ) / h) * D.gapQuad x) =
      (q : ℝ) ^ 2 * ((∑ i : V, x i) ^ 2 - (∑ i : V, (x i) ^ 2) - 2 * ∑ i : V, x i * D.outSum x i) := by
    rw [← mul_assoc, hid, h2xA]
  have hcoeff_x : ((q : ℝ) / h) * (∑ i : V, (x i) ^ 2) - ((q : ℝ) - 1) ^ 2 * (((q : ℝ) / h) * ∑ i : V, (x i) ^ 2) =
      -(q : ℝ) ^ 2 * ∑ i : V, (x i) ^ 2 := by
    linear_combination hcoef * (∑ i : V, (x i) ^ 2)
  have hcoeff_b : b ^ 2 - ((q : ℝ) - 1) ^ 2 * b ^ 2 = -(q : ℝ) * h * b ^ 2 := by
    linear_combination hbc * b ^ 2
  nlinarith only [hgap_q, hcoeff_x, hcoeff_b]

/-! ### 4. Turn 20 Theorem 5 (§6): Cut-Transfer Theorem & `(q + 1)`-Cycle Exit Tails -/

/-- **Turn 20 Theorem 5 (`dag_turn20_trackA.md`, §6):**
Transferring all exterior exits `U = O(L) \ L` to a vertex `k ∈ L` that receives from every
exit tail in `L` and whose gaps in `L` are gaps of every label in `U` cannot increase `thresholdV`! -/
theorem cut_transfer_threshold {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    (L : Finset V) (k : V) (hkL : k ∈ L)
    (hrecv : ∀ v ∈ L, (D.out v ∩ (L.biUnion D.out \ L)).Nonempty → k ∈ D.out v)
    (hgap_inc : ∀ j ∈ L, j ∈ D.gapSet k → ∀ u ∈ L.biUnion D.out \ L, u ∈ D.gapSet j)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (b : ℝ) :
    let U := L.biUnion D.out \ L
    let x' : L → ℝ := fun i => x i.1 + if i.1 = k then ∑ u ∈ U, x u else 0
    thresholdV q (D.induced L) x' b ≤ thresholdV q D x b := by
  intro U x'
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 0 ≤ q)
  have hqh_nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 2) :=
    div_nonneg hq0 (by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith)
  have hx'_nn : ∀ i : L, 0 ≤ x' i := fun i => add_nonneg (hx i.1) (by
    by_cases h : i.1 = k
    · rw [ite_eq_left h]; exact Finset.sum_nonneg fun _ _ => hx _
    · simp [h])
  -- Every vertex `i ∈ L` has at least as much out-mass in `(D[L], x')` as in `(D, x)`.
  have hres_le : ∑ i : L, (max 0 (b - (q : ℝ) * (D.induced L).outSum x' i)) ^ 2 ≤
      ∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2 := by
    have hpt : ∀ i : L, D.outSum x i.1 ≤ (D.induced L).outSum x' i := fun i => by
      have hout_sub : D.out i.1 ⊆ (D.out i.1 ∩ L) ∪ U := fun u hu => by
        by_cases huL : u ∈ L
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huL⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i.1, i.2, hu⟩, huL⟩)
      have h1 : D.outSum x i.1 ≤ (∑ u ∈ D.out i.1 ∩ L, x u) + ∑ u ∈ D.out i.1 ∩ U, x u := by
        unfold OrientedDigraph.outSum
        calc ∑ u ∈ D.out i.1, x u
            ≤ ∑ u ∈ (D.out i.1 ∩ L) ∪ (D.out i.1 ∩ U), x u :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
                rcases Finset.mem_union.mp (hout_sub hu) with h | h
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, (Finset.mem_inter.mp h).2⟩)
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h⟩)) fun _ _ _ => hx _
          _ ≤ _ := by
              rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2)]
      have h2 : (D.induced L).outSum x' i =
          (∑ u ∈ D.out i.1 ∩ L, x u) + if k ∈ D.out i.1 then ∑ u ∈ U, x u else 0 := by
        unfold OrientedDigraph.outSum; dsimp only [x']
        rw [Finset.sum_add_distrib]
        have ha : ∑ u ∈ (D.induced L).out i, x u.1 = ∑ u ∈ D.out i.1 ∩ L, x u :=
          OrientedDigraph.outSum_induced D L x i
        rw [ha]; congr 1
        by_cases hk : k ∈ D.out i.1
        · rw [ite_eq_left hk]
          have hmem : (⟨k, hkL⟩ : L) ∈ (D.induced L).out i := by simp [hk]
          have : ∑ u ∈ (D.induced L).out i, (if u.1 = k then ∑ w ∈ U, x w else 0) =
              ∑ w ∈ U, x w := by
            rw [← Finset.sum_filter]
            have hf : ((D.induced L).out i).filter (fun u => u.1 = k) = {⟨k, hkL⟩} := by
              ext u; simp only [mem_filter, mem_singleton]
              exact ⟨fun ⟨_, heq⟩ => Subtype.ext heq, fun heq => ⟨by rwa [heq], congrArg Subtype.val heq⟩⟩
            rw [hf, Finset.sum_singleton]
          exact this
        · rw [ite_eq_right hk]
          refine Finset.sum_eq_zero fun u hu => by
            have hne : u.1 ≠ k := fun heq => hk (heq ▸ (OrientedDigraph.mem_out_induced D L i u).mp hu)
            simp [hne]
      by_cases hU : (D.out i.1 ∩ U).Nonempty
      · have hk_in := hrecv i.1 i.2 hU
        have hleU : ∑ u ∈ D.out i.1 ∩ U, x u ≤ ∑ u ∈ U, x u :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hx _
        rw [h2, ite_eq_left hk_in]; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.sum_empty, add_zero] at h1
        rw [h2]; have : 0 ≤ (if k ∈ D.out i.1 then ∑ u ∈ U, x u else 0) := by
          by_cases hk : k ∈ D.out i.1
          · rw [ite_eq_left hk]; exact Finset.sum_nonneg fun _ _ => hx _
          · simp [hk]
        linarith
    calc _ ≤ ∑ i : L, (max 0 (b - (q : ℝ) * D.outSum x i.1)) ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 (by nlinarith [hpt i])) 2
      _ = ∑ i ∈ L, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2 :=
          Finset.sum_coe_sort L (fun i => (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun _ _ _ => sq_nonneg _
  -- Gap term: every new gap pair `{j, k}` (`j ∈ L ∩ F_k`) was already present as `{j, u}` for all `u ∈ U`!
  have hgap_le : (D.induced L).gapQuad x' ≤ D.gapQuad x := by
    let kL : L := ⟨k, hkL⟩
    have hLU_disj : Disjoint L U := Finset.disjoint_sdiff
    have hexp : (D.induced L).gapQuad x' =
        (D.induced L).gapQuad (fun i => x i.1) +
        2 * (∑ u ∈ U, x u) * (∑ j ∈ D.gapSet k ∩ L, x j) := by
      unfold OrientedDigraph.gapQuad
      have hsum_k : (D.induced L).gapSum (fun i => x i.1) kL = ∑ j ∈ D.gapSet k ∩ L, x j :=
        OrientedDigraph.gapSum_induced D L x kL
      have hpt : ∀ i : L, x' i * (D.induced L).gapSum x' i =
          x i.1 * (D.induced L).gapSum (fun j => x j.1) i +
          (if i = kL then (∑ u ∈ U, x u) * (D.induced L).gapSum (fun j => x j.1) kL else 0) +
          (if kL ∈ (D.induced L).gapSet i then x i.1 * ∑ u ∈ U, x u else 0) := fun i => by
        have hgs : (D.induced L).gapSum x' i =
            (D.induced L).gapSum (fun j => x j.1) i +
            if kL ∈ (D.induced L).gapSet i then ∑ u ∈ U, x u else 0 := by
          unfold OrientedDigraph.gapSum; dsimp only [x']
          rw [Finset.sum_add_distrib]; congr 1
          by_cases hmem : kL ∈ (D.induced L).gapSet i
          · rw [ite_eq_left hmem, ← Finset.sum_filter]
            have hf : ((D.induced L).gapSet i).filter (fun u => u.1 = k) = {kL} := by
              ext u; simp only [mem_filter, mem_singleton]
              exact ⟨fun ⟨_, heq⟩ => Subtype.ext heq, fun heq => ⟨heq ▸ hmem, congrArg Subtype.val heq⟩⟩
            rw [hf, Finset.sum_singleton]
          · rw [ite_eq_right hmem]
            exact Finset.sum_eq_zero fun u hu => by
              by_cases heq : u.1 = k
              · exact absurd (show kL ∈ (D.induced L).gapSet i from by
                  have hsub : u = kL := Subtype.ext heq
                  rwa [← hsub]) hmem
              · simp [heq]
        rw [hgs]
        by_cases hik : i = kL
        · subst hik
          have hnot : kL ∉ (D.induced L).gapSet kL := fun h => ((mem_gapSet (D.induced L)).mp h).1 rfl
          simp only [x', kL, hnot, ite_true, ite_false]; ring
        · have hne : i.1 ≠ k := fun h => hik (Subtype.ext h)
          by_cases hmem : kL ∈ (D.induced L).gapSet i <;>
            simp only [x', kL, hik, hne, hmem, ite_true, ite_false] <;> ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have ht1 : ∑ i : L, (if i = kL then (∑ u ∈ U, x u) * (D.induced L).gapSum (fun j => x j.1) kL else 0) =
          (∑ u ∈ U, x u) * (∑ j ∈ D.gapSet k ∩ L, x j) := by simp [hsum_k]
      have ht2 : ∑ i : L, (if kL ∈ (D.induced L).gapSet i then x i.1 * ∑ u ∈ U, x u else 0) =
          (∑ u ∈ U, x u) * (∑ j ∈ D.gapSet k ∩ L, x j) := by
        rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]; congr 1
        rw [← hsum_k]; unfold OrientedDigraph.gapSum
        congr 1; ext i; simp [(D.induced L).gapSet_symm]
      rw [ht1, ht2]; ring
    have hL_int : (D.induced L).gapQuad (fun i => x i.1) = ∑ i ∈ L, x i * ∑ j ∈ D.gapSet i ∩ L, x j := by
      unfold OrientedDigraph.gapQuad
      have hgs : ∀ i : L, (D.induced L).gapSum (fun j => x j.1) i = ∑ j ∈ D.gapSet i.1 ∩ L, x j :=
        fun i => OrientedDigraph.gapSum_induced D L x i
      simp_rw [hgs]
      exact Finset.sum_coe_sort L (fun i => x i * ∑ j ∈ D.gapSet i ∩ L, x j)
    have hcross : (∑ u ∈ U, x u) * (∑ j ∈ D.gapSet k ∩ L, x j) ≤
        ∑ j ∈ L, x j * ∑ u ∈ D.gapSet j ∩ U, x u := by
      calc (∑ u ∈ U, x u) * (∑ j ∈ D.gapSet k ∩ L, x j)
          = ∑ j ∈ D.gapSet k ∩ L, x j * ∑ u ∈ U, x u := by rw [mul_comm, Finset.sum_mul]
        _ = ∑ j ∈ D.gapSet k ∩ L, x j * ∑ u ∈ D.gapSet j ∩ U, x u := Finset.sum_congr rfl fun j hj => by
            congr 1; congr 1; ext u; simp only [mem_inter]
            exact ⟨fun hu => ⟨hgap_inc j (Finset.mem_inter.mp hj).2 (Finset.mem_inter.mp hj).1 u hu, hu⟩,
              fun h => h.2⟩
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ =>
            mul_nonneg (hx j) (Finset.sum_nonneg fun _ _ => hx _)
    have hcross_sym : ∑ j ∈ L, x j * ∑ u ∈ D.gapSet j ∩ U, x u =
        ∑ u ∈ U, x u * ∑ j ∈ D.gapSet u ∩ L, x j := by
      calc ∑ j ∈ L, x j * ∑ u ∈ D.gapSet j ∩ U, x u
          = ∑ j ∈ L, ∑ u ∈ U, if u ∈ D.gapSet j then x j * x u else 0 :=
            Finset.sum_congr rfl fun j _ => by
              rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext u; simp [and_comm]
        _ = ∑ u ∈ U, ∑ j ∈ L, if u ∈ D.gapSet j then x j * x u else 0 := Finset.sum_comm
        _ = ∑ u ∈ U, x u * ∑ j ∈ D.gapSet u ∩ L, x j := Finset.sum_congr rfl fun u _ => by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext j; simp [D.gapSet_symm, and_comm]) fun j _ => mul_comm _ _
    have hD_ge : (∑ i ∈ L, x i * ∑ j ∈ D.gapSet i ∩ L, x j) +
        (∑ j ∈ L, x j * ∑ u ∈ D.gapSet j ∩ U, x u) +
        (∑ u ∈ U, x u * ∑ j ∈ D.gapSet u ∩ L, x j) ≤ D.gapQuad x := by
      have hL_part : ∀ i ∈ L, x i * (∑ j ∈ D.gapSet i ∩ L, x j) +
          x i * (∑ u ∈ D.gapSet i ∩ U, x u) ≤ x i * D.gapSum x i := fun i _ => by
        rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hx i)
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
          Finset.disjoint_left.mp hLU_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          fun _ _ _ => hx _
      have hU_part : ∀ u ∈ U, x u * (∑ j ∈ D.gapSet u ∩ L, x j) ≤ x u * D.gapSum x u := fun u _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => hx _) (hx u)
      calc _ = (∑ i ∈ L, (x i * (∑ j ∈ D.gapSet i ∩ L, x j) + x i * (∑ u ∈ D.gapSet i ∩ U, x u))) +
                (∑ u ∈ U, x u * ∑ j ∈ D.gapSet u ∩ L, x j) := by rw [Finset.sum_add_distrib]
        _ ≤ (∑ i ∈ L, x i * D.gapSum x i) + (∑ u ∈ U, x u * D.gapSum x u) :=
            add_le_add (Finset.sum_le_sum hL_part) (Finset.sum_le_sum hU_part)
        _ = ∑ i ∈ L ∪ U, x i * D.gapSum x i := (Finset.sum_union hLU_disj).symm
        _ ≤ D.gapQuad x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)
    linarith [hexp, hL_int, hcross, hcross_sym, hD_ge]
  unfold OrientedDigraph.thresholdV
  linarith [hres_le, mul_le_mul_of_nonneg_left hgap_le hqh_nn]

/-- **Turn 20 Theorem 5 Corollary:** In a least-order failure of `SatisfiesThreshold q` (`q ≥ 3`),
every proper directed `(q + 1)`-cycle has at least TWO distinct exit tails! -/
theorem q_plus_one_cycle_two_exit_tails {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (hQF : D.QFree q)
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ univ → SatisfiesThreshold q (D.induced S))
    (hfail : ¬ SatisfiesThreshold q D)
    (c : Fin (q + 1) → V) (hc_inj : Function.Injective c)
    (hc_arc : ∀ i : Fin (q + 1), c (i + 1) ∈ D.out (c i))
    (hprop : univ.image c ≠ univ) :
    ∃ v1 ∈ univ.image c, ∃ v2 ∈ univ.image c, v1 ≠ v2 ∧
      (D.out v1 \ univ.image c).Nonempty ∧ (D.out v2 \ univ.image c).Nonempty := by
  let L : Finset V := univ.image c
  have hLne : L.Nonempty := ⟨c 0, Finset.mem_image_of_mem c (mem_univ 0)⟩
  let U : Finset V := L.biUnion D.out \ L
  -- Helper: walking along the cycle `c` for `t` steps gives a `DirWalk`.
  have hc_walk : ∀ (a : Fin (q + 1)) (t : ℕ), D.DirWalk t (c a) (c (a + Fin.ofNat (q + 1) t)) := fun a t => by
    induction t with
    | zero => simpa using OrientedDigraph.DirWalk.nil (c a)
    | succ t ih =>
      have happ : ∀ {m : ℕ} {x y z : V}, D.DirWalk m x y → z ∈ D.out y → D.DirWalk (m + 1) x z := by
        intro m x y z w hz
        induction w with
        | nil _ => exact OrientedDigraph.DirWalk.cons hz (OrientedDigraph.DirWalk.nil _)
        | cons he _ ihw => exact OrientedDigraph.DirWalk.cons he (ihw hz)
      have heq : a + Fin.ofNat (q + 1) (t + 1) = (a + Fin.ofNat (q + 1) t) + 1 := by
        apply Fin.ext
        change (a.val + (t + 1) % (q + 1)) % (q + 1) = ((a.val + t % (q + 1)) % (q + 1) + 1 % (q + 1)) % (q + 1)
        calc (a.val + (t + 1) % (q + 1)) % (q + 1)
            = (a.val + (t + 1)) % (q + 1) := by rw [Nat.add_mod_mod]
          _ = ((a.val + t) + 1) % (q + 1) := by rw [Nat.add_assoc]
          _ = ((a.val + t) % (q + 1) + 1 % (q + 1)) % (q + 1) := by rw [Nat.add_mod]
          _ = ((a.val + t % (q + 1)) % (q + 1) + 1 % (q + 1)) % (q + 1) := by
                congr 1; congr 1; exact (Nat.add_mod_mod a.val t (q + 1)).symm
      have hstep := happ ih (hc_arc (a + Fin.ofNat (q + 1) t))
      exact heq.symm ▸ hstep
  -- If `U` is empty, `D` has an actual sinkless closed component `L` — wait, `D[L]` satisfies threshold,
  -- so `V_D(x; b) ≥ V_{D[L]}(x|_L; b) ≥ b^2`!
  by_contra hno; push Not at hno
  -- Case A: `0` exit tails (`U = ∅`).
  by_cases hU0 : U = ∅
  · apply hfail; intro x hx b hb
    have h1 := cut_transfer_threshold hq D L (c 0) (Finset.mem_image_of_mem c (mem_univ 0))
      (fun v _ hne => by simp only [show L.biUnion D.out \ L = ∅ from hU0, Finset.inter_empty,
        Finset.not_nonempty_empty] at hne)
      (fun _ _ _ u hu => by simp only [show L.biUnion D.out \ L = ∅ from hU0, Finset.notMem_empty] at hu)
      x hx b
    dsimp only at h1
    have h2 := hproper L hLne hprop (fun i => x i.1 + if i.1 = c 0 then ∑ u ∈ U, x u else 0)
      (fun i => add_nonneg (hx i.1) (by simp [show U = ∅ from hU0])) b hb
    exact le_trans h2 h1
  -- Case B: exactly `1` exit tail `c i0 ∈ L`!
  have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU0
  obtain ⟨u0, hu0⟩ := hUne
  obtain ⟨v0, hv0L, hu0_v0⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hu0).1
  obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hv0L
  have hsingle : ∀ v ∈ L, (D.out v ∩ U).Nonempty → v = c i0 := fun v hvL hne => by
    by_contra hne0
    have hne_sdiff : (D.out v \ L).Nonempty := by
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2⟩⟩
    have hne0_sdiff : (D.out (c i0) \ L).Nonempty :=
      ⟨u0, Finset.mem_sdiff.mpr ⟨hu0_v0, (Finset.mem_sdiff.mp hu0).2⟩⟩
    exact Finset.not_nonempty_iff_eq_empty.mpr (hno (c i0) hv0L v hvL (Ne.symm hne0) hne0_sdiff) hne_sdiff
  -- Choose `k = c (i0 + 1)`! Every gap `c j` of `k` in `L` reaches `c i0` in `≤ q - 2` steps!
  let k : V := c (i0 + 1)
  have hkL : k ∈ L := Finset.mem_image_of_mem c (mem_univ _)
  have hgap_inc : ∀ j ∈ L, j ∈ D.gapSet k → ∀ u ∈ U, u ∈ D.gapSet j := by
    intro j hjL hjk u huU
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hjL
    have hd_pos : (a - (i0 + 1)).val ≥ 2 := by
      by_contra hlt; push Not at hlt
      have : (a - (i0 + 1)).val = 0 ∨ (a - (i0 + 1)).val = 1 := by omega
      rcases this with h0 | h1
      · have ha : a = i0 + 1 := sub_eq_zero.mp (Fin.ext h0)
        exact ((mem_gapSet D).mp hjk).1 (congrArg c ha)
      · have ha : a = (i0 + 1) + 1 := by
          have hsub : a - (i0 + 1) = 1 := by
            apply Fin.ext; rw [h1, Fin.val_one']; simp [Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
          have hadd := eq_add_of_sub_eq hsub
          calc a = 1 + (i0 + 1) := hadd
            _ = (i0 + 1) + 1 := add_comm _ _
        exact ((mem_gapSet D).mp hjk).2.1 (ha ▸ hc_arc (i0 + 1))
    have hd_ne_q : (a - (i0 + 1)).val ≠ q := by
      intro hq_eq
      have : a - (i0 + 1) = -1 := by
        apply Fin.ext
        rw [hq_eq, Fin.val_neg', Fin.val_one']; simp [Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
      have ha : a = i0 := by
        have h1 : a = (i0 + 1) + (a - (i0 + 1)) := by abel
        rw [h1, this]; abel
      exact ((mem_gapSet D).mp hjk).2.2 (ha ▸ hc_arc i0)
    have hdist_le : (i0 - a).val ≤ q - 2 := by
      have hsum : (i0 - a) + (a - (i0 + 1)) = -1 := by abel
      have hbd : (a - (i0 + 1)).val < q + 1 := (a - (i0 + 1)).isLt
      have hsum_v : ((i0 - a).val + (a - (i0 + 1)).val) % (q + 1) = q := by
        have := congrArg Fin.val hsum
        rw [Fin.val_add, Fin.val_neg', Fin.val_one'] at this
        simpa [Nat.mod_eq_of_lt (by omega : 1 < q + 1)] using this
      have hlt_a : (i0 - a).val < q + 1 := (i0 - a).isLt
      by_cases hwrap : (i0 - a).val + (a - (i0 + 1)).val < q + 1
      · rw [Nat.mod_eq_of_lt hwrap] at hsum_v; omega
      · have hmod := Nat.mod_eq_sub_mod (by omega : q + 1 ≤ (i0 - a).val + (a - (i0 + 1)).val)
        rw [hmod, Nat.mod_eq_of_lt (by omega)] at hsum_v
        omega
    have hwalk_ja : D.DirWalk (i0 - a).val (c a) (c i0) := by
      have hw := hc_walk a (i0 - a).val
      have heq : a + Fin.ofNat (q + 1) (i0 - a).val = i0 := by
        have hfin : Fin.ofNat (q + 1) (i0 - a).val = i0 - a := by
          apply Fin.ext; exact Nat.mod_eq_of_lt (i0 - a).isLt
        rw [hfin]; abel
      exact congrArg c heq ▸ hw
    -- `c a` cannot send to `u` (only exit tail is `c i0`, and `c a ≠ c i0`)!
    have ha_ne_i0 : c a ≠ c i0 := fun heq => by
      have : a = i0 := hc_inj heq
      subst this; exact ((mem_gapSet D).mp hjk).2.2 (hc_arc a)
    have hno_au : u ∉ D.out (c a) := fun h =>
      ha_ne_i0 (hsingle (c a) hjL ⟨u, Finset.mem_inter.mpr ⟨h, huU⟩⟩)
    -- `u` cannot send to `c a` (otherwise `c a →* c i0 → u → c a` has length `≤ q`)!
    have hno_ua : c a ∉ D.out u := fun hua => by
      obtain ⟨w, hwL, huw⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp huU).1
      have hw_eq : w = c i0 := hsingle w hwL ⟨u, Finset.mem_inter.mpr ⟨huw, huU⟩⟩
      rw [hw_eq] at huw
      have happ : ∀ {m : ℕ} {x y z : V}, D.DirWalk m x y → z ∈ D.out y → D.DirWalk (m + 1) x z := by
        intro m x y z w' hz
        induction w' with
        | nil _ => exact OrientedDigraph.DirWalk.cons hz (OrientedDigraph.DirWalk.nil _)
        | cons he _ ihw => exact OrientedDigraph.DirWalk.cons he (ihw hz)
      have hcyc := happ (happ hwalk_ja huw) hua
      exact hQF ((i0 - a).val + 2) (by omega) (by omega) (c a) hcyc
    exact (mem_gapSet D).mpr ⟨fun h => (Finset.mem_sdiff.mp huU).2 (h ▸ hjL), hno_au, hno_ua⟩
  -- Apply `cut_transfer_threshold` and contradict `hfail`!
  apply hfail; intro x hx b hb
  have h1 := cut_transfer_threshold hq D L k hkL
    (fun v hvL hne => by rw [hsingle v hvL hne]; exact hc_arc i0)
    hgap_inc x hx b
  have h2 := hproper L hLne hprop (fun i => x i.1 + if i.1 = k then ∑ u ∈ U, x u else 0)
    (fun i => add_nonneg (hx i.1) (by
      by_cases h : i.1 = k
      · rw [ite_eq_left h]; exact Finset.sum_nonneg fun _ _ => hx _
      · simp [h])) b hb
  exact le_trans h2 h1

/-! ### 5. Turn 18 Theorem 1 (`§1 (1)–(2)`): Perron `A1` & Scalar Green Power Identity -/

/-- Helper AM–GM inequality: for all `h : ℕ` and `t > 0`, `t^h + h / t - h - 1 ≥ 0`. -/
lemma amgm_power_nonneg (h : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ t ^ h + (h : ℝ) / t - (h : ℝ) - 1 := by
  induction h with
  | zero => simp
  | succ k ih =>
    -- Use `(t - 1) * (t^k - 1) ≥ 0` or direct induction!
    -- Even cleaner: `t^{k+1} + (k+1)/t - (k+1) - 1 = t * (t^k + k/t - k - 1) + (k + 1) * (t + 1/t - 2)`? No:
    -- `t^{k+1} + (k+1)/t - (k+2) - (t^k + k/t - k - 1) = t^k*(t-1) + 1/t - 1 = (t-1)*(t^k - 1/t) = (t-1)*(t^{k+1} - 1)/t ≥ 0`!
    have hstep : 0 ≤ (t - 1) * (t ^ (k + 1) - 1) / t := by
      refine div_nonneg ?_ ht.le
      by_cases h1 : 1 ≤ t
      · exact mul_nonneg (by linarith) (sub_nonneg.mpr (one_le_pow₀ h1))
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (pow_le_one₀ ht.le (by linarith)))
    have hid : (t ^ (k + 1) + ((k + 1 : ℕ) : ℝ) / t - ((k + 1 : ℕ) : ℝ) - 1) -
        (t ^ k + (k : ℝ) / t - (k : ℝ) - 1) = (t - 1) * (t ^ (k + 1) - 1) / t := by
      rw [pow_succ]; push_cast; field_simp; ring
    linarith

/-- **Turn 18 Theorem 1 (`dag_turn18_trackB.md`, eq. `(1)`, Perron `A1`):**
For any `q ≥ 3` (`h = q - 2`), positive right equalizer `B p = 1`, stationary distribution
`π` of `R` (`π ≥ 0, ∑ π = 1, Rᵀ π = π`), and positive Perron vector `v > 0` on `supp(π)`
with `T v ≤ v` (`T_{ij} = h R_{ij} / z_i`), we have `M ≥ 0` AND `P ≥ 1`! -/
theorem perron_A1_implies_M_nonneg_and_CH {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {p π v : V → ℝ}
    (hp_pos : ∀ i, 0 < p i)
    (hBp : ∀ i, p i + (q : ℝ) * D.outSum p i = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : V, π i = 1)
    (hstat : ∀ j, ∑ i : V, π i * (if i = j then p j else if j ∈ D.out i then (q : ℝ) * p j else 0) = π j)
    (hv_pos : ∀ i, 0 < π i → 0 < v i)
    (hA1 : ∀ i, 0 < π i →
      ((q : ℝ) - 2) * ∑ j : V, (if i = j then p j else if j ∈ D.out i then (q : ℝ) * p j else 0) * v j ≤
        (((q : ℝ) - 2) * p i + (q : ℝ) * D.gapSum p i) * v i) :
    let h : ℝ := (q : ℝ) - 2
    let z (i : V) : ℝ := h * p i + (q : ℝ) * D.gapSum p i
    let M : ℝ := ∑ i : V, π i * (z i - h) / (q : ℝ)
    0 ≤ M ∧ 1 ≤ ∑ i : V, p i := by
  intro h z M
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let R (i j : V) : ℝ := if i = j then p j else if j ∈ D.out i then (q : ℝ) * p j else 0
  have hR_nn : ∀ i j, 0 ≤ R i j := fun i j => by
    dsimp only [R]; split_ifs <;> linarith [hp_pos j, mul_pos hq_pos (hp_pos j)]
  have hR_row : ∀ i, ∑ j : V, R i j = 1 := fun i => by
    have hsp : ∑ j : V, R i j = p i + (q : ℝ) * D.outSum p i := by
      rw [← Finset.add_sum_erase univ _ (mem_univ i)]
      have hi : R i i = p i := by simp [R]
      rw [hi]; congr 1; unfold OrientedDigraph.outSum
      rw [Finset.mul_sum]
      calc ∑ j ∈ univ.erase i, R i j
          = ∑ j ∈ (univ.erase i).filter (fun j => j ∈ D.out i), (q : ℝ) * p j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            by_cases hmem : j ∈ D.out i <;> simp [R, hne, hmem]
        _ = ∑ j ∈ D.out i, (q : ℝ) * p j := by
            congr 1; ext j; simp only [mem_filter, mem_erase, mem_univ, and_true]
            exact ⟨fun h => h.2, fun h => ⟨fun heq => D.loopless i (heq ▸ h), h⟩⟩
    linarith [hBp i]
  have hR_col : ∀ j, ∑ i : V, p i * R i j = p j * (p j + (q : ℝ) * D.inSum p j) := fun j => by
    rw [← Finset.add_sum_erase univ _ (mem_univ j)]
    have hj : p j * R j j = p j * p j := by simp [R]
    rw [hj, mul_add, mul_left_comm (p j) (q : ℝ)]; congr 1
    unfold OrientedDigraph.inSum; rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ i ∈ univ.erase j, p i * R i j
        = ∑ i ∈ (univ.erase j).filter (fun i => i ∈ D.inn j), (q : ℝ) * (p j * p i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          by_cases hmem : i ∈ D.inn j
          · simp [R, hne, (mem_inn D).mp hmem]; ring
          · have : j ∉ D.out i := fun h => hmem ((mem_inn D).mpr h)
            simp [R, hne, hmem, this]
      _ = ∑ i ∈ D.inn j, (q : ℝ) * (p j * p i) := by
          congr 1; ext i; simp only [mem_filter, mem_erase, mem_univ, and_true]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; exact D.loopless i ((mem_inn D).mp h), h⟩⟩
  let S := univ.filter fun i : V => 0 < π i
  have hS_closed : ∀ i ∈ S, ∀ j : V, 0 < R i j → j ∈ S := fun i hi j hRij => by
    refine Finset.mem_filter.mpr ⟨mem_univ j, ?_⟩
    have := Finset.single_le_sum (f := fun a => π a * R a j)
      (fun a _ => mul_nonneg (hπ_nn a) (hR_nn a j)) (mem_univ i)
    linarith [hstat j, mul_pos (Finset.mem_filter.mp hi).2 hRij]
  have hlog_ineq : ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1 := fun x hx => Real.log_le_sub_one_of_pos hx
  -- Step 1: `0 ≤ M` via `log(h / z_i) ≤ log(v_i / (R v)_i)` and Jensen!
  have hz_pos : ∀ i ∈ S, 0 < z i := fun i _ =>
    add_pos_of_pos_of_nonneg (mul_pos hh_pos (hp_pos i))
      (mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => (hp_pos _).le))
  have hM_nn : 0 ≤ M := by
    have hrow_log : ∀ i ∈ S, Real.log (h / z i) ≤ Real.log (v i) - ∑ j ∈ S, R i j * Real.log (v j) := by
      intro i hi
      have hsum_S : ∑ j ∈ S, R i j = 1 := by
        rw [← hR_row i]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          by_contra hnz
          have hpos : 0 < R i j := lt_of_le_of_ne (hR_nn i j) (Ne.symm hnz)
          exact hj (hS_closed i hi j hpos)
      have hRv_pos : 0 < ∑ j ∈ S, R i j * v j := by
        have hpos_i : 0 < R i i := by simp [R, hp_pos i]
        have := Finset.single_le_sum (f := fun j => R i j * v j)
          (fun j hj => mul_nonneg (hR_nn i j) (hv_pos j (Finset.mem_filter.mp hj).2).le) hi
        linarith [mul_pos hpos_i (hv_pos i (Finset.mem_filter.mp hi).2)]
      have hsum_eq : ∑ j : V, R i j * v j = ∑ j ∈ S, R i j * v j :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          have : R i j = 0 := by
            by_contra hnz; exact hj (hS_closed i hi j (lt_of_le_of_ne (hR_nn i j) (Ne.symm hnz)))
          simp [this]).symm
      have h1 : h / z i ≤ v i / ∑ j ∈ S, R i j * v j := by
        rw [div_le_div_iff₀ (hz_pos i hi) hRv_pos]
        have := hA1 i (Finset.mem_filter.mp hi).2; rw [hsum_eq] at this; linarith
      have h2 : Real.log (h / z i) ≤ Real.log (v i) - Real.log (∑ j ∈ S, R i j * v j) := by
        rw [← Real.log_div (hv_pos i (Finset.mem_filter.mp hi).2).ne' hRv_pos.ne']
        exact Real.log_le_log (div_pos hh_pos (hz_pos i hi)) h1
      have hjen : ∑ j ∈ S, R i j * Real.log (v j) ≤ Real.log (∑ j ∈ S, R i j * v j) :=
        jensen_log S (fun j => R i j) v (fun j _ => hR_nn i j) hsum_S
          (fun j hj => hv_pos j (Finset.mem_filter.mp hj).2)
      linarith
    have hsum_log_le : ∑ i ∈ S, π i * Real.log (h / z i) ≤ 0 := by
      calc ∑ i ∈ S, π i * Real.log (h / z i)
          ≤ ∑ i ∈ S, π i * (Real.log (v i) - ∑ j ∈ S, R i j * Real.log (v j)) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow_log i hi) (hπ_nn i)
        _ = (∑ i ∈ S, π i * Real.log (v i)) - ∑ j ∈ S, (∑ i ∈ S, π i * R i j) * Real.log (v j) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by
            have hinv : ∀ j ∈ S, ∑ i ∈ S, π i * R i j = π j := fun j _ => by
              rw [← hstat j]
              exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                have hπ0 : π i = 0 := le_antisymm (le_of_not_gt fun hpos => hi (Finset.mem_filter.mpr ⟨mem_univ i, hpos⟩)) (hπ_nn i)
                simp [hπ0]
            have hcongr : ∑ j ∈ S, (∑ i ∈ S, π i * R i j) * Real.log (v j) = ∑ j ∈ S, π j * Real.log (v j) :=
              Finset.sum_congr rfl fun j hj => by rw [hinv j hj]
            rw [hcongr, sub_self]
    have hsum_π_S : ∑ i ∈ S, π i = 1 := by
      rw [← hπ_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        le_antisymm (le_of_not_gt fun hpos => hi (Finset.mem_filter.mpr ⟨mem_univ i, hpos⟩)) (hπ_nn i)
    have hjen_out : ∑ i ∈ S, π i * Real.log (z i / h) ≤ Real.log ((∑ i ∈ S, π i * z i) / h) := by
      have := jensen_log S π (fun i => z i / h) (fun i _ => hπ_nn i) hsum_π_S
        (fun i hi => div_pos (hz_pos i hi) hh_pos)
      rwa [show ∑ i ∈ S, π i * (z i / h) = (∑ i ∈ S, π i * z i) / h by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring] at this
    have hneg_log : ∀ i ∈ S, Real.log (h / z i) = -Real.log (z i / h) := fun i hi => by
      rw [← Real.log_inv, inv_div]
    have hlog_ge0 : 0 ≤ Real.log ((∑ i ∈ S, π i * z i) / h) := by
      have : -∑ i ∈ S, π i * Real.log (z i / h) ≤ 0 := by
        rw [← Finset.sum_neg_distrib]
        calc ∑ i ∈ S, -(π i * Real.log (z i / h))
            = ∑ i ∈ S, π i * Real.log (h / z i) := Finset.sum_congr rfl fun i hi => by rw [hneg_log i hi]; ring
          _ ≤ 0 := hsum_log_le
      linarith
    have hsum_z_ge : h ≤ ∑ i ∈ S, π i * z i := by
      have hpos : 0 < (∑ i ∈ S, π i * z i) / h := div_pos
        (Finset.sum_pos (fun i hi => mul_pos (Finset.mem_filter.mp hi).2 (hz_pos i hi))
          (by by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_π_S; norm_num at hsum_π_S))
        hh_pos
      have hlog_pos := hlog_ineq ((∑ i ∈ S, π i * z i) / h) hpos
      have h1_le : 1 ≤ (∑ i ∈ S, π i * z i) / h := by linarith only [hlog_ge0, hlog_pos]
      rwa [le_div_iff₀ hh_pos, one_mul] at h1_le
    have hsum_z_eq : ∑ i : V, π i * z i = ∑ i ∈ S, π i * z i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        have hπ0 : π i = 0 := le_antisymm (le_of_not_gt fun hpos => hi (Finset.mem_filter.mpr ⟨mem_univ i, hpos⟩)) (hπ_nn i)
        simp [hπ0]).symm
    dsimp only [M]
    have : ∑ i : V, π i * (z i - h) / (q : ℝ) = ((∑ i : V, π i * z i) - h) / (q : ℝ) := by
      rw [← Finset.sum_div]; congr 1
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
    rw [this]; exact div_nonneg (by linarith) hq_pos.le
  -- Step 2: `M ≤ P - 1` via reversed stochastic kernel `R*_{ij} = π_j * R_{ji} / π_i` and Jensen on `log c_i ≥ 0`!
  have hM_le_P : M ≤ (∑ i : V, p i) - 1 := by
    let c (i : V) : ℝ := p i + (q : ℝ) * D.inSum p i
    have hc_pos : ∀ i, 0 < c i := fun i => add_pos_of_pos_of_nonneg (hp_pos i)
      (mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => (hp_pos _).le))
    have hsum_π_S : ∑ i ∈ S, π i = 1 := by
      rw [← hπ_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        le_antisymm (le_of_not_gt fun hpos => hi (Finset.mem_filter.mpr ⟨mem_univ i, hpos⟩)) (hπ_nn i)
    -- `log c_i ≥ log(f_i) - ∑ R*_{ij} log(f_j)` where `f_i = p_i / π_i`.
    have hlog_c : ∀ i ∈ S, 0 ≤ Real.log (c i) +
        (Real.log (p i / π i) - ∑ j ∈ S, (π j * R j i / π i) * Real.log (p j / π j)) := by
      intro i hi
      have hπi : 0 < π i := (Finset.mem_filter.mp hi).2
      have hsum_Rstar : ∑ j ∈ S, π j * R j i / π i = 1 := by
        rw [← Finset.sum_div]
        have : ∑ j ∈ S, π j * R j i = π i := by
          rw [← hstat i]
          exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
            have hπ0 : π j = 0 := le_antisymm (le_of_not_gt fun hpos => hj (Finset.mem_filter.mpr ⟨mem_univ j, hpos⟩)) (hπ_nn j)
            simp [hπ0]
        rw [this, div_self hπi.ne']
      have hRstar_f : ∑ j ∈ S, (π j * R j i / π i) * (p j / π j) ≤ (p i / π i) * c i := by
        calc ∑ j ∈ S, (π j * R j i / π i) * (p j / π j)
            = (∑ j ∈ S, p j * R j i) / π i := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
              have hπj : (π j) ≠ 0 := (Finset.mem_filter.mp hj).2.ne'; field_simp
          _ ≤ (∑ j : V, p j * R j i) / π i :=
              div_le_div_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
                  mul_nonneg (hp_pos j).le (hR_nn j i)) hπi.le
          _ = (p i / π i) * c i := by rw [hR_col i]; dsimp only [c]; field_simp [hπi.ne']
      have hjen : ∑ j ∈ S, (π j * R j i / π i) * Real.log (p j / π j) ≤
          Real.log (∑ j ∈ S, (π j * R j i / π i) * (p j / π j)) :=
        jensen_log S (fun j => π j * R j i / π i) (fun j => p j / π j)
          (fun j _ => div_nonneg (mul_nonneg (hπ_nn j) (hR_nn j i)) hπi.le)
          hsum_Rstar (fun j hj => div_pos (hp_pos j) (Finset.mem_filter.mp hj).2)
      have hRf_pos : 0 < ∑ j ∈ S, (π j * R j i / π i) * (p j / π j) := by
        have hpos_i : 0 < (π i * R i i / π i) * (p i / π i) := by
          simp only [R, ite_true]
          exact mul_pos (div_pos (mul_pos hπi (hp_pos i)) hπi) (div_pos (hp_pos i) hπi)
        have hle_i := Finset.single_le_sum (f := fun j => (π j * R j i / π i) * (p j / π j))
          (fun j hj => mul_nonneg (div_nonneg (mul_nonneg (hπ_nn j) (hR_nn j i)) hπi.le)
            (div_pos (hp_pos j) (Finset.mem_filter.mp hj).2).le) hi
        exact lt_of_lt_of_le hpos_i hle_i
      have hlog_le : Real.log (∑ j ∈ S, (π j * R j i / π i) * (p j / π j)) ≤
          Real.log (p i / π i) + Real.log (c i) := by
        rw [← Real.log_mul (div_pos (hp_pos i) hπi).ne' (hc_pos i).ne']
        exact Real.log_le_log hRf_pos hRstar_f
      linarith only [hjen, hlog_le]
    have hsum_log_c : 0 ≤ ∑ i ∈ S, π i * Real.log (c i) := by
      have h1 := Finset.sum_nonneg fun i hi => mul_nonneg (hπ_nn i) (hlog_c i hi)
      have h2 : ∑ i ∈ S, π i * (Real.log (c i) +
          (Real.log (p i / π i) - ∑ j ∈ S, (π j * R j i / π i) * Real.log (p j / π j))) =
          ∑ i ∈ S, π i * Real.log (c i) := by
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have htel : ∑ i ∈ S, π i * ∑ j ∈ S, (π j * R j i / π i) * Real.log (p j / π j) =
            ∑ j ∈ S, π j * Real.log (p j / π j) := by
          calc _ = ∑ i ∈ S, ∑ j ∈ S, π j * R j i * Real.log (p j / π j) :=
                Finset.sum_congr rfl fun i hi => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                  have hπi : (π i) ≠ 0 := (Finset.mem_filter.mp hi).2.ne'; field_simp
            _ = ∑ j ∈ S, ∑ i ∈ S, π j * R j i * Real.log (p j / π j) := Finset.sum_comm
            _ = ∑ j ∈ S, π j * (∑ i ∈ S, R j i) * Real.log (p j / π j) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ j ∈ S, π j * Real.log (p j / π j) :=
                Finset.sum_congr rfl fun j hj => by
                  have hRj : ∑ i ∈ S, R j i = 1 := by
                    rw [← hR_row j]
                    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                      by_contra hnz
                      exact hi (hS_closed j hj i (lt_of_le_of_ne (hR_nn j i) (Ne.symm hnz)))
                  rw [hRj, mul_one]
        rw [htel, sub_self, add_zero]
      linarith
    have hπc_ge1 : 1 ≤ ∑ i : V, π i * c i := by
      have h1 : ∑ i ∈ S, π i * Real.log (c i) ≤ ∑ i ∈ S, π i * (c i - 1) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog_ineq (c i) (hc_pos i)) (hπ_nn i)
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hsum_π_S] at h1
      have hsub : ∑ i ∈ S, π i * c i = ∑ i : V, π i * c i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          have hπ0 : π i = 0 := le_antisymm (le_of_not_gt fun hpos => hi (Finset.mem_filter.mpr ⟨mem_univ i, hpos⟩)) (hπ_nn i)
          simp [hπ0]
      linarith
    -- `z_i = h p_i + q g_i = q P - 1 - c_i`!
    -- So `(z_i - h) / q = (q P - 1 - c_i - (q - 2)) / q = (q(P - 1) + 1 - c_i) / q = P - 1 + (1 - c_i) / q`!
    have hz_eq' : ∀ i, (z i - h) / (q : ℝ) = (∑ j : V, p j) - 1 + (1 - c i) / (q : ℝ) := fun i => by
      have hpart := D.partition_sum p i
      have hBp_i := hBp i
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      have hmul := congrArg ((q : ℝ) * ·) hpart
      have hlin : z i - h = (q : ℝ) * ((∑ j : V, p j) - 1) + (1 - c i) := by
        dsimp only [z, h, c]; linarith only [hmul, hBp_i]
      rw [hlin]; field_simp [hq_ne]
    have hM_eq' : M = (∑ j : V, p j) - 1 + (1 - ∑ i : V, π i * c i) / (q : ℝ) := by
      dsimp only [M]
      calc _ = ∑ i : V, π i * ((z i - h) / (q : ℝ)) := Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i : V, (π i * ((∑ j : V, p j) - 1) + π i * (1 - c i) / (q : ℝ)) :=
            Finset.sum_congr rfl fun i _ => by rw [hz_eq' i]; ring
        _ = ((∑ j : V, p j) - 1) + (1 - ∑ i : V, π i * c i) / (q : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ_sum, one_mul, ← Finset.sum_div]
            congr 2; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hπ_sum]
    have hneg_div : (1 - ∑ i : V, π i * c i) / (q : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hq_pos.le
    linarith
  exact ⟨hM_nn, by linarith⟩

/-- **Turn 18 Theorem 1 (`dag_turn18_trackB.md`, eq. `(2)`):**
Exact AM–GM power identity for the scalar Green operator `N = diag(z) - h R`. -/
theorem scalar_green_power_identity {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {p v : V → ℝ} (_hp_pos : ∀ i, 0 < p i) (hv_pos : ∀ i, 0 < v i)
    (hBp : ∀ i, p i + (q : ℝ) * D.outSum p i = 1) :
    let h : ℕ := q - 2
    let P : ℝ := ∑ i : V, p i
    let δ : ℝ := (q : ℝ) * (P - 1)
    let z (i : V) : ℝ := (h : ℝ) * p i + (q : ℝ) * D.gapSum p i
    let R (i j : V) : ℝ := if i = j then p j else if j ∈ D.out i then (q : ℝ) * p j else 0
    let Nv (i : V) : ℝ := z i * v i - (h : ℝ) * ∑ j : V, R i j * v j
    ∑ i : V, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i =
      δ * ∑ i : V, p i * (v i) ^ (-(h : ℤ)) -
      ∑ i : V, ∑ j : V, p i * R i j * (v i) ^ (-(h : ℤ)) *
        ((v i / v j) ^ h + (h : ℝ) * (v j / v i) - (h : ℝ) - 1) := by
  intro h P δ z R Nv
  have hh_cast : (h : ℝ) = (q : ℝ) - 2 := by
    have := Nat.cast_sub (by omega : 2 ≤ q) (R := ℝ); simpa [h] using this
  have hR_row : ∀ i, ∑ j : V, R i j = 1 := fun i => by
    have hsp : ∑ j : V, R i j = p i + (q : ℝ) * D.outSum p i := by
      rw [← Finset.add_sum_erase univ _ (mem_univ i)]
      have hi : R i i = p i := by simp [R]
      rw [hi]; congr 1; unfold OrientedDigraph.outSum
      rw [Finset.mul_sum]
      calc ∑ j ∈ univ.erase i, R i j
          = ∑ j ∈ (univ.erase i).filter (fun j => j ∈ D.out i), (q : ℝ) * p j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            by_cases hmem : j ∈ D.out i <;> simp [R, hne, hmem]
        _ = ∑ j ∈ D.out i, (q : ℝ) * p j := by
            congr 1; ext j; simp only [mem_filter, mem_erase, mem_univ, and_true]
            exact ⟨fun h => h.2, fun h => ⟨fun heq => D.loopless i (heq ▸ h), h⟩⟩
    linarith [hBp i]
  have hR_col : ∀ j, ∑ i : V, p i * R i j = p j * ((q : ℝ) * P - 1 - z j) := fun j => by
    have hcol : ∑ i : V, p i * R i j = p j * (p j + (q : ℝ) * D.inSum p j) := by
      rw [← Finset.add_sum_erase univ _ (mem_univ j)]
      have hj : p j * R j j = p j * p j := by simp [R]
      rw [hj, mul_add, mul_left_comm (p j) (q : ℝ)]; congr 1
      unfold OrientedDigraph.inSum; rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ i ∈ univ.erase j, p i * R i j
          = ∑ i ∈ (univ.erase j).filter (fun i => i ∈ D.inn j), (q : ℝ) * (p j * p i) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            by_cases hmem : i ∈ D.inn j
            · simp [R, hne, (mem_inn D).mp hmem]; ring
            · have : j ∉ D.out i := fun h => hmem ((mem_inn D).mpr h)
              simp [R, hne, hmem, this]
        _ = ∑ i ∈ D.inn j, (q : ℝ) * (p j * p i) := by
            congr 1; ext i; simp only [mem_filter, mem_erase, mem_univ, and_true]
            exact ⟨fun h => h.2, fun h => ⟨fun heq => D.loopless j (by have := (mem_inn D).mp h; rwa [heq] at this), h⟩⟩
    have hpart := D.partition_sum p j
    have hBp_j := hBp j
    have hz_c : p j + (q : ℝ) * D.inSum p j = (q : ℝ) * P - 1 - z j := by
      dsimp only [z, P]; rw [hh_cast]
      have hmul := congrArg ((q : ℝ) * ·) hpart
      linarith only [hmul, hBp_j]
    rw [hcol, hz_c]
  -- Expand the RHS double sum!
  have hrhs_exp : ∑ i : V, ∑ j : V, p i * R i j * (v i) ^ (-(h : ℤ)) *
      ((v i / v j) ^ h + (h : ℝ) * (v j / v i) - (h : ℝ) - 1) =
      (∑ j : V, (∑ i : V, p i * R i j) * (v j) ^ (-(h : ℤ))) +
      (h : ℝ) * (∑ i : V, ∑ j : V, p i * R i j * (v i) ^ (-((h : ℤ) + 1)) * v j) -
      ((h : ℝ) + 1) * (∑ i : V, p i * (v i) ^ (-(h : ℤ))) := by
    have hpt : ∀ i j : V,
        p i * R i j * (v i) ^ (-(h : ℤ)) * ((v i / v j) ^ h + (h : ℝ) * (v j / v i) - (h : ℝ) - 1) =
        p i * R i j * (v j) ^ (-(h : ℤ)) +
        (h : ℝ) * (p i * R i j * (v i) ^ (-((h : ℤ) + 1)) * v j) -
        ((h : ℝ) + 1) * (p i * R i j * (v i) ^ (-(h : ℤ))) := fun i j => by
      have hvi : (v i) ≠ 0 := (hv_pos i).ne'
      have hvj : (v j) ≠ 0 := (hv_pos j).ne'
      have ht1 : (v i) ^ (-(h : ℤ)) * (v i / v j) ^ h = (v j) ^ (-(h : ℤ)) := by
        rw [div_pow, show (v i) ^ h = (v i) ^ (h : ℤ) from (zpow_natCast _ _).symm,
            show (v j) ^ h = (v j) ^ (h : ℤ) from (zpow_natCast _ _).symm,
            show (v i) ^ (-(h : ℤ)) * ((v i) ^ (h : ℤ) / (v j) ^ (h : ℤ)) =
              ((v i) ^ (-(h : ℤ)) * (v i) ^ (h : ℤ)) / (v j) ^ (h : ℤ) by ring,
            ← zpow_add₀ hvi, neg_add_cancel, zpow_zero, one_div, ← zpow_neg]
      have ht2 : (v i) ^ (-(h : ℤ)) * (v j / v i) = (v i) ^ (-((h : ℤ) + 1)) * v j := by
        rw [show v j / v i = (v i) ^ (-1 : ℤ) * v j by rw [zpow_neg_one]; field_simp,
            ← mul_assoc, ← zpow_add₀ hvi]; congr 2; ring
      linear_combination (p i * R i j) * ht1 + ((h : ℝ) * p i * R i j) * ht2
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      · simp_rw [← Finset.mul_sum]
    · simp_rw [← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ∑ j : V, p i * R i j * (v i) ^ (-(h : ℤ)) =
          p i * (∑ j : V, R i j) * (v i) ^ (-(h : ℤ)) by
            rw [Finset.mul_sum, Finset.sum_mul],
          hR_row i, mul_one]
  rw [hrhs_exp]
  have hcol_sub : ∑ j : V, (∑ i : V, p i * R i j) * (v j) ^ (-(h : ℤ)) =
      ((q : ℝ) * P - 1) * (∑ j : V, p j * (v j) ^ (-(h : ℤ))) -
      ∑ j : V, p j * z j * (v j) ^ (-(h : ℤ)) := by
    simp_rw [hR_col, show ∀ j, p j * ((q : ℝ) * P - 1 - z j) * (v j) ^ (-(h : ℤ)) =
        ((q : ℝ) * P - 1) * (p j * (v j) ^ (-(h : ℤ))) - p j * z j * (v j) ^ (-(h : ℤ)) from fun _ => by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlhs_exp : ∑ i : V, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i =
      (∑ i : V, p i * z i * (v i) ^ (-(h : ℤ))) -
      (h : ℝ) * (∑ i : V, ∑ j : V, p i * R i j * (v i) ^ (-((h : ℤ) + 1)) * v j) := by
    have hpt : ∀ i : V, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i =
        p i * z i * (v i) ^ (-(h : ℤ)) -
        (h : ℝ) * ∑ j : V, p i * R i j * (v i) ^ (-((h : ℤ) + 1)) * v j := fun i => by
      dsimp only [Nv]
      have hvi : (v i) ≠ 0 := (hv_pos i).ne'
      have hpow : (v i) ^ (-((h : ℤ) + 1)) * v i = (v i) ^ (-(h : ℤ)) := by
        calc (v i) ^ (-((h : ℤ) + 1)) * v i
            = (v i) ^ (-((h : ℤ) + 1)) * (v i) ^ (1 : ℤ) := by rw [zpow_one]
          _ = (v i) ^ (-((h : ℤ) + 1) + 1) := (zpow_add₀ hvi _ _).symm
          _ = (v i) ^ (-(h : ℤ)) := by congr 1; ring
      have hsum : p i * (v i) ^ (-((h : ℤ) + 1)) * ((h : ℝ) * ∑ j : V, R i j * v j) =
          (h : ℝ) * ∑ j : V, p i * R i j * (v i) ^ (-((h : ℤ) + 1)) * v j := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linear_combination (p i * z i) * hpow - hsum
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcol_sub, hlhs_exp]
  have hδ_eq' : ((q : ℝ) * P - 1) - ((h : ℝ) + 1) = δ := by dsimp only [δ]; rw [hh_cast]; ring
  linear_combination hδ_eq' * (∑ j : V, p j * (v j) ^ (-(h : ℤ)))

/-- **Turn 18 Theorem 1 Corollary (scalar Green energy implies `P ≥ 1`):** -/
theorem scalar_green_nonneg_implies_CH {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {p v : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hv_pos : ∀ i, 0 < v i)
    (hBp : ∀ i, p i + (q : ℝ) * D.outSum p i = 1)
    (hv_L : ∀ i : V, ((q : ℝ) - 2) * p i + (q : ℝ) * D.gapSum p i ≤ (q : ℝ) - 2 → v i = 1)
    (hv_U : ∀ i : V, (q : ℝ) - 2 < ((q : ℝ) - 2) * p i + (q : ℝ) * D.gapSum p i →
      0 ≤ (((q : ℝ) - 2) * p i + (q : ℝ) * D.gapSum p i) * v i -
        ((q : ℝ) - 2) * ∑ j : V, (if i = j then p j else if j ∈ D.out i then (q : ℝ) * p j else 0) * v j)
    (henergy : 0 ≤ ∑ i ∈ univ.filter (fun i : V =>
        ((q : ℝ) - 2) * p i + (q : ℝ) * D.gapSum p i ≤ (q : ℝ) - 2),
      p i * ((((q : ℝ) - 2) * p i + (q : ℝ) * D.gapSum p i) * v i -
        ((q : ℝ) - 2) * ∑ j : V, (if i = j then p j else if j ∈ D.out i then (q : ℝ) * p j else 0) * v j)) :
    1 ≤ ∑ i : V, p i := by
  have hId := scalar_green_power_identity hq D hp_pos hv_pos hBp
  set h : ℕ := q - 2
  have hh_cast : (h : ℝ) = (q : ℝ) - 2 := by
    have := Nat.cast_sub (by omega : 2 ≤ q) (R := ℝ); simpa [h] using this
  let z (i : V) : ℝ := (h : ℝ) * p i + (q : ℝ) * D.gapSum p i
  let R (i j : V) : ℝ := if i = j then p j else if j ∈ D.out i then (q : ℝ) * p j else 0
  let Nv (i : V) : ℝ := z i * v i - (h : ℝ) * ∑ j : V, R i j * v j
  let L : Finset V := univ.filter fun i : V => z i ≤ (h : ℝ)
  let U : Finset V := univ.filter fun i : V => (h : ℝ) < z i
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hR_nn : ∀ i j, 0 ≤ R i j := fun i j => by
    dsimp only [R]; split_ifs <;> linarith [hp_pos j, mul_pos hq0 (hp_pos j)]
  have hsum_amgm_nn : 0 ≤ ∑ i : V, ∑ j : V, p i * R i j * (v i) ^ (-(h : ℤ)) *
      ((v i / v j) ^ h + (h : ℝ) * (v j / v i) - (h : ℝ) - 1) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hp_pos i).le (hR_nn i j)) (zpow_nonneg (hv_pos i).le _))
        (by
          have h1 := amgm_power_nonneg h (div_pos (hv_pos i) (hv_pos j))
          have heq : (h : ℝ) / (v i / v j) = (h : ℝ) * (v j / v i) := by
            have hvi : v i ≠ 0 := (hv_pos i).ne'
            have hvj : v j ≠ 0 := (hv_pos j).ne'
            field_simp [hvi, hvj]
          linarith only [h1, heq])
  have hlhs_nn : 0 ≤ ∑ i : V, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i := by
    have hsp : ∑ i : V, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i =
        (∑ i ∈ L, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i) +
        (∑ i ∈ U, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 =>
        not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
      congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and, true_iff]
      exact le_or_gt _ _
    rw [hsp]
    have hL_eq : ∑ i ∈ L, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i = ∑ i ∈ L, p i * Nv i :=
      Finset.sum_congr rfl fun i hi => by
        have hvi1 : v i = 1 := hv_L i (by rw [← hh_cast]; exact (Finset.mem_filter.mp hi).2)
        rw [hvi1, one_zpow, mul_one]
    have hL_nn : 0 ≤ ∑ i ∈ L, p i * Nv i := by
      simpa only [L, Nv, z, hh_cast] using henergy
    have hU_nn : 0 ≤ ∑ i ∈ U, p i * (v i) ^ (-((h : ℤ) + 1)) * Nv i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hp_pos i).le (zpow_nonneg (hv_pos i).le _))
        (by simpa only [Nv, z, hh_cast] using hv_U i (by rw [← hh_cast]; exact (Finset.mem_filter.mp hi).2))
    linarith
  have hwt_pos : 0 < ∑ i : V, p i * (v i) ^ (-(h : ℤ)) :=
    Finset.sum_pos (fun i _ => mul_pos (hp_pos i) (zpow_pos (hv_pos i) _)) Finset.univ_nonempty
  have hδ_nn : 0 ≤ (q : ℝ) * ((∑ i : V, p i) - 1) := by
    dsimp only at hId; nlinarith
  nlinarith

/-! ### 6. Turn 18 Theorem 4 (`§3 (10)`): Exact Covariant Moment Lower Bound for `A3` -/

/-- **Turn 18 Theorem 4 (`dag_turn18_trackB.md`, eq. `(10)`):**
Exact covariant moment lower bound `B_mom ≤ Φ_A3` with exact nonnegative remainder! -/
theorem covariant_moment_exact_remainder {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (p z : V → ℝ) (l : ℝ)
    (hp_pos : ∀ i, 0 < p i) (hz_pos : ∀ i, 0 < z i)
    (hl_pos : 0 < l) (hl_le : ∀ i, l ≤ z i)
    (hmean : ∑ i : V, p i * z i = (∑ i : V, p i) * ((q : ℝ) * (∑ i : V, p i) - 2))
    (hl_lt_μ : l < (q : ℝ) * (∑ i : V, p i) - 2) :
    let h : ℝ := (q : ℝ) - 2
    let P : ℝ := ∑ i : V, p i
    let μ : ℝ := (q : ℝ) * P - 2
    let Vvar : ℝ := ∑ i : V, p i * (z i - μ) ^ 2
    let τ : ℝ := μ + Vvar / (P * (μ - l))
    let Φ : ℝ := 1 - h * ∑ i : V, p i / z i
    let Bmom : ℝ := (2 * (P - 1) - h * Vvar / (l * τ)) / μ
    Φ - Bmom = h * ∑ i : V, p i * ((z i - l) * (z i - τ) ^ 2) / (l * τ ^ 2 * z i) ∧
    Bmom ≤ Φ := by
  intro h P μ Vvar τ Φ Bmom
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by linarith
  have hμ_pos : 0 < μ := lt_trans hl_pos hl_lt_μ
  have hP_pos : 0 < P := by
    by_contra hle; push Not at hle
    have : μ ≤ -2 := by dsimp only [μ]; nlinarith
    linarith
  have hV_nn : 0 ≤ Vvar := Finset.sum_nonneg fun i _ => mul_nonneg (hp_pos i).le (sq_nonneg _)
  have hτ_ge_μ : μ ≤ τ := by
    dsimp only [τ]; linarith [div_nonneg hV_nn (mul_nonneg hP_pos.le (sub_pos.mpr hl_lt_μ).le)]
  have hτ_pos : 0 < τ := lt_of_lt_of_le hμ_pos hτ_ge_μ
  have hdiff_id : Φ - Bmom = h * ∑ i : V, p i * ((z i - l) * (z i - τ) ^ 2) / (l * τ ^ 2 * z i) := by
    -- Algebraic partial fraction: `(z - l)(z - τ)² / (l τ² z) = 1/l - 1/z + (z - 2τ)/τ² + ...`!
    -- Even cleaner: expand `(z - l)(z - τ)² / (l τ² z) = z²/(l τ²) - (l + 2τ) z/(l τ²) + (τ² + 2lτ)/(l τ²) - 1/z`!
    have hpt : ∀ i : V,
        p i * ((z i - l) * (z i - τ) ^ 2) / (l * τ ^ 2 * z i) =
        p i * (z i) ^ 2 / (l * τ ^ 2) - (l + 2 * τ) * (p i * z i) / (l * τ ^ 2) +
        (τ + 2 * l) * p i / (l * τ) - p i / z i := fun i => by
      have hzi : z i ≠ 0 := (hz_pos i).ne'
      field_simp; ring
    have hsum_z2 : ∑ i : V, p i * (z i) ^ 2 = Vvar + P * μ ^ 2 := by
      have hexp : Vvar = (∑ i : V, p i * (z i) ^ 2) - 2 * μ * (∑ i : V, p i * z i) + μ ^ 2 * P := by
        dsimp only [Vvar, P]
        have : ∀ i, p i * (z i - μ) ^ 2 = p i * (z i) ^ 2 - 2 * μ * (p i * z i) + μ ^ 2 * p i := fun _ => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hm' : ∑ i : V, p i * z i = P * μ := hmean
      rw [hm'] at hexp; linarith only [hexp]
    have hV_eq : Vvar = P * (μ - l) * (τ - μ) := by
      have hml : P * (μ - l) ≠ 0 := (mul_pos hP_pos (by linarith only [hl_lt_μ])).ne'
      dsimp only [τ]
      have hmul : P * (μ - l) * (μ + Vvar / (P * (μ - l)) - μ) = Vvar := by
        rw [show μ + Vvar / (P * (μ - l)) - μ = Vvar / (P * (μ - l)) by ring, mul_div_cancel₀ _ hml]
      linarith only [hmul]
    have hsum_rhs : ∑ i : V, p i * ((z i - l) * (z i - τ) ^ 2) / (l * τ ^ 2 * z i) =
        P / μ + Vvar / (l * τ * μ) - ∑ i : V, p i / z i := by
      have hterm : ∑ i : V, (p i * (z i) ^ 2 / (l * τ ^ 2) - (l + 2 * τ) * (p i * z i) / (l * τ ^ 2) +
          (τ + 2 * l) * p i / (l * τ) - p i / z i) =
          (∑ i : V, p i * (z i) ^ 2) / (l * τ ^ 2) -
          (l + 2 * τ) * (∑ i : V, p i * z i) / (l * τ ^ 2) +
          (τ + 2 * l) * P / (l * τ) - ∑ i : V, p i / z i := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
          ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => hpt i, hterm, hsum_z2, hmean]
      have hl_ne : l ≠ 0 := hl_pos.ne'
      have hτ_ne : τ ≠ 0 := hτ_pos.ne'
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      have hden : l * τ ^ 2 * μ ≠ 0 := mul_ne_zero (mul_ne_zero hl_ne (pow_ne_zero 2 hτ_ne)) hμ_ne
      apply mul_right_cancel₀ hden
      have hlhs : ((Vvar + P * μ ^ 2) / (l * τ ^ 2) - (l + 2 * τ) * (P * μ) / (l * τ ^ 2) +
          (τ + 2 * l) * P / (l * τ) - ∑ i : V, p i / z i) * (l * τ ^ 2 * μ) =
          (Vvar + P * μ ^ 2) * μ - (l + 2 * τ) * (P * μ) * μ + (τ + 2 * l) * P * τ * μ -
          (∑ i : V, p i / z i) * (l * τ ^ 2 * μ) := by
        field_simp [hl_ne, hτ_ne]
      have hrhs : (P / μ + Vvar / (l * τ * μ) - ∑ i : V, p i / z i) * (l * τ ^ 2 * μ) =
          P * l * τ ^ 2 + Vvar * τ - (∑ i : V, p i / z i) * (l * τ ^ 2 * μ) := by
        field_simp [hl_ne, hτ_ne, hμ_ne]
      rw [hlhs, hrhs]
      linear_combination (τ - μ) * (-hV_eq)
    have h1_Bmom : 1 - Bmom = h * (P / μ + Vvar / (l * τ * μ)) := by
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      have hl_ne : l ≠ 0 := hl_pos.ne'
      have hτ_ne : τ ≠ 0 := hτ_pos.ne'
      have hden : l * τ * μ ≠ 0 := mul_ne_zero (mul_ne_zero hl_ne hτ_ne) hμ_ne
      apply mul_right_cancel₀ hden
      have hlhs : (1 - Bmom) * (l * τ * μ) = l * τ * (μ - 2 * (P - 1)) + h * Vvar := by
        dsimp only [Bmom]; field_simp [hμ_ne, hl_ne, hτ_ne]; ring
      have hrhs : h * (P / μ + Vvar / (l * τ * μ)) * (l * τ * μ) = l * τ * (h * P) + h * Vvar := by
        field_simp [hμ_ne, hl_ne, hτ_ne]
      rw [hlhs, hrhs]
      have : μ - 2 * (P - 1) = h * P := by dsimp only [μ, h]; ring
      rw [this]
    dsimp only [Φ]; rw [hsum_rhs]; linarith
  have hrem_nn : 0 ≤ h * ∑ i : V, p i * ((z i - l) * (z i - τ) ^ 2) / (l * τ ^ 2 * z i) :=
    mul_nonneg hh_pos.le (Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (hp_pos i).le (mul_nonneg (by linarith [hl_le i]) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg hl_pos.le (sq_nonneg _)) (hz_pos i).le))
  exact ⟨hdiff_id, by linarith⟩

/-- **Turn 18 Theorem 4 Corollary (`B_mom ≥ 0 ⇒ P ≥ 1`):** -/
theorem covariant_moment_nonneg_implies_CH {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (p z : V → ℝ) (l : ℝ)
    (hp_pos : ∀ i, 0 < p i) (hz_pos : ∀ i, 0 < z i)
    (hl_pos : 0 < l) (hl_le : ∀ i, l ≤ z i)
    (hmean : ∑ i : V, p i * z i = (∑ i : V, p i) * ((q : ℝ) * (∑ i : V, p i) - 2))
    (hl_lt_μ : l < (q : ℝ) * (∑ i : V, p i) - 2)
    (hBmom_nn :
      let h : ℝ := (q : ℝ) - 2
      let P : ℝ := ∑ i : V, p i
      let μ : ℝ := (q : ℝ) * P - 2
      let Vvar : ℝ := ∑ i : V, p i * (z i - μ) ^ 2
      let τ : ℝ := μ + Vvar / (P * (μ - l))
      0 ≤ (2 * (P - 1) - h * Vvar / (l * τ)) / μ) :
    1 ≤ ∑ i : V, p i := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < (q : ℝ) - 2 := by linarith
  set P : ℝ := ∑ i : V, p i
  set μ : ℝ := (q : ℝ) * P - 2
  have hμ_pos : 0 < μ := lt_trans hl_pos hl_lt_μ
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ => hp_pos i) Finset.univ_nonempty
  have hΦ_nn : 0 ≤ 1 - ((q : ℝ) - 2) * ∑ i : V, p i / z i :=
    le_trans hBmom_nn (covariant_moment_exact_remainder hq p z l hp_pos hz_pos hl_pos hl_le hmean hl_lt_μ).2
  -- Cauchy–Schwarz: `P^2 ≤ (∑ p_i * z_i) * (∑ p_i / z_i) = P * μ * (∑ p_i / z_i)`, so `P / μ ≤ ∑ p_i / z_i`!
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (p i * z i)) (fun i => Real.sqrt (p i / z i))
  have hlhs : ∑ i : V, Real.sqrt (p i * z i) * Real.sqrt (p i / z i) = P :=
    Finset.sum_congr rfl fun i _ => by
      rw [← Real.sqrt_mul (mul_nonneg (hp_pos i).le (hz_pos i).le),
          show p i * z i * (p i / z i) = (p i) ^ 2 by field_simp [(hz_pos i).ne'],
          Real.sqrt_sq (hp_pos i).le]
  have hr1 : ∑ i : V, (Real.sqrt (p i * z i)) ^ 2 = P * μ := by
    rw [← hmean]; exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (hp_pos i).le (hz_pos i).le)
  have hr2 : ∑ i : V, (Real.sqrt (p i / z i)) ^ 2 = ∑ i : V, p i / z i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (div_nonneg (hp_pos i).le (hz_pos i).le)
  rw [hlhs, hr1, hr2] at hcs
  have hP_le : P ≤ μ * ∑ i : V, p i / z i := by nlinarith
  have hμ_ge : ((q : ℝ) - 2) * P ≤ μ := by nlinarith
  dsimp only [μ] at hμ_ge; nlinarith

end DATG.Turn18_20
