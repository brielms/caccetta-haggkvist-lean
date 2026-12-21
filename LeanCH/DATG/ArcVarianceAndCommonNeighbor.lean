/-
  LeanCH/DATG/ArcVarianceAndCommonNeighbor.lean
  Standalone Lean 4.35 formalization of DATG Batch 4 — Module 9:
  Turn 19 (§§2, 4) & Turn 22 (§§3, 8.3):
    1. Turn 19 Theorem 1 (`(2)`): Exact all-`q` weighted arc-variance identity
       `ε * (P - ∑ p²) + q * ∑ p_i * (ι_i - o_i)² = ∑_{i → j} p_i * p_j * D_{ij}`.
    2. Turn 19 Corollary 1 (`(3)–(4)`): Outregular `q = 3` arc variance and
       unbounded-degree `CH(3)` when every nonempty `U_{ij} = O_i ∩ O_j` has a sink
       (and without regularity when every `U_{ij}` is acyclic).
    3. Turn 22 Theorem 2 (§3): Unbounded-degree `CH(3)` for every `r`-outregular
       `q = 3` digraph where every nonempty `U_{ij}` has `δ⁺(D[U_{ij}]) ≤ 1`,
       plus the corollary covering all `|U_{ij}| ≤ 6`.
    4. Turn 19 §4: Finite group unique-product growth `|C * D| ≥ |C| + |D| - 1`
       and all-`q` vertex-transitive `CH(q)` (`n ≥ q * r + 1`).
    5. Turn 22 Theorem 6 (§8.3): At `q = 3` and `q = 4`, every ordinary `CH(q)`
       counterexample has a vertex `v` whose deletion `D - v` violates
       `SatisfiesThreshold q`.

  Self-contained (`import Mathlib`), 0 `sorry`, 0 `native_decide`, 0 `admit`,
  strict axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

open scoped BigOperators Matrix
open Finset

namespace DATG.ArcVar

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

def gapInd (D : OrientedDigraph V) (i j : V) : ℝ :=
  if j ∈ D.gapSet i then 1 else 0

lemma gapInd_symm (D : OrientedDigraph V) (i j : V) : D.gapInd i j = D.gapInd j i := by
  simp [gapInd, D.gapSet_symm]

/-- Directed walk of length `k` from `u` to `v`. -/
inductive DirWalk (D : OrientedDigraph V) : ℕ → V → V → Prop
  | nil (u : V) : DirWalk D 0 u u
  | cons {k : ℕ} {u w v : V} : w ∈ D.out u → DirWalk D k w v → DirWalk D (k + 1) u v

/-- Girth `> q`: no directed closed walk of length `1 ≤ k ≤ q`. -/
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

/-- Acyclicity on a subset `S`: no positive-length directed closed walk staying inside `S`. -/
def IsAcyclicOn (D : OrientedDigraph V) (S : Finset V) : Prop :=
  ∀ k, 1 ≤ k → ∀ u : S, ¬ (D.induced S).DirWalk k u u

/-- A nonempty finite acyclic set has a sink. -/
lemma exists_sink_of_acyclic {D : OrientedDigraph V} {S : Finset V}
    (hacyc : D.IsAcyclicOn S) (hSne : S.Nonempty) :
    ∃ z ∈ S, D.out z ∩ S = ∅ := by
  by_contra hno; push Not at hno
  have hstep : ∀ u : S, ∃ v : S, v ∈ (D.induced S).out u := fun u => by
    obtain ⟨w, hw⟩ := hno u.1 u.2
    have hw1 : w ∈ D.out u.1 := (Finset.mem_inter.mp hw).1
    have hw2 : w ∈ S := (Finset.mem_inter.mp hw).2
    exact ⟨⟨w, hw2⟩, by simp [hw1]⟩
  choose f hf using hstep
  obtain ⟨u0, hu0⟩ := hSne
  let seq : ℕ → S := fun n => f^[n] ⟨u0, hu0⟩
  have hwalk : ∀ a b : ℕ, a ≤ b → (D.induced S).DirWalk (b - a) (seq a) (seq b) := by
    intro a b hab
    induction hab with
    | refl => simp; exact DirWalk.nil _
    | @step m ham ih =>
      have hsub : m + 1 - a = (m - a) + 1 := Nat.succ_sub ham
      rw [hsub]
      have hwalk_append : ∀ {k1 k2 : ℕ} {x y z : S},
          (D.induced S).DirWalk k1 x y → (D.induced S).DirWalk k2 y z →
          (D.induced S).DirWalk (k1 + k2) x z := by
        intro k1 k2 x y z w1 w2
        induction w1 with
        | nil _ => simpa using w2
        | cons he _ ihw =>
          rename_i k0 _ _ _ _
          rw [show k0 + 1 + k2 = (k0 + k2) + 1 by omega]
          exact DirWalk.cons he (ihw w2)
      have h1 : (D.induced S).DirWalk 1 (seq m) (seq (m + 1)) := by
        have hstep_eq : seq (m + 1) = f (seq m) := Function.iterate_succ_apply' f m ⟨u0, hu0⟩
        rw [hstep_eq]
        exact DirWalk.cons (hf _) (DirWalk.nil _)
      exact hwalk_append ih h1
  have hnotinj : ¬ Function.Injective seq := fun hinj => by
    have hfin : (Set.range seq).Finite := Set.toFinite _
    have huniv : (Set.univ : Set ℕ).Finite := by
      have := hfin.preimage (f := seq) (fun a _ b _ h => hinj h)
      simpa using this
    exact Set.infinite_univ huniv
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hw := hwalk a b hlt.le
  rw [hab] at hw
  exact hacyc (b - a) (by omega) (seq b) hw

/-- Subdigraph obtained by keeping a subset of arcs `out' i ⊆ out i`. -/
def isSubdigraph (D' D : OrientedDigraph V) : Prop :=
  ∀ i, D'.out i ⊆ D.out i

omit [Fintype V] in
lemma walk_mono {D' D : OrientedDigraph V} (hsub : isSubdigraph D' D) {k : ℕ} {u v : V}
    (w : D'.DirWalk k u v) : D.DirWalk k u v := by
  induction w with
  | nil a => exact DirWalk.nil a
  | cons h _ ih => exact DirWalk.cons (hsub _ h) ih

omit [Fintype V] in
lemma qfree_of_subdigraph {q : ℕ} {D' D : OrientedDigraph V}
    (hsub : isSubdigraph D' D) (hQF : D.QFree q) : D'.QFree q :=
  fun k hk1 hkq u hw => hQF k hk1 hkq u (walk_mono hsub hw)

omit [Fintype V] in
/-- Prune every vertex's out-neighborhood to exact cardinality `r`. -/
lemma exists_outregular_subdigraph (D : OrientedDigraph V) {r : ℕ}
    (hdeg : ∀ i, r ≤ (D.out i).card) :
    ∃ D' : OrientedDigraph V, isSubdigraph D' D ∧ ∀ i, (D'.out i).card = r := by
  have hex : ∀ i, ∃ s : Finset V, s ⊆ D.out i ∧ s.card = r := fun i =>
    Finset.exists_subset_card_eq (hdeg i)
  choose g hg_sub hg_card using hex
  refine ⟨⟨g, fun i h => D.loopless i (hg_sub i h),
    fun i j h1 h2 => D.oriented i j (hg_sub i h1) (hg_sub j h2)⟩, hg_sub, hg_card⟩

def outSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.out i, x j
def inSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.inn i, x j
def gapSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.gapSet i, x j
def gapQuad (D : OrientedDigraph V) (x : V → ℝ) : ℝ := ∑ i : V, x i * D.gapSum x i

/-- Vertex partition identity: `x_i + outSum x i + inSum x i + gapSum x i = ∑ x`. -/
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

/-- Double counting on arcs: `∑ i, x i * outSum y i = ∑ j, y j * inSum x j`. -/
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
          refine Finset.sum_congr (by ext i; simp [mem_inn]) fun i _ => ?_
          rw [mul_comm]

/-- Threshold functional `V_D(x; b) = ∑_i (max(0, b - q * outSum x i))^2 + (q / (q - 2)) * gapQuad x`. -/
noncomputable def thresholdV (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) +
    ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x

def SatisfiesThreshold (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ∀ b : ℝ, 0 ≤ b → b ^ 2 ≤ thresholdV q D x b

/-- Adding arcs cannot increase `thresholdV` for nonnegative weights (`q ≥ 3`). -/
lemma thresholdV_antitone_arcs {q : ℕ} (hq : 3 ≤ q) {D' D : OrientedDigraph V}
    (hsub : isSubdigraph D' D) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) {b : ℝ} :
    thresholdV q D x b ≤ thresholdV q D' x b := by
  unfold thresholdV
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 0 ≤ q)
  have hqh : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 2) :=
    div_nonneg hq0 (by have : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le (α := ℝ).mpr hq; linarith)
  have h1 : ∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2 ≤
      ∑ i : V, (max 0 (b - (q : ℝ) * D'.outSum x i)) ^ 2 := Finset.sum_le_sum fun i _ => by
    have hout : D'.outSum x i ≤ D.outSum x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsub i) fun _ _ _ => hx _
    have hmax : max 0 (b - (q : ℝ) * D.outSum x i) ≤ max 0 (b - (q : ℝ) * D'.outSum x i) :=
      max_le_max_left 0 (by nlinarith)
    exact pow_le_pow_left₀ (le_max_left _ _) hmax 2
  have h2 : D.gapQuad x ≤ D'.gapQuad x := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => by
        simp only [mem_gapSet] at hj ⊢
        refine ⟨hj.1, fun h => hj.2.1 (hsub i h), fun h => hj.2.2 (hsub j h)⟩)
      fun _ _ _ => hx _) (hx i)
  linarith [mul_le_mul_of_nonneg_left h2 hqh]

lemma satisfiesThreshold_of_subdigraph {q : ℕ} (hq : 3 ≤ q) {D' D : OrientedDigraph V}
    (hsub : isSubdigraph D' D) (hD : SatisfiesThreshold q D) : SatisfiesThreshold q D' :=
  fun x hx b hb => le_trans (hD x hx b hb) (thresholdV_antitone_arcs hq hsub hx)

end OrientedDigraph

open OrientedDigraph

/-! ### 1. Turn 19 Theorem 1 (`(2)`): Exact All-`q` Weighted Arc-Variance Identity -/

/-- Sum of `p_i * p_j * p(I_i ∩ I_j)` equals sum of `p_i * p_j * p(O_i ∩ O_j)` over all arcs `i → j`.
Both sides count every transitive triple `(a → b, b → c, a → c)` with weight `p_a * p_b * p_c`. -/
lemma sum_common_in_eq_sum_common_out {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (p : V → ℝ) :
    ∑ i : V, ∑ j ∈ D.out i, p i * p j * (∑ k ∈ D.inn i ∩ D.inn j, p k) =
    ∑ i : V, ∑ j ∈ D.out i, p i * p j * (∑ k ∈ D.out i ∩ D.out j, p k) := by
  let ind (a b c : V) : ℝ :=
    if b ∈ D.out a ∧ c ∈ D.out b ∧ c ∈ D.out a then p a * p b * p c else 0
  have hrhs : ∑ i : V, ∑ j ∈ D.out i, p i * p j * (∑ k ∈ D.out i ∩ D.out j, p k) =
      ∑ a : V, ∑ b : V, ∑ c : V, ind a b c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j ∈ D.out i, p i * p j * (∑ k ∈ D.out i ∩ D.out j, p k)
        = ∑ j : V, if j ∈ D.out i then p i * p j * (∑ k ∈ D.out i ∩ D.out j, p k) else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext j; simp
      _ = ∑ j : V, ∑ k : V, ind i j k := Finset.sum_congr rfl fun j _ => by
          by_cases hj : j ∈ D.out i
          · simp only [hj, ite_true, Finset.mul_sum, ind, true_and]
            rw [← Finset.sum_filter]
            congr 1; ext k; simp [and_comm]
          · simp [ind, hj]
  rw [hrhs]
  calc ∑ i : V, ∑ j ∈ D.out i, p i * p j * (∑ k ∈ D.inn i ∩ D.inn j, p k)
      = ∑ i : V, ∑ j : V, ∑ k : V, if j ∈ D.out i ∧ i ∈ D.out k ∧ j ∈ D.out k then p i * p j * p k else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc ∑ j ∈ D.out i, p i * p j * ∑ k ∈ D.inn i ∩ D.inn j, p k
            = ∑ j : V, if j ∈ D.out i then p i * p j * ∑ k ∈ D.inn i ∩ D.inn j, p k else 0 := by
              rw [← Finset.sum_filter]; congr 1; ext j; simp
          _ = ∑ j : V, ∑ k : V, if j ∈ D.out i ∧ i ∈ D.out k ∧ j ∈ D.out k then p i * p j * p k else 0 :=
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : j ∈ D.out i
                · simp only [hj, ite_true, true_and, Finset.mul_sum]
                  rw [← Finset.sum_filter]
                  congr 1; ext k; simp [OrientedDigraph.mem_inn]
                · simp [hj]
    _ = ∑ i : V, ∑ k : V, ∑ j : V, ind k i j :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [ind]
          by_cases h : j ∈ D.out i ∧ i ∈ D.out k ∧ j ∈ D.out k
          · simp [h]; ring
          · have h' : ¬ (i ∈ D.out k ∧ j ∈ D.out i ∧ j ∈ D.out k) := fun ⟨a, b, c⟩ => h ⟨b, a, c⟩
            simp [h, h']
    _ = ∑ k : V, ∑ i : V, ∑ j : V, ind k i j := Finset.sum_comm

/-- **Turn 19 Theorem 1 (`dag_turn19_uhp_datg.md`, eq. `(2)`):**
Exact all-`q` weighted arc-variance identity for any `q`-free oriented digraph (`q ≥ 3`)
with right equalizer `p_i + q * outSum p i = 1`. -/
theorem weighted_arc_variance_identity {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (hQF : D.QFree q)
    (p : V → ℝ) (hBp : ∀ i, p i + (q : ℝ) * D.outSum p i = 1) :
    let P := ∑ i : V, p i
    let ε := 1 - P
    let o := D.outSum p
    let ι := D.inSum p
    let _g := D.gapSum p
    let u (i j : V) := ∑ k ∈ D.out i ∩ D.out j, p k
    let eM (i j : V) := ∑ k ∈ D.gapSet j \ D.inn i, p k
    let Darc (i j : V) := p j - p i + ((q : ℝ) - 3) * (1 - p j) + (q : ℝ) * (u i j - eM i j)
    ε * (P - ∑ i : V, (p i) ^ 2) + (q : ℝ) * ∑ i : V, p i * (ι i - o i) ^ 2 =
      ∑ i : V, ∑ j ∈ D.out i, p i * p j * Darc i j ∧
    ∀ i j : V, Darc i j = ((q : ℝ) - 2) - p i - ((q : ℝ) - 3) * p j - (q : ℝ) * (o j - u i j + eM i j) := by
  intro P ε o ι g u eM Darc
  have hqo : ∀ i, (q : ℝ) * o i = 1 - p i := fun i => by linarith [hBp i]
  constructor
  · -- Key relation on an arc `i → j`: `eM i j = g j - ι i + p(I_i ∩ I_j)`.
    have heM_eq : ∀ i j : V, j ∈ D.out i →
        eM i j = g j - ι i + ∑ k ∈ D.inn i ∩ D.inn j, p k := by
      intro i j hij
      have hdisj_OI : Disjoint (D.out j) (D.inn i) := Finset.disjoint_left.mpr fun k hk1 hk2 =>
        qfree_no_triangle hQF hq hij hk1 (by simpa using hk2)
      have hj_not_I : j ∉ D.inn i := fun h => D.oriented i j hij (by simpa using h)
      have hi_not_I : i ∉ D.inn i := fun h => D.loopless i (by simpa using h)
      have hI_split : D.inn i = (D.inn i ∩ D.gapSet j) ∪ (D.inn i ∩ D.inn j) := by
        ext k; simp only [mem_union, mem_inter, OrientedDigraph.mem_inn, OrientedDigraph.mem_gapSet]
        constructor
        · intro hk
          by_cases hkj : j ∈ D.out k
          · exact Or.inr ⟨hk, hkj⟩
          · refine Or.inl ⟨hk, ?_, ?_, hkj⟩
            · intro h; exact hj_not_I (h ▸ (by simpa using hk))
            · intro h; exact Finset.disjoint_left.mp hdisj_OI h (by simpa using hk)
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      have hdisj_sub : Disjoint (D.inn i ∩ D.gapSet j) (D.inn i ∩ D.inn j) :=
        Finset.disjoint_left.mpr fun k h1 h2 => (mem_gapSet D |>.mp (Finset.mem_inter.mp h1).2).2.2
          (mem_inn D |>.mp (Finset.mem_inter.mp h2).2)
      have hι_eq : ι i = (∑ k ∈ D.inn i ∩ D.gapSet j, p k) + ∑ k ∈ D.inn i ∩ D.inn j, p k := by
        change ∑ k ∈ D.inn i, p k = _
        have h := Finset.sum_union (f := p) hdisj_sub
        rw [← hI_split] at h; exact h
      have hF_split : D.gapSet j = (D.gapSet j \ D.inn i) ∪ (D.inn i ∩ D.gapSet j) := by
        ext k; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      have hg_eq : g j = eM i j + ∑ k ∈ D.inn i ∩ D.gapSet j, p k := by
        change ∑ k ∈ D.gapSet j, p k = _
        have hd_sd : Disjoint (D.gapSet j \ D.inn i) (D.inn i ∩ D.gapSet j) :=
          Finset.disjoint_left.mpr fun k h1 h2 =>
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
        have h := Finset.sum_union (f := p) hd_sd
        rw [← hF_split] at h; exact h
      linarith
    -- Step 1: `∑_{i→j} p_i p_j (eM - u) = ∑_j p_j ι_j (g_j - o_j)`.
    have hsum_eu : ∑ i : V, ∑ j ∈ D.out i, p i * p j * (eM i j - u i j) =
        ∑ j : V, p j * ι j * (g j - o j) := by
      have h1 : ∑ i : V, ∑ j ∈ D.out i, p i * p j * (eM i j - u i j) =
          (∑ i : V, ∑ j ∈ D.out i, p i * p j * g j) -
          (∑ i : V, ∑ j ∈ D.out i, p i * p j * ι i) := by
        have hstep : ∀ i j : V, j ∈ D.out i →
            p i * p j * (eM i j - u i j) =
            p i * p j * g j - p i * p j * ι i +
            (p i * p j * ∑ k ∈ D.inn i ∩ D.inn j, p k - p i * p j * ∑ k ∈ D.out i ∩ D.out j, p k) := by
          intro i j hij; rw [heM_eq i j hij]; ring
        have hcongr : ∑ i : V, ∑ j ∈ D.out i, p i * p j * (eM i j - u i j) =
            ∑ i : V, ∑ j ∈ D.out i, (p i * p j * g j - p i * p j * ι i +
              (p i * p j * ∑ k ∈ D.inn i ∩ D.inn j, p k - p i * p j * ∑ k ∈ D.out i ∩ D.out j, p k)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hstep i j hj
        rw [hcongr]
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        linarith [sum_common_in_eq_sum_common_out D p]
      have h2 : ∑ i : V, ∑ j ∈ D.out i, p i * p j * g j = ∑ j : V, p j * ι j * g j := by
        have := D.sum_out_eq_sum_in p (fun j => p j * g j)
        convert this using 1
        · exact Finset.sum_congr rfl fun i _ => by unfold outSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      have h3 : ∑ i : V, ∑ j ∈ D.out i, p i * p j * ι i = ∑ i : V, p i * ι i * o i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change ∑ j ∈ D.out i, p i * p j * ι i = p i * ι i * ∑ j ∈ D.out i, p j
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, h3, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    -- Step 2: `∑_{i→j} p_i p_j (p_j - p_i) = ∑_i p_i² (ι_i - o_i)`.
    have hsum_dp : ∑ i : V, ∑ j ∈ D.out i, p i * p j * (p j - p i) =
        ∑ i : V, (p i) ^ 2 * (ι i - o i) := by
      have h1 : ∑ i : V, ∑ j ∈ D.out i, p i * p j * p j = ∑ j : V, (p j) ^ 2 * ι j := by
        have := D.sum_out_eq_sum_in p (fun j => (p j) ^ 2)
        convert this using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold outSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ i : V, ∑ j ∈ D.out i, p i * p j * p i = ∑ i : V, (p i) ^ 2 * o i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change ∑ j ∈ D.out i, p i * p j * p i = (p i) ^ 2 * ∑ j ∈ D.out i, p j
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      calc ∑ i : V, ∑ j ∈ D.out i, p i * p j * (p j - p i)
          = (∑ i : V, ∑ j ∈ D.out i, p i * p j * p j) - ∑ i : V, ∑ j ∈ D.out i, p i * p j * p i := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
        _ = ∑ i : V, (p i) ^ 2 * (ι i - o i) := by
            rw [h1, h2, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
    -- Step 3: `∑_{i→j} p_i p_j (1 - p_j) = q * ∑_i p_i ι_i o_i`.
    have hsum_1p : ∑ i : V, ∑ j ∈ D.out i, p i * p j * (1 - p j) =
        (q : ℝ) * ∑ i : V, p i * ι i * o i := by
      have := D.sum_out_eq_sum_in p (fun j => p j * (1 - p j))
      rw [Finset.mul_sum]
      convert this using 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        unfold outSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj := hqo j
        have h1 : (q : ℝ) * (p j * ι j * o j) = p j * ι j * ((q : ℝ) * o j) := by ring
        rw [h1, hj]; ring
    -- Step 4: `q * ∑ p_i ι_i = P - ∑ p_i²`.
    have hq_pi : (q : ℝ) * ∑ i : V, p i * ι i = P - ∑ i : V, (p i) ^ 2 := by
      have h := D.sum_out_eq_sum_in p p
      rw [Finset.mul_sum, show ∑ i : V, (q : ℝ) * (p i * ι i) = (q : ℝ) * ∑ i : V, p i * o i by
        rw [← Finset.mul_sum]; exact congrArg ((q : ℝ) * ·) h.symm]
      rw [Finset.mul_sum]
      have hpt : ∀ i : V, (q : ℝ) * (p i * o i) = p i - (p i) ^ 2 := fun i => by
        linear_combination p i * hqo i
      simp_rw [hpt, Finset.sum_sub_distrib]
      rfl
    -- Combine!
    have hgm : ∀ i : V, g i - ((q : ℝ) - 2) * o i = -ε + o i - ι i := fun i => by
      have hpart := D.partition_sum p i
      have hqo_i := hqo i
      linarith
    have hrhs_expand : ∑ i : V, ∑ j ∈ D.out i, p i * p j * Darc i j =
        (∑ i : V, (p i) ^ 2 * (ι i - o i)) +
        ((q : ℝ) - 3) * (q : ℝ) * (∑ i : V, p i * ι i * o i) -
        (q : ℝ) * (∑ i : V, p i * ι i * (g i - o i)) := by
      have hpt : ∀ i j : V, p i * p j * Darc i j =
          p i * p j * (p j - p i) + ((q : ℝ) - 3) * (p i * p j * (1 - p j)) -
          (q : ℝ) * (p i * p j * (eM i j - u i j)) := fun i j => by dsimp only [Darc]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_dp, hsum_1p, hsum_eu]; ring
    rw [hrhs_expand]
    have hinner : ∑ i : V, p i * (ι i - o i) ^ 2 =
        (∑ i : V, p i * ι i * (ι i - o i)) - (∑ i : V, p i * o i * (ι i - o i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsq_p : ∑ i : V, (p i) ^ 2 * (ι i - o i) =
        ∑ i : V, p i * (ι i - o i) - (q : ℝ) * ∑ i : V, p i * o i * (ι i - o i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hqo i
      have h1 : (p i) ^ 2 = p i * (1 - (q : ℝ) * o i) := by
        rw [sq, show p i = 1 - (q : ℝ) * o i by linarith]
      rw [h1]; ring
    have hsum_diff : ∑ i : V, p i * (ι i - o i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith [D.sum_out_eq_sum_in p p]
    have hcomb : ∑ i : V, p i * ι i * (g i - o i) =
        ((q : ℝ) - 3) * ∑ i : V, p i * ι i * o i - ε * ∑ i : V, p i * ι i -
        ∑ i : V, p i * ι i * (ι i - o i) := by
      have hpt : ∀ i : V, p i * ι i * (g i - o i) =
          ((q : ℝ) - 3) * (p i * ι i * o i) - ε * (p i * ι i) - p i * ι i * (ι i - o i) := fun i => by
        have hg := hgm i
        have h1 : g i - o i = ((q : ℝ) - 3) * o i - ε - (ι i - o i) := by linarith
        rw [h1]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcomb, hsq_p, hsum_diff, hinner]
    have hq_pi' : (q : ℝ) * ∑ i : V, p i * ι i = P - ∑ i : V, (p i) ^ 2 := hq_pi
    linear_combination -ε * hq_pi'
  · intro i j; dsimp only [Darc]; have := hqo j; linarith

/-! ### 2. Turn 19 Corollary 1 (`(3)–(4)`) & Turn 22 Theorem 2 (§3) -/

/-- Exact outregular `q = 3` arc-variance equality (`dag_turn19_uhp_datg.md`, eq. `(3)`). -/
theorem outregular_arc_variance_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (hQF : D.QFree 3) {r : ℕ} (hr : 0 < r)
    (hreg : ∀ i, (D.out i).card = r) :
    ((Fintype.card V : ℝ) * (r : ℝ) * (3 * (r : ℝ) + 1 - (Fintype.card V : ℝ))) +
      ∑ i : V, (((D.inn i).card : ℝ) - (r : ℝ)) ^ 2 =
    ∑ i : V, ∑ j ∈ D.out i,
      (((D.out i ∩ D.out j).card : ℝ) - ((D.gapSet j \ D.inn i).card : ℝ)) := by
  set c : ℝ := 1 / (1 + 3 * (r : ℝ))
  have hc_pos : 0 < c := by positivity
  have hBp : ∀ i : V, c + (3 : ℝ) * D.outSum (fun _ => c) i = 1 := fun i => by
    unfold OrientedDigraph.outSum
    rw [Finset.sum_const, hreg i, nsmul_eq_mul]
    dsimp only [c]; field_simp
  have hId := (weighted_arc_variance_identity (q := 3) le_rfl D hQF (fun _ => c) hBp).1
  have hmul : (1 + 3 * (r : ℝ)) ^ 3 / 3 *
      ((1 - ∑ _i : V, c) * ((∑ _i : V, c) - ∑ _i : V, c ^ 2) +
        3 * ∑ i : V, c * (D.inSum (fun _ => c) i - D.outSum (fun _ => c) i) ^ 2) =
      (1 + 3 * (r : ℝ)) ^ 3 / 3 *
      ∑ i : V, ∑ j ∈ D.out i, c * c *
        (c - c + ((3 : ℝ) - 3) * (1 - c) +
          3 * ((∑ _k ∈ D.out i ∩ D.out j, c) - ∑ _k ∈ D.gapSet j \ D.inn i, c)) :=
    congrArg (((1 + 3 * (r : ℝ)) ^ 3 / 3) * ·) hId
  have hhc : (1 + 3 * (r : ℝ)) * c = 1 := by dsimp only [c]; field_simp
  have hP : ∑ _i : V, c = (Fintype.card V : ℝ) * c := by simp
  have hP2 : ∑ _i : V, c ^ 2 = (Fintype.card V : ℝ) * c ^ 2 := by simp
  have hin : ∀ i : V, D.inSum (fun _ => c) i = ((D.inn i).card : ℝ) * c := fun i => by
    unfold OrientedDigraph.inSum; simp
  have hout : ∀ i : V, D.outSum (fun _ => c) i = (r : ℝ) * c := fun i => by
    unfold OrientedDigraph.outSum; simp [hreg i]
  have hr_ne : (1 + 3 * (r : ℝ)) ≠ 0 := by positivity
  simp only [hP, hP2, hin, hout, Finset.sum_const, nsmul_eq_mul, sub_self, zero_add, zero_mul] at hmul
  have hlhs : (1 + 3 * (r : ℝ)) ^ 3 / 3 *
      ((1 - (Fintype.card V : ℝ) * c) * ((Fintype.card V : ℝ) * c - (Fintype.card V : ℝ) * c ^ 2) +
        3 * ∑ i : V, c * (((D.inn i).card : ℝ) * c - (r : ℝ) * c) ^ 2) =
      (Fintype.card V : ℝ) * (r : ℝ) * (3 * (r : ℝ) + 1 - (Fintype.card V : ℝ)) +
        ∑ i : V, (((D.inn i).card : ℝ) - (r : ℝ)) ^ 2 := by
    have hsum : ∑ i : V, c * (((D.inn i).card : ℝ) * c - (r : ℝ) * c) ^ 2 =
        c ^ 3 * ∑ i : V, (((D.inn i).card : ℝ) - (r : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]; dsimp only [c]; field_simp; ring
  have hrhs : (1 + 3 * (r : ℝ)) ^ 3 / 3 *
      ∑ i : V, ∑ j ∈ D.out i, c * c * (3 * (((D.out i ∩ D.out j).card : ℝ) * c -
        ((D.gapSet j \ D.inn i).card : ℝ) * c)) =
      ∑ i : V, ∑ j ∈ D.out i,
        (((D.out i ∩ D.out j).card : ℝ) - ((D.gapSet j \ D.inn i).card : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]; field_simp
  linarith [hmul, hlhs, hrhs]

/-- On an arc `i → j` in an `r`-outregular `3`-free digraph, every `k ∈ U_{ij}` has
`|U_{ij}| - |E^-_{ij}| ≤ |O_k ∩ U_{ij}|`! -/
lemma arc_deficit_le_internal_outdeg {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (hQF : D.QFree 3) {r : ℕ} (hreg : ∀ i, (D.out i).card = r)
    {i j k : V} (_hij : j ∈ D.out i) (hk : k ∈ D.out i ∩ D.out j) :
    ((D.out i ∩ D.out j).card : ℤ) - ((D.gapSet j \ D.inn i).card : ℤ) ≤
      ((D.out k ∩ (D.out i ∩ D.out j)).card : ℤ) := by
  have hk_i : k ∈ D.out i := (Finset.mem_inter.mp hk).1
  have hk_j : k ∈ D.out j := (Finset.mem_inter.mp hk).2
  have hsub : D.out k \ D.out j ⊆ D.gapSet j \ D.inn i := fun w hw => by
    have hwk : w ∈ D.out k := (Finset.mem_sdiff.mp hw).1
    have hwnj : w ∉ D.out j := (Finset.mem_sdiff.mp hw).2
    refine Finset.mem_sdiff.mpr ⟨(mem_gapSet D).mpr ⟨?_, hwnj, ?_⟩, ?_⟩
    · intro h; exact D.oriented j k hk_j (h ▸ hwk)
    · intro h; exact qfree_no_triangle hQF le_rfl hk_j hwk h
    · intro h; exact qfree_no_triangle hQF le_rfl (by simpa using h) hk_i hwk
  have hsub_j : D.out k ∩ D.out j ⊆ D.out j \ (D.out i ∩ D.out j) ∪ (D.out k ∩ (D.out i ∩ D.out j)) := by
    intro w hw
    have h1 := (Finset.mem_inter.mp hw).1
    have h2 := (Finset.mem_inter.mp hw).2
    by_cases hwi : w ∈ D.out i
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, Finset.mem_inter.mpr ⟨hwi, h2⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2, fun h => hwi (Finset.mem_inter.mp h).1⟩)
  have hU_sub : D.out i ∩ D.out j ⊆ D.out j := Finset.inter_subset_right
  have hc1 : (D.out k).card = (D.out k ∩ D.out j).card + (D.out k \ D.out j).card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hc2 : (D.out k \ D.out j).card ≤ (D.gapSet j \ D.inn i).card := Finset.card_le_card hsub
  have hc3 : (D.out k ∩ D.out j).card ≤
      (D.out j \ (D.out i ∩ D.out j)).card + (D.out k ∩ (D.out i ∩ D.out j)).card :=
    le_trans (Finset.card_le_card hsub_j) (Finset.card_union_le _ _)
  have hc4 : (D.out j \ (D.out i ∩ D.out j)).card + (D.out i ∩ D.out j).card = (D.out j).card := by
    rw [Finset.card_sdiff_add_card_eq_card hU_sub]
  rw [hreg k] at hc1; rw [hreg j] at hc4
  omega

/-- **Turn 22 Theorem 2 (`dag_turn22_uhp_datg.md`, §3):**
For every `r`-outregular `3`-free oriented digraph (`r > 0`), if every nonempty
`U_{ij} = O_i ∩ O_j` has minimum internal out-degree `δ⁺(U_{ij}) ≤ 1`, then `n ≥ 3 * r + 1`! -/
theorem CH3_of_outregular_common_neighbor_minOutDeg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : OrientedDigraph V) (hQF : D.QFree 3) {r : ℕ} (hr : 0 < r)
    (hreg : ∀ i, (D.out i).card = r)
    (hmin1 : ∀ i j, j ∈ D.out i → (D.out i ∩ D.out j).Nonempty →
      ∃ k ∈ D.out i ∩ D.out j, (D.out k ∩ (D.out i ∩ D.out j)).card ≤ 1) :
    3 * r + 1 ≤ Fintype.card V := by
  by_contra hlt; push Not at hlt
  have hvar := outregular_arc_variance_q3 D hQF hr hreg
  have hs_le1 : ∀ i j, j ∈ D.out i →
      ((D.out i ∩ D.out j).card : ℝ) - ((D.gapSet j \ D.inn i).card : ℝ) ≤ 1 := by
    intro i j hij
    by_cases hne : (D.out i ∩ D.out j).Nonempty
    · obtain ⟨k, hk, hk1⟩ := hmin1 i j hij hne
      have h := arc_deficit_le_internal_outdeg D hQF hreg hij hk
      exact_mod_cast (by omega : ((D.out i ∩ D.out j).card : ℤ) - ((D.gapSet j \ D.inn i).card : ℤ) ≤ 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      simp only [Nat.cast_zero, zero_sub]
      linarith [Nat.cast_nonneg (α := ℝ) (D.gapSet j \ D.inn i).card]
  have hsum_le : ∑ i : V, ∑ j ∈ D.out i,
      (((D.out i ∩ D.out j).card : ℝ) - ((D.gapSet j \ D.inn i).card : ℝ)) ≤
      (Fintype.card V : ℝ) * (r : ℝ) := by
    calc _ ≤ ∑ i : V, ∑ _j ∈ D.out i, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hs_le1 i j hj
      _ = (Fintype.card V : ℝ) * (r : ℝ) := by simp [hreg]
  have hord_ge : (Fintype.card V : ℝ) * (r : ℝ) ≤
      (Fintype.card V : ℝ) * (r : ℝ) * (3 * (r : ℝ) + 1 - (Fintype.card V : ℝ)) := by
    have : (1 : ℝ) ≤ 3 * (r : ℝ) + 1 - (Fintype.card V : ℝ) := by
      have : (Fintype.card V : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast (by omega : Fintype.card V ≤ 3 * r)
      linarith
    have hnr : 0 ≤ (Fintype.card V : ℝ) * (r : ℝ) := by positivity
    nlinarith
  have hsq_nn : 0 ≤ ∑ i : V, (((D.inn i).card : ℝ) - (r : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnr_pos : 0 < (Fintype.card V : ℝ) * (r : ℝ) := by
    exact_mod_cast Nat.mul_pos Fintype.card_pos hr
  -- Force equality everywhere!
  have hn_eq : Fintype.card V = 3 * r := by
    by_contra hne
    have : (Fintype.card V : ℝ) ≤ 3 * (r : ℝ) - 1 := by
      have h1 : (Fintype.card V : ℝ) ≤ ((3 * r - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * r)] at h1; push_cast at h1; exact h1
    nlinarith
  have hsum_eq : ∑ i : V, ∑ j ∈ D.out i,
      (((D.out i ∩ D.out j).card : ℝ) - ((D.gapSet j \ D.inn i).card : ℝ)) =
      (Fintype.card V : ℝ) * (r : ℝ) := by nlinarith
  have hs_eq1 : ∀ i j, j ∈ D.out i →
      ((D.out i ∩ D.out j).card : ℤ) - ((D.gapSet j \ D.inn i).card : ℤ) = 1 := by
    intro i j hij
    have hzero : ∑ a : V, ∑ b ∈ D.out a,
        (1 - (((D.out a ∩ D.out b).card : ℝ) - ((D.gapSet b \ D.inn a).card : ℝ))) = 0 := by
      have h1 : ∀ a : V, ∑ b ∈ D.out a,
          (1 - (((D.out a ∩ D.out b).card : ℝ) - ((D.gapSet b \ D.inn a).card : ℝ))) =
          (r : ℝ) - ∑ b ∈ D.out a, (((D.out a ∩ D.out b).card : ℝ) - ((D.gapSet b \ D.inn a).card : ℝ)) :=
        fun a => by rw [Finset.sum_sub_distrib, Finset.sum_const, hreg a, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hsum_eq]
      ring
    have hnn_term : ∀ a b, b ∈ D.out a →
        0 ≤ 1 - (((D.out a ∩ D.out b).card : ℝ) - ((D.gapSet b \ D.inn a).card : ℝ)) :=
      fun a b hab => by linarith [hs_le1 a b hab]
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b hb => hnn_term a b hb)).mp hzero i (mem_univ i)
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => hnn_term i b hb)).mp hrow j hij
    have hR : ((D.out i ∩ D.out j).card : ℝ) - ((D.gapSet j \ D.inn i).card : ℝ) = 1 := by linarith
    have hRC : ((((D.out i ∩ D.out j).card : ℤ) - ((D.gapSet j \ D.inn i).card : ℤ) : ℤ) : ℝ) = (1 : ℤ) := by
      push_cast; linarith
    exact Int.cast_injective hRC
  -- Every `U_{ij}` is nonempty!
  have hU_ne : ∀ i j, j ∈ D.out i → (D.out i ∩ D.out j).Nonempty := fun i j hij => by
    by_contra hemp
    have h0 := hs_eq1 i j hij
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty] at h0
    change (0 : ℤ) - ((D.gapSet j \ D.inn i).card : ℤ) = 1 at h0
    omega
  -- Choose a globally smallest `U_{i0, j0}` among all arcs `i → j`.
  let arcs : Finset (V × V) := univ.filter fun e => e.2 ∈ D.out e.1
  have harcs_ne : arcs.Nonempty := by
    obtain ⟨i0⟩ := ‹Nonempty V›
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by rw [hreg i0]; exact hr)
    exact ⟨(i0, j0), Finset.mem_filter.mpr ⟨mem_univ _, hj0⟩⟩
  obtain ⟨⟨i0, j0⟩, hmin_mem, hmin_card⟩ :=
    arcs.exists_min_image (fun e => (D.out e.1 ∩ D.out e.2).card) harcs_ne
  have hi0j0 : j0 ∈ D.out i0 := (Finset.mem_filter.mp hmin_mem).2
  set a := (D.out i0 ∩ D.out j0).card
  obtain ⟨k, hk_U, hk_deg1⟩ := hmin1 i0 j0 hi0j0 (hU_ne i0 j0 hi0j0)
  have hk_i0 : k ∈ D.out i0 := (Finset.mem_inter.mp hk_U).1
  have hk_j0 : k ∈ D.out j0 := (Finset.mem_inter.mp hk_U).2
  have ha_pos : 0 < a := Finset.card_pos.mpr ⟨k, hk_U⟩
  -- `k` has `1` exit in `U`, `r - a` in `O_{j0} \ U`, `a - 1` in `E^-_{i0, j0}`.
  have hs_k : ((D.out i0 ∩ D.out j0).card : ℤ) - ((D.gapSet j0 \ D.inn i0).card : ℤ) = 1 :=
    hs_eq1 i0 j0 hi0j0
  have hk_eq1 : (D.out k ∩ (D.out i0 ∩ D.out j0)).card = 1 := by
    have := arc_deficit_le_internal_outdeg D hQF hreg hi0j0 hk_U
    omega
  have hsub_ext : D.out k \ D.out j0 ⊆ D.gapSet j0 \ D.inn i0 := fun w hw => by
    have hwk := (Finset.mem_sdiff.mp hw).1
    have hwnj := (Finset.mem_sdiff.mp hw).2
    refine Finset.mem_sdiff.mpr ⟨(mem_gapSet D).mpr ⟨?_, hwnj, ?_⟩, ?_⟩
    · intro h; exact D.oriented j0 k hk_j0 (h ▸ hwk)
    · intro h; exact qfree_no_triangle hQF le_rfl hk_j0 hwk h
    · intro h; exact qfree_no_triangle hQF le_rfl (by simpa using h) hk_i0 hwk
  have hU_sub : D.out i0 ∩ D.out j0 ⊆ D.out j0 := Finset.inter_subset_right
  have hc_split : (D.out k ∩ D.out j0).card + (D.out k \ D.out j0).card = r := by
    rw [Finset.card_inter_add_card_sdiff, hreg k]
  have hc_j_split : (D.out j0 \ (D.out i0 ∩ D.out j0)).card + a = r := by
    rw [Finset.card_sdiff_add_card_eq_card hU_sub]
    exact hreg j0
  have hc_int_le : (D.out k ∩ D.out j0).card ≤
      (D.out j0 \ (D.out i0 ∩ D.out j0)).card + (D.out k ∩ (D.out i0 ∩ D.out j0)).card := by
    have hsub : D.out k ∩ D.out j0 ⊆
        D.out j0 \ (D.out i0 ∩ D.out j0) ∪ (D.out k ∩ (D.out i0 ∩ D.out j0)) := fun w hw => by
      have h1 := (Finset.mem_inter.mp hw).1
      have h2 := (Finset.mem_inter.mp hw).2
      by_cases hwi : w ∈ D.out i0
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, Finset.mem_inter.mpr ⟨hwi, h2⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2, fun h => hwi (Finset.mem_inter.mp h).1⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_ext : (D.out k \ D.out j0).card ≤ (D.gapSet j0 \ D.inn i0).card :=
    Finset.card_le_card hsub_ext
  -- Exact size of `U' = U_{j0, k}` is `r - a + 1`.
  have hU'_card : (D.out j0 ∩ D.out k).card = r - a + 1 := by
    rw [Finset.inter_comm]
    omega
  -- Pick `v ∈ U'` with `(D.out v ∩ U').card ≤ 1`.
  obtain ⟨v, hv_U', hv_deg1⟩ := hmin1 j0 k hk_j0 (hU_ne j0 k hk_j0)
  have hv_j0 : v ∈ D.out j0 := (Finset.mem_inter.mp hv_U').1
  have hv_k : v ∈ D.out k := (Finset.mem_inter.mp hv_U').2
  -- By minimality of `a`, `|O_v ∩ O_{j0}| ≥ a`.
  have hv_min : a ≤ (D.out j0 ∩ D.out v).card :=
    hmin_card (j0, v) (Finset.mem_filter.mpr ⟨mem_univ _, hv_j0⟩)
  -- `O_{j0} \ U'` has size `a - 1` and contains `k`, which is NOT in `O_v` (since `k → v`)!
  have hU'_sub : D.out j0 ∩ D.out k ⊆ D.out j0 := Finset.inter_subset_left
  have hk_in_diff : k ∈ D.out j0 \ (D.out j0 ∩ D.out k) :=
    Finset.mem_sdiff.mpr ⟨hk_j0, fun h => D.loopless k (Finset.mem_inter.mp h).2⟩
  have hk_not_Ov : k ∉ D.out v := fun h => D.oriented k v hv_k h
  have hsub_v : D.out j0 ∩ D.out v ⊆
      (D.out v ∩ (D.out j0 ∩ D.out k)) ∪ ((D.out j0 \ (D.out j0 ∩ D.out k)).erase k) := fun w hw => by
    have h1 := (Finset.mem_inter.mp hw).1
    have h2 := (Finset.mem_inter.mp hw).2
    by_cases hwk : w ∈ D.out k
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, Finset.mem_inter.mpr ⟨h1, hwk⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hk_not_Ov (h ▸ h2), ?_⟩)
      exact Finset.mem_sdiff.mpr ⟨h1, fun h => hwk (Finset.mem_inter.mp h).2⟩
  have hle_v := le_trans (Finset.card_le_card hsub_v) (Finset.card_union_le _ _)
  have hcard_diff_erase : ((D.out j0 \ (D.out j0 ∩ D.out k)).erase k).card =
      (D.out j0 \ (D.out j0 ∩ D.out k)).card - 1 := Finset.card_erase_of_mem hk_in_diff
  have hcard_diff : (D.out j0 \ (D.out j0 ∩ D.out k)).card + (D.out j0 ∩ D.out k).card = r := by
    rw [Finset.card_sdiff_add_card_eq_card hU'_sub, hreg j0]
  have ha_le_r : a ≤ r := by
    have := Finset.card_le_card hU_sub; rwa [hreg j0] at this
  have hcard_diff_eq : (D.out j0 \ (D.out j0 ∩ D.out k)).card = a - 1 := by omega
  have hcard_erase_eq : ((D.out j0 \ (D.out j0 ∩ D.out k)).erase k).card = a - 2 := by
    rw [hcard_diff_erase, hcard_diff_eq]; omega
  have hU'_le_r : (D.out j0 ∩ D.out k).card ≤ r := by
    have := Finset.card_le_card hU'_sub; rwa [hreg j0] at this
  have ha_ge2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    have hU'_eq_r : (D.out j0 ∩ D.out k).card = r := by omega
    have hsub_empty : (D.out j0 \ (D.out j0 ∩ D.out k)).card = 0 := by omega
    have hk_pos : 0 < (D.out j0 \ (D.out j0 ∩ D.out k)).card := Finset.card_pos.mpr ⟨k, hk_in_diff⟩
    omega
  rw [hcard_erase_eq] at hle_v
  omega

/-- **Turn 19 Corollary 1 (`CH(3)` with adjacent common-neighbor sinks):** -/
theorem CH3_of_outregular_common_neighbor_sinks {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : OrientedDigraph V) (hQF : D.QFree 3) {r : ℕ} (hr : 0 < r)
    (hreg : ∀ i, (D.out i).card = r)
    (hsinks : ∀ i j, j ∈ D.out i → (D.out i ∩ D.out j).Nonempty →
      ∃ k ∈ D.out i ∩ D.out j, D.out k ∩ (D.out i ∩ D.out j) = ∅) :
    3 * r + 1 ≤ Fintype.card V :=
  CH3_of_outregular_common_neighbor_minOutDeg_le_one D hQF hr hreg fun i j hij hne =>
    let ⟨k, hk, hemp⟩ := hsinks i j hij hne
    ⟨k, hk, by rw [hemp]; simp⟩

/-- **Turn 19 Corollary 1 (nonregular `CH(3)` with acyclic common out-neighborhoods):** -/
theorem CH3_of_common_neighbor_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : OrientedDigraph V) (hQF : D.QFree 3) {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ i, r ≤ (D.out i).card)
    (hacyc : ∀ i j, j ∈ D.out i → D.IsAcyclicOn (D.out i ∩ D.out j)) :
    3 * r + 1 ≤ Fintype.card V := by
  obtain ⟨D', hsub, hreg⟩ := D.exists_outregular_subdigraph hdeg
  apply CH3_of_outregular_common_neighbor_sinks D' (OrientedDigraph.qfree_of_subdigraph hsub hQF) hr hreg
  intro i j hij hne
  have hsubU : D'.out i ∩ D'.out j ⊆ D.out i ∩ D.out j :=
    Finset.inter_subset_inter (hsub i) (hsub j)
  have hacyc' : D'.IsAcyclicOn (D'.out i ∩ D'.out j) := fun k hk u hw => by
    have hlift : ∀ {m : ℕ} {a b : ↥(D'.out i ∩ D'.out j)},
        (D'.induced (D'.out i ∩ D'.out j)).DirWalk m a b →
        (D.induced (D.out i ∩ D.out j)).DirWalk m ⟨a.1, hsubU a.2⟩ ⟨b.1, hsubU b.2⟩ := by
      intro m a b w
      induction w with
      | nil x => exact OrientedDigraph.DirWalk.nil _
      | cons he _ ih =>
        exact OrientedDigraph.DirWalk.cons (by simpa using hsub _ (by simpa using he)) ih
    exact hacyc i j (hsub i hij) k hk ⟨u.1, hsubU u.2⟩ (hlift hw)
  exact D'.exists_sink_of_acyclic hacyc' hne

/-- Any nonempty `3`-free oriented digraph with `∀ i, d ≤ |O_i|` (`d > 0`) has `2 * n ≥ 5 * d + 3`. -/
lemma three_free_card_ge_five_halves {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (hQF : D.QFree 3) {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ i, d ≤ (D.out i).card) :
    5 * d + 3 ≤ 2 * Fintype.card V := by
  obtain ⟨D', hsub, hreg⟩ := D.exists_outregular_subdigraph hdeg
  have hQF' := OrientedDigraph.qfree_of_subdigraph hsub hQF
  -- Some vertex `i` has in-degree `≥ d` (since average in-degree is `d`).
  have hsum_in : ∑ i : V, (D'.inn i).card = Fintype.card V * d := by
    have h := D'.sum_out_eq_sum_in (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    unfold OrientedDigraph.outSum OrientedDigraph.inSum at h
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hreg] at h
    exact_mod_cast h.symm
  obtain ⟨i, _, hi_in⟩ := Finset.exists_le_of_sum_le (s := univ) (f := fun _ => d)
    (g := fun i => (D'.inn i).card) Finset.univ_nonempty (by simp [hsum_in])
  -- Inside `O_i` (size `d`), average out-degree is `< d / 2`, so some `j ∈ O_i` has `|O_j ∩ O_i| ≤ (d - 1) / 2`.
  have hsum_Oi : 2 * ∑ j ∈ D'.out i, (D'.out j ∩ D'.out i).card ≤ d * (d - 1) := by
    have hsum_pair : ∑ j ∈ D'.out i, (D'.out j ∩ D'.out i).card =
        ∑ p ∈ (D'.out i).offDiag, if p.2 ∈ D'.out p.1 then 1 else 0 := by
      symm
      have hcard_eq : (∑ p ∈ (D'.out i).offDiag, if p.2 ∈ D'.out p.1 then 1 else 0) =
          ∑ j ∈ D'.out i, ∑ k ∈ D'.out i, if k ∈ D'.out j then 1 else 0 := by
        calc ∑ p ∈ (D'.out i).offDiag, (if p.2 ∈ D'.out p.1 then 1 else 0)
            = ∑ p ∈ D'.out i ×ˢ D'.out i, if p.2 ∈ D'.out p.1 then 1 else 0 :=
              Finset.sum_subset (fun p hp => by
                have h := Finset.mem_offDiag.mp hp
                exact Finset.mem_product.mpr ⟨h.1, h.2.1⟩) fun p hp hno => by
                simp only [Finset.mem_product, Finset.mem_offDiag, not_and, not_not] at hp hno
                have heq : p.1 = p.2 := hno hp.1 hp.2
                rw [heq]; simp [D'.loopless p.2]
          _ = ∑ j ∈ D'.out i, ∑ k ∈ D'.out i, if k ∈ D'.out j then 1 else 0 :=
              Finset.sum_product _ _ _
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext k; simp [and_comm]
    have hpair : ∑ p ∈ (D'.out i).offDiag,
        ((if p.2 ∈ D'.out p.1 then 1 else 0) + (if p.1 ∈ D'.out p.2 then 1 else 0)) ≤
        ((D'.out i).offDiag).card := by
      calc _ ≤ ∑ _p ∈ (D'.out i).offDiag, 1 := Finset.sum_le_sum fun p _ => by
            split_ifs with h1 h2
            · exact absurd h2 (D'.oriented p.1 p.2 h1)
            · omega
            · omega
            · omega
        _ = ((D'.out i).offDiag).card := by simp
    have hsym : ∑ p ∈ (D'.out i).offDiag, (if p.1 ∈ D'.out p.2 then 1 else 0) =
        ∑ p ∈ (D'.out i).offDiag, (if p.2 ∈ D'.out p.1 then 1 else 0) :=
      Finset.sum_bij (fun p _ => p.swap)
        (fun p hp => by simp only [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun p hp => ⟨p.swap, by simp only [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩, Prod.swap_swap p⟩)
        (fun _ _ => rfl)
    have hcard_off : ((D'.out i).offDiag).card = d * (d - 1) := by
      rw [Finset.offDiag_card, hreg i]
      cases d with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
    rw [Finset.sum_add_distrib, hsym] at hpair
    rw [hsum_pair]; linarith
  have hOi_ne : (D'.out i).Nonempty := Finset.card_pos.mp (by rw [hreg i]; exact hd)
  obtain ⟨j, hj, hj_min⟩ := (D'.out i).exists_min_image (fun j => (D'.out j ∩ D'.out i).card) hOi_ne
  have hj_le : 2 * (D'.out j ∩ D'.out i).card ≤ d - 1 := by
    have h1 : d * (D'.out j ∩ D'.out i).card ≤ ∑ k ∈ D'.out i, (D'.out k ∩ D'.out i).card := by
      calc d * (D'.out j ∩ D'.out i).card
          = ∑ _k ∈ D'.out i, (D'.out j ∩ D'.out i).card := by simp [hreg i]
        _ ≤ _ := Finset.sum_le_sum fun k hk => hj_min k hk
    nlinarith
  -- `O_j \ O_i` is disjoint from `{i} ∪ O_i ∪ I_i`!
  have hdisj_1 : Disjoint ({i} : Finset V) (D'.out i) := by simp [D'.loopless i]
  have hdisj_2 : Disjoint ({i} ∪ D'.out i) (D'.inn i) := Finset.disjoint_left.mpr fun w h1 h2 => by
    simp only [mem_union, mem_singleton, OrientedDigraph.mem_inn] at h1 h2
    rcases h1 with rfl | h1
    · exact D'.loopless w h2
    · exact D'.oriented i w h1 h2
  have hdisj_3 : Disjoint ({i} ∪ D'.out i ∪ D'.inn i) (D'.out j \ D'.out i) :=
    Finset.disjoint_left.mpr fun w h1 h2 => by
      simp only [mem_union, mem_singleton, OrientedDigraph.mem_inn, mem_sdiff] at h1 h2
      rcases h1 with (rfl | h1) | h1
      · exact D'.oriented w j hj h2.1
      · exact h2.2 h1
      · exact qfree_no_triangle hQF' le_rfl hj h2.1 h1
  have hle_univ := Finset.card_le_univ ({i} ∪ D'.out i ∪ D'.inn i ∪ (D'.out j \ D'.out i))
  rw [Finset.card_union_of_disjoint hdisj_3, Finset.card_union_of_disjoint hdisj_2,
      Finset.card_union_of_disjoint hdisj_1, Finset.card_singleton, hreg i] at hle_univ
  have hj_split : (D'.out j ∩ D'.out i).card + (D'.out j \ D'.out i).card = d := by
    rw [Finset.card_inter_add_card_sdiff, hreg j]
  have hI_card : d ≤ (D'.inn i).card := hi_in
  have hj_le_d : (D'.out j ∩ D'.out i).card ≤ d := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := D'.out j) (s₂ := D'.out i))
    rwa [hreg j] at this
  omega

/-- **Turn 22 Theorem 2 Corollary:** Every `r`-outregular `q = 3` digraph (`r > 0`) with
`|O_i ∩ O_j| ≤ 6` on every arc `i → j` satisfies `n ≥ 3 * r + 1`! -/
theorem CH3_of_outregular_common_neighbor_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : OrientedDigraph V) (hQF : D.QFree 3) {r : ℕ} (hr : 0 < r)
    (hreg : ∀ i, (D.out i).card = r)
    (hcard6 : ∀ i j, j ∈ D.out i → (D.out i ∩ D.out j).card ≤ 6) :
    3 * r + 1 ≤ Fintype.card V := by
  apply CH3_of_outregular_common_neighbor_minOutDeg_le_one D hQF hr hreg
  intro i j hij hne
  by_contra hno; push Not at hno
  set U := D.out i ∩ D.out j
  have : Nonempty U := hne.to_subtype
  have hdeg2 : ∀ k : U, 2 ≤ ((D.induced U).out k).card := fun k => by
    have hcard : ((D.induced U).out k).card = (D.out k.1 ∩ U).card := by
      have hbij : ((D.induced U).out k).image Subtype.val = D.out k.1 ∩ U := by
        ext w; simp only [mem_image, OrientedDigraph.mem_out_induced, mem_inter]
        exact ⟨fun ⟨a, ha, heq⟩ => ⟨heq ▸ ha, heq ▸ a.2⟩, fun ⟨h1, h2⟩ => ⟨⟨w, h2⟩, h1, rfl⟩⟩
      rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard]; exact hno k.1 k.2
  have hge := three_free_card_ge_five_halves (D.induced U) (OrientedDigraph.qfree_induced hQF U) (by omega) hdeg2
  have hU_eq : Fintype.card U = U.card := Fintype.card_coe U
  have hle6 : U.card ≤ 6 := hcard6 i j hij
  have hge' : 13 ≤ 2 * U.card := by rw [← hU_eq]; linarith
  omega

/-! ### 3. Turn 19 §4: Finite Group Unique-Product Growth & All-`q` Vertex-Transitive `CH(q)` -/

/-- **Turn 19 §4 (unique-product growth in a finite group):**
If `C, D ⊆ G` are subsets of a finite group with `1 ∈ C`, `1 ∈ D`, and `C ∩ D⁻¹ = {1}`,
then `|C * D| ≥ |C| + |D| - 1`. -/
theorem finite_group_unique_product_growth {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (C D : Finset G) (h1C : (1 : G) ∈ C) (h1D : (1 : G) ∈ D)
    (huniq : C ∩ D.image Inv.inv = {1}) :
    C.card + D.card - 1 ≤ (C.image₂ (· * ·) D).card := by
  classical
  by_contra hfail
  -- Among counterexamples of the same product size (or bounded by `|G|`), maximize `|C| + |D|`, then `|C|`.
  let good (p : Finset G × Finset G) : Prop :=
    (1 : G) ∈ p.1 ∧ (1 : G) ∈ p.2 ∧ p.1 ∩ p.2.image Inv.inv = {1} ∧
      (p.1.image₂ (· * ·) p.2).card < p.1.card + p.2.card - 1
  let score (p : Finset G × Finset G) : ℕ :=
    (p.1.card + p.2.card) * (Fintype.card G + 1) + p.1.card
  let S : Finset (Finset G × Finset G) := univ.filter good
  have hSne : S.Nonempty := ⟨(C, D), Finset.mem_filter.mpr ⟨mem_univ _, h1C, h1D, huniq, lt_of_not_ge hfail⟩⟩
  obtain ⟨⟨A, B⟩, hAB_mem, hAB_max⟩ := S.exists_max_image score hSne
  have ⟨h1A, h1B, huniqAB, hfailAB⟩ := (Finset.mem_filter.mp hAB_mem).2
  have hnot_inv_A : ∀ g ∈ B, g ≠ 1 → g⁻¹ ∉ A := fun g hg hne hinv => by
    have : g⁻¹ ∈ A ∩ B.image Inv.inv := Finset.mem_inter.mpr ⟨hinv, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩
    rw [huniqAB, Finset.mem_singleton] at this
    exact hne (inv_eq_one.mp this)
  have hnot_inv_B : ∀ g ∈ A, g ≠ 1 → g⁻¹ ∉ B := fun g hg hne hinv => by
    have : g ∈ A ∩ B.image Inv.inv := Finset.mem_inter.mpr ⟨hg, Finset.mem_image.mpr ⟨g⁻¹, hinv, inv_inv g⟩⟩
    rw [huniqAB, Finset.mem_singleton] at this
    exact hne this
  -- If `A ∩ B = {1}`, then `A ∪ B ⊆ A * B` gives immediate contradiction.
  have hinter_gt : ∃ x ∈ A ∩ B, x ≠ 1 := by
    by_contra hall; push Not at hall
    have hAB_inter : A ∩ B = {1} := by
      ext x; exact ⟨fun hx => Finset.mem_singleton.mpr (hall x hx),
        fun hx => (Finset.mem_singleton.mp hx) ▸ Finset.mem_inter.mpr ⟨h1A, h1B⟩⟩
    have hunion_sub : A ∪ B ⊆ A.image₂ (· * ·) B := fun g hg => by
      rcases Finset.mem_union.mp hg with h | h
      · exact Finset.mem_image₂.mpr ⟨g, h, 1, h1B, mul_one g⟩
      · exact Finset.mem_image₂.mpr ⟨1, h1A, g, h, one_mul g⟩
    have hle1 : (A ∪ B).card ≤ (A.image₂ (· * ·) B).card := Finset.card_le_card hunion_sub
    have hadd : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
    rw [hAB_inter, Finset.card_singleton] at hadd
    have hfail' : (A.image₂ (· * ·) B).card < A.card + B.card - 1 := hfailAB
    omega
  obtain ⟨x, hx_inter, hx_ne⟩ := hinter_gt
  have hxA : x ∈ A := (Finset.mem_inter.mp hx_inter).1
  have hxB : x ∈ B := (Finset.mem_inter.mp hx_inter).2
  have hxi_not_A : x⁻¹ ∉ A := hnot_inv_A x hxB hx_ne
  -- Define the two transformed pairs.
  let A1 := A ∪ A.image (· * x)
  let B1 := B ∩ B.image (x⁻¹ * ·)
  let A2 := A ∩ A.image (· * x⁻¹)
  let B2 := B ∪ B.image (x * ·)
  -- `1 ∈ A1, B1, A2, B2`.
  have h1A1 : (1 : G) ∈ A1 := Finset.mem_union_left _ h1A
  have h1B1 : (1 : G) ∈ B1 := Finset.mem_inter.mpr ⟨h1B, Finset.mem_image.mpr ⟨x, hxB, inv_mul_cancel x⟩⟩
  have h1A2 : (1 : G) ∈ A2 := Finset.mem_inter.mpr ⟨h1A, Finset.mem_image.mpr ⟨x, hxA, mul_inv_cancel x⟩⟩
  have h1B2 : (1 : G) ∈ B2 := Finset.mem_union_left _ h1B
  -- Product inclusions `A1 * B1 ⊆ A * B` and `A2 * B2 ⊆ A * B`.
  have hprod1 : A1.image₂ (· * ·) B1 ⊆ A.image₂ (· * ·) B := fun g hg => by
    rcases Finset.mem_image₂.mp hg with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_union.mp ha with ha' | ha'
    · exact Finset.mem_image₂.mpr ⟨a, ha', b, (Finset.mem_inter.mp hb).1, rfl⟩
    · rcases Finset.mem_image.mp ha' with ⟨a0, ha0, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hb).2 with ⟨b0, hb0, rfl⟩
      exact Finset.mem_image₂.mpr ⟨a0, ha0, b0, hb0, by simp [mul_assoc]⟩
  have hprod2 : A2.image₂ (· * ·) B2 ⊆ A.image₂ (· * ·) B := fun g hg => by
    rcases Finset.mem_image₂.mp hg with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_union.mp hb with hb' | hb'
    · exact Finset.mem_image₂.mpr ⟨a, (Finset.mem_inter.mp ha).1, b, hb', rfl⟩
    · rcases Finset.mem_image.mp hb' with ⟨b0, hb0, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp ha).2 with ⟨a0, ha0, rfl⟩
      exact Finset.mem_image₂.mpr ⟨a0, ha0, b0, hb0, by simp [mul_assoc]⟩
  -- Uniqueness of `1`: `A1 ∩ B1⁻¹ = {1}` and `A2 ∩ B2⁻¹ = {1}`.
  have huniq1 : A1 ∩ B1.image Inv.inv = {1} := by
    ext g; constructor
    · intro hg
      have hgA1 := (Finset.mem_inter.mp hg).1
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hg).2 with ⟨b, hb, rfl⟩
      have hbB : b ∈ B := (Finset.mem_inter.mp hb).1
      rcases Finset.mem_union.mp hgA1 with hA | hAx
      · have : b⁻¹ ∈ A ∩ B.image Inv.inv := Finset.mem_inter.mpr ⟨hA, Finset.mem_image.mpr ⟨b, hbB, rfl⟩⟩
        rwa [huniqAB] at this
      · rcases Finset.mem_image.mp hAx with ⟨a0, ha0, heq⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hb).2 with ⟨b0, hb0, rfl⟩
        have hb0_inv : b0⁻¹ = a0 := by
          have h1 : a0 * x * (x⁻¹ * b0) = 1 := by
            have := congrArg (· * (x⁻¹ * b0)) heq
            simpa [mul_assoc] using this
          have h2 : a0 * b0 = 1 := by simpa [mul_assoc] using h1
          exact inv_eq_of_mul_eq_one_left h2
        have ha0_eq1 : a0 = 1 := by
          have : a0 ∈ A ∩ B.image Inv.inv := Finset.mem_inter.mpr ⟨ha0, Finset.mem_image.mpr ⟨b0, hb0, hb0_inv⟩⟩
          rwa [huniqAB, Finset.mem_singleton] at this
        have hbx : x⁻¹ * b0 = x⁻¹ := by
          have hb0_1 : b0 = 1 := by rwa [ha0_eq1, inv_eq_one] at hb0_inv
          rw [hb0_1, mul_one]
        exact absurd (hbx ▸ hbB) (hnot_inv_B x hxA hx_ne)
    · intro hg; rw [Finset.mem_singleton.mp hg]
      exact Finset.mem_inter.mpr ⟨h1A1, Finset.mem_image.mpr ⟨1, h1B1, inv_one⟩⟩
  have huniq2 : A2 ∩ B2.image Inv.inv = {1} := by
    ext g; constructor
    · intro hg
      have hgA2 := (Finset.mem_inter.mp hg).1
      have hgA : g ∈ A := (Finset.mem_inter.mp hgA2).1
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hg).2 with ⟨b, hb, rfl⟩
      rcases Finset.mem_union.mp hb with hB | hxB'
      · have : b⁻¹ ∈ A ∩ B.image Inv.inv := Finset.mem_inter.mpr ⟨hgA, Finset.mem_image.mpr ⟨b, hB, rfl⟩⟩
        rwa [huniqAB] at this
      · rcases Finset.mem_image.mp hxB' with ⟨b0, hb0, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hgA2).2 with ⟨a0, ha0, heq⟩
        have hb0_inv : b0⁻¹ = a0 := by
          have h1 : a0 * x⁻¹ * (x * b0) = 1 := by
            have := congrArg (· * (x * b0)) heq
            simpa [mul_assoc] using this
          have h2 : a0 * b0 = 1 := by simpa [mul_assoc] using h1
          exact inv_eq_of_mul_eq_one_left h2
        have ha0_eq1 : a0 = 1 := by
          have : a0 ∈ A ∩ B.image Inv.inv := Finset.mem_inter.mpr ⟨ha0, Finset.mem_image.mpr ⟨b0, hb0, hb0_inv⟩⟩
          rwa [huniqAB, Finset.mem_singleton] at this
        have hg_eq : (x * b0)⁻¹ = x⁻¹ := by
          have hb0_1 : b0 = 1 := by rwa [ha0_eq1, inv_eq_one] at hb0_inv
          rw [hb0_1, mul_one]
        exact absurd (hg_eq ▸ hgA) hxi_not_A
    · intro hg; rw [Finset.mem_singleton.mp hg]
      exact Finset.mem_inter.mpr ⟨h1A2, Finset.mem_image.mpr ⟨1, h1B2, inv_one⟩⟩
  -- Size conservation: `(|A1| + |B1|) + (|A2| + |B2|) = 2 * (|A| + |B|)`.
  have hA1A2 : A1.card + A2.card = 2 * A.card := by
    have hcard_Ax : (A.image (· * x)).card = A.card :=
      Finset.card_image_of_injective A (mul_left_injective x)
    have hcard_A2 : A2.card = (A ∩ A.image (· * x)).card := by
      have himg : A2.image (· * x) = A ∩ A.image (· * x) := by
        ext g; simp only [A2, mem_image, mem_inter]
        constructor
        · rintro ⟨a', ⟨ha', a0, ha0, heq⟩, rfl⟩
          exact ⟨by rw [← heq]; simpa [mul_assoc] using ha0, a', ha', rfl⟩
        · rintro ⟨hgA, a', ha', rfl⟩
          exact ⟨a', ⟨ha', a' * x, hgA, by simp [mul_assoc]⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (mul_left_injective x)]
    have hu := Finset.card_union_add_card_inter A (A.image (· * x))
    rw [hcard_Ax, ← hcard_A2] at hu
    change (A ∪ A.image (· * x)).card + A2.card = 2 * A.card
    omega
  have hB1B2 : B1.card + B2.card = 2 * B.card := by
    have hcard_xB : (B.image (x * ·)).card = B.card :=
      Finset.card_image_of_injective B (mul_right_injective x)
    have hcard_B1 : B1.card = (B ∩ B.image (x * ·)).card := by
      have himg : B1.image (x * ·) = B ∩ B.image (x * ·) := by
        ext g; simp only [B1, mem_image, mem_inter]
        constructor
        · rintro ⟨b', ⟨hb', b0, hb0, heq⟩, rfl⟩
          exact ⟨by rw [← heq]; simpa [mul_assoc] using hb0, b', hb', rfl⟩
        · rintro ⟨hgB, b', hb', rfl⟩
          exact ⟨b', ⟨hb', x * b', hgB, by simp⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (mul_right_injective x)]
    have hu := Finset.card_union_add_card_inter B (B.image (x * ·))
    rw [hcard_xB, ← hcard_B1] at hu
    change B1.card + (B ∪ B.image (x * ·)).card = 2 * B.card
    omega
  -- Strictly increase `|A1| > |A|`: otherwise `A * x = A` forces `x⁻¹ ∈ A`!
  have hA1_gt : A.card < A1.card := by
    by_contra hle; push Not at hle
    have hsubA : A ⊆ A1 := Finset.subset_union_left
    have hEq : A = A1 := Finset.eq_of_subset_of_card_le hsubA hle
    have hmul_sub : ∀ g ∈ A, g * x ∈ A := fun g hg => by
      rw [hEq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
    have hpow : ∀ n : ℕ, x ^ n ∈ A := fun n => by
      induction n with
      | zero => simpa using h1A
      | succ k ih => rw [pow_succ]; exact hmul_sub _ ih
    have hord_pos : 0 < orderOf x := orderOf_pos x
    have hxinv : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', show orderOf x - 1 + 1 = orderOf x by omega, pow_orderOf_eq_one]
    exact hxi_not_A (hxinv ▸ hpow (orderOf x - 1))
  -- Contradict maximality of `score (A, B)`!
  have hle_sum1 : A1.card + B1.card ≤ A.card + B.card := by
    by_contra hgt; push Not at hgt
    have hmem1 : (A1, B1) ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, h1A1, h1B1, huniq1, by
      have h1 := Finset.card_le_card hprod1
      have h2 : (A.image₂ (· * ·) B).card < A.card + B.card - 1 := hfailAB
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.sub_le_sub_right hgt.le 1))⟩
    have := hAB_max (A1, B1) hmem1
    dsimp only [score] at this
    have hcard_lt : A1.card ≤ Fintype.card G := Finset.card_le_univ A1
    have hcard_le_A : A.card ≤ Fintype.card G := Finset.card_le_univ A
    nlinarith
  have hle_sum2 : A2.card + B2.card ≤ A.card + B.card := by
    by_contra hgt; push Not at hgt
    have hmem2 : (A2, B2) ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, h1A2, h1B2, huniq2, by
      have h1 := Finset.card_le_card hprod2
      have h2 : (A.image₂ (· * ·) B).card < A.card + B.card - 1 := hfailAB
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.sub_le_sub_right hgt.le 1))⟩
    have := hAB_max (A2, B2) hmem2
    dsimp only [score] at this
    have hcard_le_A : A.card ≤ Fintype.card G := Finset.card_le_univ A
    nlinarith
  have heq_sum1 : A1.card + B1.card = A.card + B.card := by omega
  have hmem1 : (A1, B1) ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, h1A1, h1B1, huniq1, by
    have h1 := Finset.card_le_card hprod1
    have h2 : (A.image₂ (· * ·) B).card < A.card + B.card - 1 := hfailAB
    rw [heq_sum1]
    exact lt_of_le_of_lt h1 h2⟩
  have hsc := hAB_max (A1, B1) hmem1
  dsimp only [score] at hsc
  have hscore_eq : (A1.card + B1.card) * (Fintype.card G + 1) = (A.card + B.card) * (Fintype.card G + 1) := by
    rw [heq_sum1]
  omega

/-- **Turn 19 §4 (all-`q` vertex-transitive `CH(q)`):**
Every finite nonempty vertex-transitive `q`-free oriented digraph (`q ≥ 3`) with
minimum out-degree `≥ r` (`r ≥ 1`) satisfies `n ≥ q * r + 1`! -/
theorem CH_vertex_transitive {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (hQF : D.QFree q)
    {r : ℕ} (hdeg : ∀ v, r ≤ (D.out v).card)
    (htrans : ∀ u v : V, ∃ g : Equiv.Perm V,
      g u = v ∧ ∀ a b : V, b ∈ D.out a ↔ g b ∈ D.out (g a)) :
    q * r + 1 ≤ Fintype.card V := by
  classical
  -- Subgroup `G` of digraph automorphisms as a `Subgroup (Equiv.Perm V)`.
  let AutD : Subgroup (Equiv.Perm V) :=
    { carrier := {g | ∀ a b : V, b ∈ D.out a ↔ g b ∈ D.out (g a)}
      mul_mem' := fun {f g} hf hg a b => by
        change b ∈ D.out a ↔ f (g b) ∈ D.out (f (g a))
        rw [hg a b, hf (g a) (g b)]
      one_mem' := fun a b => Iff.rfl
      inv_mem' := fun {g} hg a b => by
        change b ∈ D.out a ↔ g⁻¹ b ∈ D.out (g⁻¹ a)
        rw [hg (g⁻¹ a) (g⁻¹ b)]; simp }
  obtain ⟨v0⟩ := ‹Nonempty V›
  let H0 : Finset AutD := univ.filter fun g => (g : Equiv.Perm V) v0 = v0
  let L : Finset AutD := univ.filter fun g => (g : Equiv.Perm V) v0 = v0 ∨ (g : Equiv.Perm V) v0 ∈ D.out v0
  have h1_H0 : (1 : AutD) ∈ H0 := by simp [H0]
  have h1_L : (1 : AutD) ∈ L := by simp [L]
  have hH0_sub_L : H0 ⊆ L := fun g hg => by simp [L, (Finset.mem_filter.mp hg).2]
  -- Use `Nat.rec` for `Lpow` so `Lpow 0 = H0` and `Lpow (j + 1) = (Lpow j).image₂ (· * ·) L` are `rfl`!
  let Lpow : ℕ → Finset AutD := fun j => Nat.rec H0 (fun _ s => s.image₂ (· * ·) L) j
  have hLpow_zero : Lpow 0 = H0 := rfl
  have hLpow_succ : ∀ j, Lpow (j + 1) = (Lpow j).image₂ (· * ·) L := fun _ => rfl
  -- Every element of `Lpow j` maps `v0` to a vertex reachable from `v0` in `≤ j` steps.
  have hLpow_walk : ∀ (j : ℕ) (g : AutD), g ∈ Lpow j →
      ∃ k ≤ j, D.DirWalk k v0 ((g : Equiv.Perm V) v0) := by
    intro j
    induction j with
    | zero =>
      intro g hg
      have hgv : (g : Equiv.Perm V) v0 = v0 := (Finset.mem_filter.mp hg).2
      exact ⟨0, le_rfl, by rw [hgv]; exact OrientedDigraph.DirWalk.nil v0⟩
    | succ j ih =>
      intro g hg
      rcases Finset.mem_image₂.mp hg with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨k, hkj, hwk⟩ := ih a ha
      have hbv := (Finset.mem_filter.mp hb).2
      rcases hbv with hbv0 | hbout
      · refine ⟨k, by omega, ?_⟩
        change D.DirWalk k v0 ((a : Equiv.Perm V) ((b : Equiv.Perm V) v0))
        rw [hbv0]; exact hwk
      · have hab : (a : Equiv.Perm V) ((b : Equiv.Perm V) v0) ∈ D.out ((a : Equiv.Perm V) v0) :=
          (a.2 v0 ((b : Equiv.Perm V) v0)).mp hbout
        have happ : ∀ {m : ℕ} {x y z : V}, D.DirWalk m x y → z ∈ D.out y → D.DirWalk (m + 1) x z := by
          intro m x y z w hz
          induction w with
          | nil _ => exact OrientedDigraph.DirWalk.cons hz (OrientedDigraph.DirWalk.nil _)
          | cons he _ ihw => exact OrientedDigraph.DirWalk.cons he (ihw hz)
        exact ⟨k + 1, by omega, happ hwk hab⟩
  -- For `2 ≤ j ≤ q`, `Lpow (j - 1) ∩ L⁻¹ = H0`.
  have hinter_eq : ∀ j, 2 ≤ j → j ≤ q → Lpow (j - 1) ∩ L.image Inv.inv = H0 := by
    intro j hj2 hjq
    ext g; constructor
    · intro hg
      have hg1 := (Finset.mem_inter.mp hg).1
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hg).2 with ⟨b, hb, rfl⟩
      have hbv := (Finset.mem_filter.mp hb).2
      rcases hbv with hb0 | hbout
      · refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
        change (b : Equiv.Perm V)⁻¹ v0 = v0
        exact Equiv.Perm.inv_eq_iff_eq.mpr hb0.symm
      · exfalso
        obtain ⟨k, hkj, hwk⟩ := hLpow_walk (j - 1) b⁻¹ hg1
        have hstep : v0 ∈ D.out ((b⁻¹ : AutD).val v0) := by
          have := (b⁻¹.2 v0 ((b : Equiv.Perm V) v0)).mp hbout
          simpa using this
        have happ : ∀ {m : ℕ} {x y z : V}, D.DirWalk m x y → z ∈ D.out y → D.DirWalk (m + 1) x z := by
          intro m x y z w hz
          induction w with
          | nil _ => exact OrientedDigraph.DirWalk.cons hz (OrientedDigraph.DirWalk.nil _)
          | cons he _ ihw => exact OrientedDigraph.DirWalk.cons he (ihw hz)
        exact hQF (k + 1) (by omega) (by omega) v0 (happ hwk hstep)
    · intro hg
      have hgv : (g : Equiv.Perm V) v0 = v0 := (Finset.mem_filter.mp hg).2
      have hginv : (g⁻¹ : AutD).val v0 = v0 := Equiv.Perm.inv_eq_iff_eq.mpr hgv.symm
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨g⁻¹, Finset.mem_filter.mpr ⟨mem_univ _, Or.inl hginv⟩, inv_inv g⟩⟩
      have hH0_sub : ∀ m, H0 ⊆ Lpow m := fun m => by
        induction m with
        | zero => rw [hLpow_zero]
        | succ m ihm =>
          rw [hLpow_succ]
          intro h hh; exact Finset.mem_image₂.mpr ⟨h, ihm hh, 1, h1_L, mul_one h⟩
      exact hH0_sub (j - 1) hg
  -- Growth step: `|Lpow j| ≥ |Lpow (j - 1)| + |L| - |H0|` for `2 ≤ j ≤ q`.
  have hgrow : ∀ j, 2 ≤ j → j ≤ q → (Lpow (j - 1)).card + L.card - H0.card ≤ (Lpow j).card := by
    intro j hj2 hjq
    let C := Lpow (j - 1) \ (H0.erase 1)
    have hH0_sub : ∀ m, H0 ⊆ Lpow m := fun m => by
      induction m with
      | zero => rw [hLpow_zero]
      | succ m ihm =>
        rw [hLpow_succ]
        intro h hh; exact Finset.mem_image₂.mpr ⟨h, ihm hh, 1, h1_L, mul_one h⟩
    have h1C : (1 : AutD) ∈ C := Finset.mem_sdiff.mpr ⟨hH0_sub (j - 1) h1_H0, by simp⟩
    have huniq : C ∩ L.image Inv.inv = {1} := by
      ext g; simp only [C, mem_inter, mem_sdiff, mem_erase, mem_singleton]
      constructor
      · rintro ⟨⟨hg1, hne⟩, hg2⟩
        have hH : g ∈ H0 := by
          rw [← hinter_eq j hj2 hjq]; exact Finset.mem_inter.mpr ⟨hg1, hg2⟩
        by_contra hne1; exact hne ⟨hne1, hH⟩
      · rintro rfl; exact ⟨⟨hH0_sub (j - 1) h1_H0, by simp⟩, Finset.mem_image.mpr ⟨1, h1_L, inv_one⟩⟩
    have hbd := finite_group_unique_product_growth C L h1C h1_L huniq
    have hsub_prod : C.image₂ (· * ·) L ⊆ Lpow j := by
      have heq : j = (j - 1) + 1 := by omega
      rw [heq, hLpow_succ]
      intro g hg
      rcases Finset.mem_image₂.mp hg with ⟨a, ha, b, hb, rfl⟩
      exact Finset.mem_image₂.mpr ⟨a, (Finset.mem_sdiff.mp ha).1, b, hb, rfl⟩
    have hC_card : C.card + (H0.card - 1) = (Lpow (j - 1)).card := by
      have hsub : H0.erase 1 ⊆ Lpow (j - 1) := Subset.trans (Finset.erase_subset _ _) (hH0_sub (j - 1))
      have := Finset.card_sdiff_add_card_eq_card hsub
      rwa [Finset.card_erase_of_mem h1_H0] at this
    have hH0_pos : 1 ≤ H0.card := Finset.card_pos.mpr ⟨1, h1_H0⟩
    have hprod_le := Finset.card_le_card hsub_prod
    omega
  -- Exact size of `L`: `|L| = |H0| * (1 + |D.out v0|) ≥ |H0| * (1 + r)`.
  have hfiber_card : ∀ v : V, (univ.filter fun g : AutD => (g : Equiv.Perm V) v0 = v).card = H0.card := by
    intro v
    obtain ⟨gv, hgv, hgv_aut⟩ := htrans v0 v
    let g0 : AutD := ⟨gv, hgv_aut⟩
    have hbij : H0.image (g0 * ·) = univ.filter fun g : AutD => (g : Equiv.Perm V) v0 = v := by
      ext g; simp only [H0, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h, hh, rfl⟩; change gv ((h : Equiv.Perm V) v0) = v; rw [hh, hgv]
      · intro hg; refine ⟨g0⁻¹ * g, ?_, mul_inv_cancel_left g0 g⟩
        change gv⁻¹ ((g : Equiv.Perm V) v0) = v0
        rw [hg]; exact Equiv.Perm.inv_eq_iff_eq.mpr hgv.symm
    rw [← hbij, Finset.card_image_of_injective _ (mul_right_injective g0)]
  have hL_card : (1 + r) * H0.card ≤ L.card := by
    have hL_eq : L.card = ∑ v ∈ insert v0 (D.out v0),
        (univ.filter fun g : AutD => (g : Equiv.Perm V) v0 = v).card := by
      have hbi : L = (insert v0 (D.out v0)).biUnion (fun v => univ.filter fun g : AutD => (g : Equiv.Perm V) v0 = v) := by
        ext g; simp [L]
      rw [hbi, Finset.card_biUnion]
      intro v1 _ v2 _ hne
      exact Finset.disjoint_left.mpr fun g h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hL_eq, Finset.sum_congr rfl fun v _ => hfiber_card v, Finset.sum_const, smul_eq_mul,
        Finset.card_insert_of_notMem (D.loopless v0)]
    rw [mul_comm]
    have h1 : (r + 1) * H0.card ≤ ((D.out v0).card + 1) * H0.card :=
      Nat.mul_le_mul_right H0.card (Nat.add_le_add_right (hdeg v0) 1)
    nlinarith
  -- `|AutD| = |V| * |H0|`.
  have hG_card : Fintype.card AutD = Fintype.card V * H0.card := by
    have hbi : (univ : Finset AutD) = univ.biUnion (fun v : V => univ.filter fun g : AutD => (g : Equiv.Perm V) v0 = v) := by
      ext g; simp
    rw [← Finset.card_univ, hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun v _ => hfiber_card v, Finset.sum_const, smul_eq_mul, Finset.card_univ]
    · intro v1 _ v2 _ hne
      exact Finset.disjoint_left.mpr fun g h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- By induction, `(1 + j * r) * |H0| ≤ |Lpow j|` for all `1 ≤ j ≤ q`.
  have hind : ∀ j, 1 ≤ j → j ≤ q → (1 + j * r) * H0.card ≤ (Lpow j).card := by
    intro j hj1 hjq
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        have hL1 : Lpow 1 = L := by
          change (Lpow 0).image₂ (· * ·) L = L
          rw [hLpow_zero]
          ext g; simp only [Finset.mem_image₂]
          exact ⟨fun ⟨a, ha, b, hb, heq⟩ => by
            have ha0 : (a : Equiv.Perm V) v0 = v0 := (Finset.mem_filter.mp ha).2
            have hb0 := (Finset.mem_filter.mp hb).2
            refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
            rw [← heq]; change (a : Equiv.Perm V) ((b : Equiv.Perm V) v0) = v0 ∨ _
            rcases hb0 with hb0 | hbout
            · exact Or.inl (by rw [hb0, ha0])
            · exact Or.inr (by
                change (a : Equiv.Perm V) ((b : Equiv.Perm V) v0) ∈ D.out v0
                have hstep : (a : Equiv.Perm V) ((b : Equiv.Perm V) v0) ∈ D.out ((a : Equiv.Perm V) v0) :=
                  (a.2 v0 ((b : Equiv.Perm V) v0)).mp hbout
                rwa [ha0] at hstep),
            fun hg => ⟨1, h1_H0, g, hg, one_mul g⟩⟩
        change (1 + 1 * r) * H0.card ≤ (Lpow 1).card
        rw [hL1]; simpa using hL_card
      · have hj1' : 1 ≤ j := by omega
        have hstep := hgrow (j + 1) (by omega) hjq
        have hprev := ih hj1' (by omega)
        have hH0_le_L : H0.card ≤ L.card := Finset.card_le_card hH0_sub_L
        have hH0_le_prev : H0.card ≤ (Lpow j).card := by
          have : 1 * H0.card ≤ (1 + j * r) * H0.card := Nat.mul_le_mul_right _ (by omega)
          simpa using le_trans this hprev
        have : (1 + (j + 1) * r) * H0.card = (1 + j * r) * H0.card + (1 + r) * H0.card - H0.card := by
          ring_nf; omega
        rw [show j + 1 - 1 = j by omega] at hstep
        omega
  have hfinal := hind q (by omega) le_rfl
  have hle_G : (Lpow q).card ≤ Fintype.card AutD := Finset.card_le_univ _
  rw [hG_card] at hle_G
  have hH0_pos : 0 < H0.card := Finset.card_pos.mpr ⟨1, h1_H0⟩
  have hmul_le : (1 + q * r) * H0.card ≤ Fintype.card V * H0.card := le_trans hfinal hle_G
  have := Nat.le_of_mul_le_mul_right hmul_le hH0_pos
  omega

/-! ### 4. Turn 22 Theorem 6 (§8.3): Ordinary `CH` Failures Force a Failing Vertex Deletion at `q = 3, 4` -/

private lemma sum_sq_ge_three_sum_sub_two_card {α : Type*} (s : Finset α) (f : α → ℕ) :
    3 * (∑ a ∈ s, f a) ≤ (∑ a ∈ s, (f a) ^ 2) + 2 * s.card := by
  have hpt : ∀ a : α, 3 * f a ≤ (f a) ^ 2 + 2 := fun a => by
    cases h : f a with
    | zero => omega
    | succ k => cases k with
      | zero => omega
      | succ m => nlinarith
  calc 3 * ∑ a ∈ s, f a = ∑ a ∈ s, 3 * f a := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ s, ((f a) ^ 2 + 2) := Finset.sum_le_sum fun a _ => hpt a
    _ = (∑ a ∈ s, (f a) ^ 2) + 2 * s.card := by rw [Finset.sum_add_distrib]; simp [mul_comm]

/-- Helper: every `1`-outregular finite digraph of order `n ≤ q` has a directed cycle of length `≤ q`. -/
private lemma not_qfree_of_deg_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (D : OrientedDigraph V) (hn : Fintype.card V ≤ q)
    (hdeg : ∀ i, 1 ≤ (D.out i).card) : ¬ D.QFree q := by
  intro hQF
  choose f hf using fun i => Finset.card_pos.mp (by have := hdeg i; omega : 0 < (D.out i).card)
  obtain ⟨v0⟩ := ‹Nonempty V›
  let seq : Fin (Fintype.card V + 1) → V := fun k => f^[k.1] v0
  have hnotinj : ¬ Function.Injective seq := fun hinj => by
    have := Fintype.card_le_of_injective seq hinj
    simp at this
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm)))
  have hwalk : ∀ m k : ℕ, D.DirWalk k (f^[m] v0) (f^[m + k] v0) := fun m k => by
    induction k with
    | zero => exact OrientedDigraph.DirWalk.nil _
    | succ k ih =>
      have happ : ∀ {t : ℕ} {x y z : V}, D.DirWalk t x y → z ∈ D.out y → D.DirWalk (t + 1) x z := by
        intro t x y z w hz
        induction w with
        | nil _ => exact OrientedDigraph.DirWalk.cons hz (OrientedDigraph.DirWalk.nil _)
        | cons he _ ihw => exact OrientedDigraph.DirWalk.cons he (ihw hz)
      have hstep : f^[m + (k + 1)] v0 = f (f^[m + k] v0) := by
        rw [show m + (k + 1) = (m + k) + 1 by omega, Function.iterate_succ_apply']
      rw [hstep]; exact happ ih (hf _)
  have hw := hwalk a.1 (b.1 - a.1)
  rw [show a.1 + (b.1 - a.1) = b.1 by omega] at hw
  have hab' : f^[a.1] v0 = f^[b.1] v0 := hab
  rw [hab'] at hw
  exact hQF (b.1 - a.1) (by omega) (by have := b.2; omega) (f^[b.1] v0) hw

/-- Helper: in any `r`-outregular `q`-free digraph (`r ≥ 2`, `q = 3` or `4`, `n ≤ q * r`),
if every vertex deletion `D - v` passes `SatisfiesThreshold q`, then `q = 4`, `n = 4 * r`,
and every in-degree equals `r`. -/
private lemma deletion_uniform_slack_analysis {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q r : ℕ} (hq : q = 3 ∨ q = 4) (hr : 2 ≤ r) (hn : Fintype.card V ≤ q * r)
    (D : OrientedDigraph V) (hreg : ∀ i, (D.out i).card = r)
    (hdel : ∀ v : V, SatisfiesThreshold q (D.induced (univ.erase v))) :
    q = 4 ∧ Fintype.card V = 4 * r ∧ ∀ v : V, (D.inn v).card = r := by
  have hq3 : 3 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqh_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  -- Evaluate `thresholdV q (D - v) 1 (q * r) ≥ (q * r)^2`.
  have hslack : ∀ v : V,
      0 ≤ (q : ℝ) ^ 2 * ((D.inn v).card : ℝ) +
        ((q : ℝ) / ((q : ℝ) - 2)) *
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - 2 * (r : ℝ)) -
            2 * ((Fintype.card V : ℝ) - 1 - (r : ℝ) - ((D.inn v).card : ℝ))) -
        ((q : ℝ) * (r : ℝ)) ^ 2 := by
    intro v
    set Y := univ.erase v
    have htest := hdel v (fun _ => 1) (fun _ => zero_le_one) ((q : ℝ) * (r : ℝ)) (by positivity)
    -- Residual sum on `Y`: `q^2 * |I_v|`.
    have hres : ∑ u : Y, (max 0 ((q : ℝ) * (r : ℝ) - (q : ℝ) * (D.induced Y).outSum (fun _ => 1) u)) ^ 2 =
        (q : ℝ) ^ 2 * ((D.inn v).card : ℝ) := by
      have hterm : ∀ u : Y,
          (max 0 ((q : ℝ) * (r : ℝ) - (q : ℝ) * (D.induced Y).outSum (fun _ => 1) u)) ^ 2 =
          if u.1 ∈ D.inn v then (q : ℝ) ^ 2 else 0 := fun u => by
        have hout_u : (D.induced Y).outSum (fun _ => 1) u = ((D.out u.1 ∩ Y).card : ℝ) := by
          unfold OrientedDigraph.outSum
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hbij : ((D.induced Y).out u).image Subtype.val = D.out u.1 ∩ Y := by
            ext w; simp only [mem_image, OrientedDigraph.mem_out_induced, mem_inter]
            exact ⟨fun ⟨a, ha, heq⟩ => ⟨heq ▸ ha, heq ▸ a.2⟩, fun ⟨h1, h2⟩ => ⟨⟨w, h2⟩, h1, rfl⟩⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
        rw [hout_u]
        by_cases huv : u.1 ∈ D.inn v
        · have hv_in : v ∈ D.out u.1 := (mem_inn D).mp huv
          have hc : (D.out u.1 ∩ Y).card = r - 1 := by
            have : D.out u.1 ∩ Y = (D.out u.1).erase v := by ext w; simp [Y, and_comm]
            rw [this, Finset.card_erase_of_mem hv_in, hreg u.1]
          rw [hc, ite_eq_left huv, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          rw [show (q : ℝ) * (r : ℝ) - (q : ℝ) * ((r : ℝ) - 1) = (q : ℝ) by ring,
              max_eq_right (le_of_lt hq_pos)]
        · have hv_not : v ∉ D.out u.1 := fun h => huv ((mem_inn D).mpr h)
          have hc : (D.out u.1 ∩ Y).card = r := by
            have : D.out u.1 ∩ Y = D.out u.1 := by
              ext w; simp only [Y, mem_inter, mem_erase, mem_univ, and_true]
              exact ⟨fun h => h.1, fun h => ⟨h, fun heq => hv_not (heq ▸ h)⟩⟩
            rw [this, hreg u.1]
          rw [hc, ite_eq_right huv, sub_self, max_self]; norm_num
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hcard : (univ.filter fun u : Y => u.1 ∈ D.inn v).card = (D.inn v).card := by
        have hbij : (univ.filter fun u : Y => u.1 ∈ D.inn v).image Subtype.val = D.inn v := by
          ext w; simp only [mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hw
            have hw_ne : w ≠ v := fun h => D.loopless v (by have h' := (mem_inn D).mp hw; rwa [h] at h')
            exact ⟨⟨w, Finset.mem_erase.mpr ⟨hw_ne, mem_univ w⟩⟩, hw, rfl⟩
        calc (univ.filter fun u : Y => u.1 ∈ D.inn v).card
            = ((univ.filter fun u : Y => u.1 ∈ D.inn v).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ = (D.inn v).card := congrArg Finset.card hbij
      rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    -- Gap sum on `Y`: `n * (n - 1 - 2r) - 2 * |F_v|`.
    have hgap_card : ∀ u : V, (D.gapSet u).card + (D.inn u).card + r + 1 = Fintype.card V := fun u => by
      have hp := D.partition_sum (fun _ => (1 : ℝ)) u
      unfold OrientedDigraph.outSum OrientedDigraph.inSum OrientedDigraph.gapSum at hp
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hreg u, Finset.card_univ] at hp
      have : ((D.gapSet u).card : ℝ) + ((D.inn u).card : ℝ) + (r : ℝ) + 1 = (Fintype.card V : ℝ) := by linarith
      exact_mod_cast this
    have hgap : (D.induced Y).gapQuad (fun _ => 1) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - 2 * (r : ℝ)) -
          2 * ((Fintype.card V : ℝ) - 1 - (r : ℝ) - ((D.inn v).card : ℝ)) := by
      have htot : D.gapQuad (fun _ => 1) = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - 2 * (r : ℝ)) := by
        unfold OrientedDigraph.gapQuad OrientedDigraph.gapSum
        simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsum_in : ∑ u : V, ((D.inn u).card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
          have h := D.sum_out_eq_sum_in (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
          unfold OrientedDigraph.outSum OrientedDigraph.inSum at h
          simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hreg] at h
          exact h.symm
        have hpt : ∀ u : V, ((D.gapSet u).card : ℝ) = (Fintype.card V : ℝ) - 1 - (r : ℝ) - ((D.inn u).card : ℝ) := fun u => by
          have := hgap_card u
          have : ((D.gapSet u).card : ℝ) + ((D.inn u).card : ℝ) + (r : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast this
          linarith
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsum_in]; ring
      have hdiff : D.gapQuad (fun _ => 1) = (D.induced Y).gapQuad (fun _ => 1) + 2 * ((D.gapSet v).card : ℝ) := by
        unfold OrientedDigraph.gapQuad OrientedDigraph.gapSum
        simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h1 : ∑ u : V, ((D.gapSet u).card : ℝ) =
            ((D.gapSet v).card : ℝ) + ∑ u ∈ Y, ((D.gapSet u).card : ℝ) := by
          rw [← Finset.add_sum_erase univ _ (mem_univ v)]
        have h2 : ∑ u : Y, (((D.induced Y).gapSet u).card : ℝ) =
            ∑ u ∈ Y, (((D.gapSet u).erase v).card : ℝ) := by
          rw [← Finset.sum_coe_sort Y]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hbij : ((D.induced Y).gapSet u).image Subtype.val = (D.gapSet u.1).erase v := by
            ext w; simp only [mem_image, OrientedDigraph.mem_gapSet, OrientedDigraph.mem_out_induced, mem_erase]
            constructor
            · rintro ⟨a, ⟨hane, hno1, hno2⟩, rfl⟩
              exact ⟨(Finset.mem_erase.mp a.2).1, fun h => hane (Subtype.ext h), hno1, hno2⟩
            · rintro ⟨hwne, hw_u, hno1, hno2⟩
              exact ⟨⟨w, Finset.mem_erase.mpr ⟨hwne, mem_univ w⟩⟩, ⟨fun h => hw_u (congrArg Subtype.val h), hno1, hno2⟩, rfl⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
        have h3 : ∑ u ∈ Y, ((D.gapSet u).card : ℝ) - ∑ u ∈ Y, (((D.gapSet u).erase v).card : ℝ) =
            ((D.gapSet v).card : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ u ∈ Y, ((D.gapSet u).card : ℝ) - (((D.gapSet u).erase v).card : ℝ) =
              if u ∈ D.gapSet v then 1 else 0 := fun u _ => by
            by_cases hu : u ∈ D.gapSet v
            · have hv : v ∈ D.gapSet u := D.gapSet_symm.mp hu
              rw [ite_eq_left hu, Finset.card_erase_of_mem hv,
                  Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv⟩), Nat.cast_one]; ring
            · have hv : v ∉ D.gapSet u := fun h => hu (D.gapSet_symm.mp h)
              rw [ite_eq_right hu, Finset.erase_eq_of_notMem hv]; ring
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
          have hsub : Y.filter (fun u => u ∈ D.gapSet v) = D.gapSet v := by
            ext u; simp only [Y, mem_filter, mem_erase, mem_univ, and_true]
            exact ⟨fun h => h.2, fun h => ⟨((mem_gapSet D).mp h).1, h⟩⟩
          rw [hsub]; simp
        linarith
      have hgv : ((D.gapSet v).card : ℝ) = (Fintype.card V : ℝ) - 1 - (r : ℝ) - ((D.inn v).card : ℝ) := by
        have := hgap_card v
        have : ((D.gapSet v).card : ℝ) + ((D.inn v).card : ℝ) + (r : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast this
        linarith
      linarith
    unfold OrientedDigraph.thresholdV at htest
    rw [hres, hgap] at htest; linarith
  -- Sum `hslack v` over all `v : V`.
  have hsum_in : ∑ v : V, ((D.inn v).card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    have h := D.sum_out_eq_sum_in (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    unfold OrientedDigraph.outSum OrientedDigraph.inSum at h
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hreg] at h
    exact h.symm
  have hsum_nn : 0 ≤ ∑ v : V,
      ((q : ℝ) ^ 2 * ((D.inn v).card : ℝ) +
        ((q : ℝ) / ((q : ℝ) - 2)) *
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 - 2 * (r : ℝ)) -
            2 * ((Fintype.card V : ℝ) - 1 - (r : ℝ) - ((D.inn v).card : ℝ))) -
        ((q : ℝ) * (r : ℝ)) ^ 2) := Finset.sum_nonneg fun v _ => hslack v
  set n : ℝ := (Fintype.card V : ℝ)
  have hmean_nn : 0 ≤ (q : ℝ) ^ 2 * (r : ℝ) +
      ((q : ℝ) / ((q : ℝ) - 2)) * (n - 2) * (n - 1 - 2 * (r : ℝ)) - ((q : ℝ) * (r : ℝ)) ^ 2 := by
    have heq : ∑ v : V,
        ((q : ℝ) ^ 2 * ((D.inn v).card : ℝ) +
          ((q : ℝ) / ((q : ℝ) - 2)) *
            (n * (n - 1 - 2 * (r : ℝ)) - 2 * (n - 1 - (r : ℝ) - ((D.inn v).card : ℝ))) -
          ((q : ℝ) * (r : ℝ)) ^ 2) =
        n * ((q : ℝ) ^ 2 * (r : ℝ) +
          ((q : ℝ) / ((q : ℝ) - 2)) * (n - 2) * (n - 1 - 2 * (r : ℝ)) - ((q : ℝ) * (r : ℝ)) ^ 2) := by
      have hsum_gap : ∑ x : V, (n - 1 - (r : ℝ) - ((D.inn x).card : ℝ)) = n * (n - 1 - 2 * (r : ℝ)) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsum_in]; change n * n - n * 1 - n * (r : ℝ) - n * (r : ℝ) = n * (n - 1 - 2 * (r : ℝ)); ring
      have hsum_inner : ∑ i : V, (n * (n - 1 - 2 * (r : ℝ)) - 2 * (n - 1 - (r : ℝ) - ((D.inn i).card : ℝ))) =
          n * (n - 2) * (n - 1 - 2 * (r : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, hsum_gap]
        change n * (n * (n - 1 - 2 * (r : ℝ))) - 2 * (n * (n - 1 - 2 * (r : ℝ))) = _
        ring
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
               Finset.card_univ, nsmul_eq_mul]
      rw [hsum_in, hsum_inner]
      change _ = n * _
      ring
    rw [heq] at hsum_nn
    have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := V))
    nlinarith
  have hn_ge : 2 ≤ Fintype.card V := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have := Finset.card_le_univ (insert v0 (D.out v0))
    rw [Finset.card_insert_of_notMem (D.loopless v0), hreg v0] at this; omega
  have hn_ge_r : (2 : ℝ) ≤ n := Nat.cast_le (α := ℝ) |>.mpr hn_ge
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le (α := ℝ) |>.mpr hr
  rcases hq with rfl | rfl
  · -- Case `q = 3`: impossible for ALL `2 ≤ n ≤ 3 * r`!
    norm_num at hmean_nn
    have hn_le : n ≤ 3 * (r : ℝ) := by
      have : (Fintype.card V : ℝ) ≤ (3 * r : ℕ) := Nat.cast_le.mpr hn
      push_cast at this; exact this
    by_cases hle2r : n ≤ 2 * (r : ℝ) + 1
    · nlinarith
    · nlinarith
  · -- Case `q = 4`: forces `n = 4 * r` and all `|I_v| = r`!
    norm_num at hmean_nn
    have hn_eq : Fintype.card V = 4 * r := by
      by_contra hne
      have hn_le : n ≤ 4 * (r : ℝ) - 1 := by
        have : (Fintype.card V : ℝ) ≤ ((4 * r - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)] at this; push_cast at this; exact this
      by_cases hle2r : n ≤ 2 * (r : ℝ) + 1
      · nlinarith
      · nlinarith
    refine ⟨rfl, hn_eq, fun v => ?_⟩
    have hn4 : n = 4 * (r : ℝ) := by
      have : (Fintype.card V : ℝ) = ((4 * r : ℕ) : ℝ) := congrArg Nat.cast hn_eq
      push_cast at this; exact this
    have hsl_simp : ∀ u : V, 0 ≤ 4 + 20 * (((D.inn u).card : ℝ) - (r : ℝ)) := fun u => by
      have h := hslack u
      change 0 ≤ (4 : ℝ) ^ 2 * ((D.inn u).card : ℝ) +
        ((4 : ℝ) / ((4 : ℝ) - 2)) * (n * (n - 1 - 2 * (r : ℝ)) - 2 * (n - 1 - (r : ℝ) - ((D.inn u).card : ℝ))) -
        ((4 : ℝ) * (r : ℝ)) ^ 2 at h
      rw [hn4] at h; linarith
    have hdiff_ge : ∀ u : V, r ≤ (D.inn u).card := fun u => by
      have h := hsl_simp u
      have hlt : ((r : ℤ) - 1 : ℝ) < ((D.inn u).card : ℝ) := by push_cast; linarith
      have hlt' : (((r : ℤ) - 1 : ℤ) : ℝ) < (((D.inn u).card : ℤ) : ℝ) := by push_cast; linarith
      have hltZ : (r : ℤ) - 1 < ((D.inn u).card : ℤ) := Int.cast_lt.mp hlt'
      omega
    have hsum_nat : ∑ u : V, (D.inn u).card = Fintype.card V * r := by
      have : ((∑ u : V, (D.inn u).card : ℕ) : ℝ) = ((Fintype.card V * r : ℕ) : ℝ) := by
        push_cast; exact hsum_in
      exact Nat.cast_injective this
    have hzero : ∑ u : V, ((D.inn u).card - r) = 0 := by
      have h1 : (∑ u : V, ((D.inn u).card - r)) + ∑ _u : V, r = ∑ u : V, (D.inn u).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hdiff_ge u)
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_nat] at h1
      omega
    have := (Finset.sum_eq_zero_iff.mp hzero) v (mem_univ v)
    have := hdiff_ge v
    omega

private lemma quartic_core_ge9 (x y : ℝ) (hx : 9 ≤ x) (hy : 12 * y ≤ 5 * x) :
    2 * (x ^ 2 + y * x * (x - 1)) * (4 * x - 1) < 4 * x ^ 4 := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hx1 : 0 ≤ x - 1 := by linarith only [hx]
  have hxx : 0 ≤ x * (x - 1) := mul_nonneg hx0 hx1
  have h1 : 12 * (x ^ 2 + y * x * (x - 1)) ≤ 12 * x ^ 2 + 5 * x * x * (x - 1) := by
    have : (12 * y) * (x * (x - 1)) ≤ (5 * x) * (x * (x - 1)) := mul_le_mul_of_nonneg_right hy hxx
    linarith only [this]
  have h2 : 0 ≤ 4 * x - 1 := by linarith only [hx]
  have h3 : 12 * (2 * (x ^ 2 + y * x * (x - 1)) * (4 * x - 1)) ≤
      2 * (12 * x ^ 2 + 5 * x * x * (x - 1)) * (4 * x - 1) := by
    have : 2 * (12 * (x ^ 2 + y * x * (x - 1))) * (4 * x - 1) ≤
        2 * (12 * x ^ 2 + 5 * x * x * (x - 1)) * (4 * x - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) h2
    linarith only [this]
  have h4 : 0 < x ^ 2 * (8 * x ^ 2 - 46 * x + 14) := by
    apply mul_pos (sq_pos_of_pos (by linarith only [hx]))
    have hlin : 0 < 4 * x - 23 := by linarith only [hx]
    have hmul : 0 < 2 * x * (4 * x - 23) := mul_pos (by linarith only [hx]) hlin
    linarith only [hmul]
  have h5 : 12 * (4 * x ^ 4) - 2 * (12 * x ^ 2 + 5 * x * x * (x - 1)) * (4 * x - 1) =
      x ^ 2 * (8 * x ^ 2 - 46 * x + 14) := by ring
  linarith only [h3, h4, h5]

private lemma final_cs_contradiction (r k s f : ℝ) (hr4 : 4 ≤ r) (hf_nn : 0 ≤ f)
    (hcs : (4 * r * r ^ 2) ^ 2 ≤ s * f)
    (hs_le : 2 * s ≤ 4 * r * (4 * r - 1))
    (hf_le : f ≤ 4 * r * (r ^ 2 + k * r * (r - 1)))
    (hk_bd : 2 * (r ^ 2 + k * r * (r - 1)) * (4 * r - 1) < 4 * r ^ 4) : False := by
  have hr_pos : 0 < r := by linarith only [hr4]
  have hcs2 : 2 * (4 * r * r ^ 2) ^ 2 ≤ (2 * s) * f := by linarith only [hcs]
  have hub2 : (2 * s) * f ≤ (4 * r * (4 * r - 1)) * (4 * r * (r ^ 2 + k * r * (r - 1))) :=
    mul_le_mul hs_le hf_le hf_nn (mul_nonneg (by linarith only [hr_pos]) (by linarith only [hr4]))
  have hmul := mul_lt_mul_of_pos_left hk_bd (mul_pos (by norm_num : (0 : ℝ) < 8) (sq_pos_of_pos hr_pos))
  have hl : 8 * r ^ 2 * (2 * (r ^ 2 + k * r * (r - 1)) * (4 * r - 1)) =
      (4 * r * (4 * r - 1)) * (4 * r * (r ^ 2 + k * r * (r - 1))) := by ring
  have hr_eq : 8 * r ^ 2 * (4 * r ^ 4) = 2 * (4 * r * r ^ 2) ^ 2 := by ring
  linarith only [hcs2, hub2, hmul, hl, hr_eq]

/-- **Turn 22 Theorem 6 (`dag_turn22_uhp_datg.md`, §8.3):**
At `q = 3` and `q = 4`, every ordinary `CH(q)` counterexample (`n ≤ q * r`, min out-degree `≥ r > 0`,
girth `> q`) has a vertex `v` whose proper vertex deletion `D - v` violates `SatisfiesThreshold q`! -/
theorem ordinary_CH_failure_has_threshold_deletion_q3_q4 {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {q r : ℕ} (hq : q = 3 ∨ q = 4) (hr : 0 < r)
    (hn : Fintype.card V ≤ q * r) (D : OrientedDigraph V) (hQF : D.QFree q)
    (hdeg : ∀ i, r ≤ (D.out i).card) :
    ∃ v : V, ¬ SatisfiesThreshold q (D.induced (univ.erase v)) := by
  by_contra hall; push Not at hall
  have hq3 : 3 ≤ q := by omega
  obtain ⟨D', hsub, hreg⟩ := D.exists_outregular_subdigraph hdeg
  have hQF' := OrientedDigraph.qfree_of_subdigraph hsub hQF
  -- Pruning arcs preserves `SatisfiesThreshold q` on every deletion `D' - v`.
  have hdel' : ∀ v : V, SatisfiesThreshold q (D'.induced (univ.erase v)) := fun v =>
    OrientedDigraph.satisfiesThreshold_of_subdigraph hq3
      (fun u w hw => by simpa using hsub u.1 (by simpa using hw)) (hall v)
  -- `r ≥ 2` since `r = 1` with `n ≤ q` forces a short cycle.
  have hr2 : 2 ≤ r := by
    by_contra hlt; have hr1 : r = 1 := by omega
    subst hr1; exact not_qfree_of_deg_one D' (by omega) (fun i => by rw [hreg i]) hQF'
  -- Step 1: force `q = 4`, `n = 4 * r`, and every in-degree equals `r`.
  obtain ⟨hq4, hn_eq, hin_reg⟩ := deletion_uniform_slack_analysis hq hr2 hn D' hreg hdel'
  subst hq4
  -- Step 2: perturb `D' - v` at `j ≠ v` by `λ ≥ -1` to bound `c_{jv} = |I_j ∩ I_v|`.
  have hL_bound : ∀ v j : V, v ≠ j →
      let c := (D'.inn j ∩ D'.inn v).card
      let d := (D'.inn j \ {v}).card
      let Fjv : ℤ := if j ∈ D'.gapSet v then 1 else 0
      let L : ℤ := 2 * (r : ℤ) - 1 - Fjv - 8 * (c : ℤ)
      L ^ 2 ≤ 16 * (d : ℤ) := by
    intro v j hvj c d Fjv L
    set Y := univ.erase v
    let jY : Y := ⟨j, Finset.mem_erase.mpr ⟨hvj.symm, mem_univ j⟩⟩
    have hd_ge : r - 1 ≤ d := by
      have : (D'.inn j \ {v}).card ≥ (D'.inn j).card - 1 := by
        have := Finset.card_sdiff_add_card_inter (D'.inn j) {v}
        have hle : (D'.inn j ∩ {v}).card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
        omega
      rw [hin_reg j] at this; exact this
    have hd_pos : 0 < d := by omega
    -- Choose optimal `λ = -L / (8 * d)`. Note `λ ≥ -1` since `L ≤ 2r - 1 ≤ 8(r - 1) ≤ 8d` for `r ≥ 2`.
    let lam : ℝ := -(L : ℝ) / (8 * (d : ℝ))
    have hlam_ge : -1 ≤ lam := by
      have hL_le : L ≤ 2 * (r : ℤ) - 1 := by
        dsimp only [L, Fjv]; split_ifs <;> omega
      have hL_le_8d : (L : ℝ) ≤ 8 * (d : ℝ) := by
        exact_mod_cast (by omega : L ≤ 8 * (d : ℤ))
      dsimp only [lam]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (d : ℝ))]; linarith
    let x : Y → ℝ := fun u => 1 + if u = jY then lam else 0
    have hx_nn : ∀ u : Y, 0 ≤ x u := fun u => by dsimp only [x]; split_ifs <;> linarith
    have htest := hdel' v x hx_nn (4 * (r : ℝ)) (by positivity)
    -- Bound the residual sum: `≤ 16 * r + (-32 * c * lam + 16 * d * lam^2)`.
    have hres_le : ∑ u : Y, (max 0 (4 * (r : ℝ) - 4 * (D'.induced Y).outSum x u)) ^ 2 ≤
        16 * (r : ℝ) - 32 * (c : ℝ) * lam + 16 * (d : ℝ) * lam ^ 2 := by
      have hpt : ∀ u : Y,
          (max 0 (4 * (r : ℝ) - 4 * (D'.induced Y).outSum x u)) ^ 2 ≤
          (if u.1 ∈ D'.inn v then (16 : ℝ) else 0) +
          (if u.1 ∈ D'.inn v ∩ D'.inn j then -32 * lam else 0) +
          (if u.1 ∈ D'.inn j \ {v} then 16 * lam ^ 2 else 0) := by
        intro u
        have hout_u : (D'.induced Y).outSum x u =
            ((D'.out u.1 ∩ Y).card : ℝ) + (if u.1 ∈ D'.inn j then lam else 0) := by
          unfold OrientedDigraph.outSum
          have h1 : ∀ w : Y, x w = 1 + if w = jY then lam else 0 := fun _ => rfl
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hbij : ((D'.induced Y).out u).image Subtype.val = D'.out u.1 ∩ Y := by
            ext w; simp only [mem_image, OrientedDigraph.mem_out_induced, mem_inter]
            exact ⟨fun ⟨a, ha, heq⟩ => ⟨heq ▸ ha, heq ▸ a.2⟩, fun ⟨h1', h2'⟩ => ⟨⟨w, h2'⟩, h1', rfl⟩⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
          congr 1
          by_cases hmem : jY ∈ (D'.induced Y).out u
          · have : u.1 ∈ D'.inn j := by simpa [jY] using hmem
            rw [ite_eq_left this]; simp [hmem]
          · have : u.1 ∉ D'.inn j := fun h => hmem (by simpa [jY] using h)
            rw [ite_eq_right this]; simp [hmem]
        rw [hout_u]
        by_cases huv : u.1 ∈ D'.inn v
        · have hv_in : v ∈ D'.out u.1 := (mem_inn D').mp huv
          have hc_u : (D'.out u.1 ∩ Y).card = r - 1 := by
            have : D'.out u.1 ∩ Y = (D'.out u.1).erase v := by ext w; simp [Y, and_comm]
            rw [this, Finset.card_erase_of_mem hv_in, hreg u.1]
          rw [hc_u, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          by_cases huj : u.1 ∈ D'.inn j
          · have hu_ne_v : u.1 ≠ v := (Finset.mem_erase.mp u.2).1
            have : u.1 ∈ D'.inn v ∩ D'.inn j := Finset.mem_inter.mpr ⟨huv, huj⟩
            have : u.1 ∈ D'.inn j \ {v} := Finset.mem_sdiff.mpr ⟨huj, by simp [hu_ne_v]⟩
            simp only [huv, huj, ite_true, show u.1 ∈ D'.inn v ∩ D'.inn j by assumption,
                       show u.1 ∈ D'.inn j \ {v} by assumption]
            have : 4 * (r : ℝ) - 4 * ((r : ℝ) - 1 + lam) = 4 - 4 * lam := by ring
            rw [this]
            have hsq : (max 0 (4 - 4 * lam)) ^ 2 ≤ (4 - 4 * lam) ^ 2 := by
              by_cases h0 : 0 ≤ 4 - 4 * lam
              · rw [max_eq_right h0]
              · rw [max_eq_left (le_of_not_ge h0)]; norm_num; exact sq_nonneg _
            linarith
          · simp only [huv, huj, mem_inter, mem_sdiff, and_false, false_and, ite_true, ite_false, add_zero]
            have : 4 * (r : ℝ) - 4 * ((r : ℝ) - 1) = 4 := by ring
            rw [this, max_eq_right (by norm_num)]; norm_num
        · have hv_not : v ∉ D'.out u.1 := fun h => huv ((mem_inn D').mpr h)
          have hc_u : (D'.out u.1 ∩ Y).card = r := by
            have : D'.out u.1 ∩ Y = D'.out u.1 := by
              ext w; simp only [Y, mem_inter, mem_erase, mem_univ, and_true]
              exact ⟨fun h => h.1, fun h => ⟨h, fun heq => hv_not (heq ▸ h)⟩⟩
            rw [this, hreg u.1]
          rw [hc_u]
          by_cases huj : u.1 ∈ D'.inn j
          · have hu_ne_v : u.1 ≠ v := (Finset.mem_erase.mp u.2).1
            simp only [huv, huj, mem_inter, mem_sdiff, mem_singleton, ite_false, ite_true,
                       zero_add, hu_ne_v, not_false_eq_true, and_true]
            have : 4 * (r : ℝ) - 4 * ((r : ℝ) + lam) = -4 * lam := by ring
            rw [this]
            have hsq : (max 0 (-4 * lam)) ^ 2 ≤ (-4 * lam) ^ 2 := by
              by_cases h0 : 0 ≤ -4 * lam
              · rw [max_eq_right h0]
              · rw [max_eq_left (le_of_not_ge h0)]; norm_num; exact sq_nonneg _
            linarith
          · simp only [huv, huj, mem_inter, mem_sdiff, false_and, ite_false, add_zero, sub_self, max_self]
            norm_num
      have hsum_card : ∀ (T : Finset V), v ∉ T → ∀ (m : ℝ),
          ∑ u : Y, (if u.1 ∈ T then m else 0) = (T.card : ℝ) * m := fun T hvT m => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hbij : (univ.filter fun u : Y => u.1 ∈ T).image Subtype.val = T := by
          ext w; simp only [mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨a, ha, heq⟩ => heq ▸ ha, fun hw => ⟨⟨w, Finset.mem_erase.mpr ⟨fun h => hvT (h ▸ hw), mem_univ w⟩⟩, hw, rfl⟩⟩
        calc ((univ.filter fun u : Y => u.1 ∈ T).card : ℝ)
            = (((univ.filter fun u : Y => u.1 ∈ T).image Subtype.val).card : ℝ) := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective]
          _ = (T.card : ℝ) := by rw [hbij]
      have h1 := hsum_card (D'.inn v) (fun h => D'.loopless v ((mem_inn D').mp h)) 16
      have h2 := hsum_card (D'.inn v ∩ D'.inn j) (fun h => D'.loopless v ((mem_inn D').mp (Finset.mem_inter.mp h).1)) (-32 * lam)
      have h3 := hsum_card (D'.inn j \ {v}) (by simp) (16 * lam ^ 2)
      calc _ ≤ ∑ u : Y, ((if u.1 ∈ D'.inn v then (16 : ℝ) else 0) +
                (if u.1 ∈ D'.inn v ∩ D'.inn j then -32 * lam else 0) +
                (if u.1 ∈ D'.inn j \ {v} then 16 * lam ^ 2 else 0)) := Finset.sum_le_sum fun u _ => hpt u
        _ = _ := by
            simp_rw [Finset.sum_add_distrib]
            rw [h1, h2, h3, hin_reg v, Finset.inter_comm (D'.inn v) (D'.inn j)]
            dsimp only [c, d]; ring
    -- Exact gap term on `Y`: `gapQuad_Y(1) + 2 * lam * (2r - 1 - Fjv)`.
    have hgap_val : (D'.induced Y).gapQuad x =
        (D'.induced Y).gapQuad (fun _ => 1) + 2 * lam * (2 * (r : ℝ) - 1 - (Fjv : ℝ)) := by
      have hsym : ∀ a b : Y, b ∈ (D'.induced Y).gapSet a ↔ a ∈ (D'.induced Y).gapSet b :=
        fun a b => (D'.induced Y).gapSet_symm
      have hcard_j : ((D'.induced Y).gapSet jY).card = (2 * (r : ℤ) - 1 - Fjv).toNat := by
        have hgap_j_all : (D'.gapSet j).card = 2 * r - 1 := by
          have hp := D'.partition_sum (fun _ => (1 : ℝ)) j
          unfold OrientedDigraph.outSum OrientedDigraph.inSum OrientedDigraph.gapSum at hp
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hreg j, hin_reg j, Finset.card_univ, hn_eq] at hp
          have : ((D'.gapSet j).card : ℝ) = 2 * (r : ℝ) - 1 := by push_cast at hp; linarith
          have h1 : (D'.gapSet j).card + 1 = 2 * r := by
            have hR : (((D'.gapSet j).card + 1 : ℕ) : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; linarith
            exact Nat.cast_injective hR
          omega
        have hbij : ((D'.induced Y).gapSet jY).image Subtype.val = (D'.gapSet j).erase v := by
          ext w; simp only [mem_image, OrientedDigraph.mem_gapSet, OrientedDigraph.mem_out_induced, mem_erase]
          constructor
          · rintro ⟨a, ⟨hane, hno1, hno2⟩, rfl⟩
            exact ⟨(Finset.mem_erase.mp a.2).1, fun h => hane (Subtype.ext h), hno1, hno2⟩
          · rintro ⟨hwne, hwj, hno1, hno2⟩
            exact ⟨⟨w, Finset.mem_erase.mpr ⟨hwne, mem_univ w⟩⟩, ⟨fun h => hwj (congrArg Subtype.val h), hno1, hno2⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbij]
        dsimp only [Fjv]
        by_cases hfv : j ∈ D'.gapSet v
        · rw [ite_eq_left hfv, Finset.card_erase_of_mem (D'.gapSet_symm.mp hfv), hgap_j_all]; omega
        · rw [ite_eq_right hfv, Finset.erase_eq_of_notMem (fun h => hfv (D'.gapSet_symm.mp h)), hgap_j_all]; omega
      have hcard_jR : (((D'.induced Y).gapSet jY).card : ℝ) = 2 * (r : ℝ) - 1 - (Fjv : ℝ) := by
        rw [hcard_j]
        have hnn : 0 ≤ 2 * (r : ℤ) - 1 - Fjv := by dsimp only [Fjv]; split_ifs <;> omega
        exact_mod_cast Int.toNat_of_nonneg hnn
      have hpt : ∀ u : Y, x u * (D'.induced Y).gapSum x u =
          ((D'.induced Y).gapSet u).card +
          (if u = jY then lam * (((D'.induced Y).gapSet jY).card : ℝ) else 0) +
          (if jY ∈ (D'.induced Y).gapSet u then lam else 0) := fun u => by
        unfold OrientedDigraph.gapSum
        have hx_sum : ∑ w ∈ (D'.induced Y).gapSet u, x w =
            (((D'.induced Y).gapSet u).card : ℝ) + (if jY ∈ (D'.induced Y).gapSet u then lam else 0) := by
          have : ∀ w : Y, x w = 1 + if w = jY then lam else 0 := fun _ => rfl
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; simp
        rw [hx_sum]
        by_cases hu : u = jY
        · subst hu
          have hnot : jY ∉ (D'.induced Y).gapSet jY := fun h => ((mem_gapSet (D'.induced Y)).mp h).1 rfl
          simp [x, hnot]; ring
        · simp [x, hu]
      unfold OrientedDigraph.gapQuad
      simp_rw [hpt, Finset.sum_add_distrib]
      have hbase : ∑ u : Y, (((D'.induced Y).gapSet u).card : ℝ) = (D'.induced Y).gapQuad (fun _ => 1) := by
        unfold OrientedDigraph.gapQuad OrientedDigraph.gapSum; simp
      have hterm1 : ∑ u : Y, (if u = jY then lam * (((D'.induced Y).gapSet jY).card : ℝ) else 0) =
          lam * (((D'.induced Y).gapSet jY).card : ℝ) := by simp
      have hterm2 : ∑ u : Y, (if jY ∈ (D'.induced Y).gapSet u then lam else 0) =
          lam * (((D'.induced Y).gapSet jY).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1; congr 1
        exact congrArg Finset.card (by ext u; simp [hsym])
      rw [hbase, hterm1, hterm2, hcard_jR]
      have h1 : (D'.induced Y).gapQuad (fun _ => 1) = ∑ u : Y, (D'.induced Y).gapSum (fun _ => 1) u := by
        unfold OrientedDigraph.gapQuad; simp
      rw [h1]; ring
    -- Base gap sum on `Y`: `2 * gapQuad_Y(1) = 16 * r^2 - 16 * r + 4`.
    have hgap_base : 2 * (D'.induced Y).gapQuad (fun _ => 1) = 16 * (r : ℝ) ^ 2 - 16 * (r : ℝ) + 4 := by
      have htot : D'.gapQuad (fun _ => 1) = 4 * (r : ℝ) * (2 * (r : ℝ) - 1) := by
        unfold OrientedDigraph.gapQuad OrientedDigraph.gapSum
        simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hpt : ∀ u : V, ((D'.gapSet u).card : ℝ) = 2 * (r : ℝ) - 1 := fun u => by
          have hp := D'.partition_sum (fun _ => (1 : ℝ)) u
          unfold OrientedDigraph.outSum OrientedDigraph.inSum OrientedDigraph.gapSum at hp
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hreg u, hin_reg u, Finset.card_univ, hn_eq] at hp
          push_cast at hp; linarith
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn_eq]; push_cast; ring
      have hdiff : D'.gapQuad (fun _ => 1) = (D'.induced Y).gapQuad (fun _ => 1) + 2 * (2 * (r : ℝ) - 1) := by
        unfold OrientedDigraph.gapQuad OrientedDigraph.gapSum
        simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hgv : ((D'.gapSet v).card : ℝ) = 2 * (r : ℝ) - 1 := by
          have hp := D'.partition_sum (fun _ => (1 : ℝ)) v
          unfold OrientedDigraph.outSum OrientedDigraph.inSum OrientedDigraph.gapSum at hp
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hreg v, hin_reg v, Finset.card_univ, hn_eq] at hp
          push_cast at hp; linarith
        have h1 : ∑ u : V, ((D'.gapSet u).card : ℝ) =
            ((D'.gapSet v).card : ℝ) + ∑ u ∈ Y, ((D'.gapSet u).card : ℝ) := by
          rw [← Finset.add_sum_erase univ _ (mem_univ v)]
        have h2 : ∑ u : Y, (((D'.induced Y).gapSet u).card : ℝ) =
            ∑ u ∈ Y, (((D'.gapSet u).erase v).card : ℝ) := by
          rw [← Finset.sum_coe_sort Y]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hbij : ((D'.induced Y).gapSet u).image Subtype.val = (D'.gapSet u.1).erase v := by
            ext w; simp only [mem_image, OrientedDigraph.mem_gapSet, OrientedDigraph.mem_out_induced, mem_erase]
            constructor
            · rintro ⟨a, ⟨hane, hno1, hno2⟩, rfl⟩
              exact ⟨(Finset.mem_erase.mp a.2).1, fun h => hane (Subtype.ext h), hno1, hno2⟩
            · rintro ⟨hwne, hw_u, hno1, hno2⟩
              exact ⟨⟨w, Finset.mem_erase.mpr ⟨hwne, mem_univ w⟩⟩, ⟨fun h => hw_u (congrArg Subtype.val h), hno1, hno2⟩, rfl⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
        have h3 : ∑ u ∈ Y, ((D'.gapSet u).card : ℝ) - ∑ u ∈ Y, (((D'.gapSet u).erase v).card : ℝ) =
            ((D'.gapSet v).card : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ u ∈ Y, ((D'.gapSet u).card : ℝ) - (((D'.gapSet u).erase v).card : ℝ) =
              if u ∈ D'.gapSet v then 1 else 0 := fun u _ => by
            by_cases hu : u ∈ D'.gapSet v
            · have hv : v ∈ D'.gapSet u := D'.gapSet_symm.mp hu
              rw [ite_eq_left hu, Finset.card_erase_of_mem hv,
                  Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv⟩), Nat.cast_one]; ring
            · have hv : v ∉ D'.gapSet u := fun h => hu (D'.gapSet_symm.mp h)
              rw [ite_eq_right hu, Finset.erase_eq_of_notMem hv]; ring
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
          have hsub : Y.filter (fun u => u ∈ D'.gapSet v) = D'.gapSet v := by
            ext u; simp only [Y, mem_filter, mem_erase, mem_univ, and_true]
            exact ⟨fun h => h.2, fun h => ⟨((mem_gapSet D').mp h).1, h⟩⟩
          rw [hsub]; simp
        linarith
      linarith
    -- Combine: `0 ≤ 4 + 4 * L * lam + 16 * d * lam^2 = 4 - L^2 / (4 * d)`.
    unfold OrientedDigraph.thresholdV at htest
    have htest' : (4 * (r : ℝ)) ^ 2 ≤
        (∑ u : Y, (max 0 (4 * (r : ℝ) - 4 * (D'.induced Y).outSum x u)) ^ 2) +
          2 * (D'.induced Y).gapQuad x := by
      have hc4 : ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) - 2) = 2 := by norm_num
      have hc4' : ((4 : ℕ) : ℝ) = 4 := by norm_num
      rw [hc4, hc4'] at htest
      exact htest
    have hquad : 0 ≤ 4 + 4 * (L : ℝ) * lam + 16 * (d : ℝ) * lam ^ 2 := by
      have hL_cast : (L : ℝ) = 2 * (r : ℝ) - 1 - (Fjv : ℝ) - 8 * (c : ℝ) := by
        dsimp only [L]; push_cast; ring
      nlinarith [htest', hres_le, hgap_val, hgap_base, hL_cast]
    have hclear : 0 ≤ 16 * (d : ℝ) - (L : ℝ) ^ 2 := by
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hd_ne : (d : ℝ) ≠ 0 := hd_posR.ne'
      have heq : 4 * (d : ℝ) * (4 + 4 * (L : ℝ) * lam + 16 * (d : ℝ) * lam ^ 2) =
          16 * (d : ℝ) - (L : ℝ) ^ 2 := by
        dsimp only [lam]; field_simp; ring
      have hmul_nn : 0 ≤ 4 * (d : ℝ) * (4 + 4 * (L : ℝ) * lam + 16 * (d : ℝ) * lam ^ 2) :=
        mul_nonneg (by linarith) hquad
      linarith
    have hLZ : (L ^ 2 : ℝ) ≤ ((16 * d : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hLZ
  -- Step 3: Split `r = 2` vs `r ≥ 3`.
  by_cases hr2_eq : r = 2
  · subst hr2_eq
    -- At `r = 2`, every off-diagonal `c_{jv} = 0`!
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hc_zero : ∀ j : V, j ≠ v0 → (D'.inn j ∩ D'.inn v0).card = 0 := by
      intro j hjv
      by_contra hne
      have hc_pos : 1 ≤ (D'.inn j ∩ D'.inn v0).card := Nat.pos_of_ne_zero hne
      by_cases hgap : j ∈ D'.gapSet v0
      · have hL := hL_bound v0 j hjv.symm
        dsimp only at hL
        rw [ite_eq_left hgap] at hL
        have hd_le : ((D'.inn j \ {v0}).card : ℤ) ≤ 2 := by
          exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) (le_of_eq (hin_reg j))
        have hc_ge : (1 : ℤ) ≤ ((D'.inn j ∩ D'.inn v0).card : ℤ) := by exact_mod_cast hc_pos
        push_cast at hL; nlinarith
      · have hor : v0 ∈ D'.out j ∨ j ∈ D'.out v0 := by
          by_contra h; push Not at h
          exact hgap ((mem_gapSet D').mpr ⟨hjv, h.2, h.1⟩)
        rcases hor with hv_oj | hj_ov
        · have hL' := hL_bound j v0 hjv
          dsimp only at hL'
          have hng : v0 ∉ D'.gapSet j := fun hg => hgap (D'.gapSet_symm.mp hg)
          rw [ite_eq_right hng, Finset.inter_comm] at hL'
          have hd_1 : (D'.inn v0 \ {j}).card = 1 := by
            have : D'.inn v0 \ {j} = (D'.inn v0).erase j := by ext w; simp [and_comm]
            rw [this, Finset.card_erase_of_mem ((mem_inn D').mpr hv_oj), hin_reg v0]
          rw [hd_1] at hL'
          have hc_ge : (1 : ℤ) ≤ ((D'.inn j ∩ D'.inn v0).card : ℤ) := by exact_mod_cast hc_pos
          push_cast at hL'; nlinarith
        · have hL := hL_bound v0 j hjv.symm
          dsimp only at hL
          rw [ite_eq_right hgap] at hL
          have hd_1 : (D'.inn j \ {v0}).card = 1 := by
            have : D'.inn j \ {v0} = (D'.inn j).erase v0 := by ext w; simp [and_comm]
            rw [this, Finset.card_erase_of_mem ((mem_inn D').mpr hj_ov), hin_reg j]
          rw [hd_1] at hL
          have hc_ge : (1 : ℤ) ≤ ((D'.inn j ∩ D'.inn v0).card : ℤ) := by exact_mod_cast hc_pos
          push_cast at hL; nlinarith
    -- Yet `∑_{j ≠ v0} |I_j ∩ I_{v0}| = r * (r - 1) = 2`!
    have hsum_c : ∑ j ∈ univ.erase v0, (D'.inn j ∩ D'.inn v0).card = 2 := by
      calc ∑ j ∈ univ.erase v0, (D'.inn j ∩ D'.inn v0).card
          = ∑ j ∈ univ.erase v0, ∑ u ∈ D'.inn v0, if j ∈ D'.out u then 1 else 0 :=
            Finset.sum_congr rfl fun j _ => by
              rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
              exact Finset.sum_congr rfl fun u _ => by simp [OrientedDigraph.mem_inn]
        _ = ∑ u ∈ D'.inn v0, ∑ j ∈ univ.erase v0, if j ∈ D'.out u then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ D'.inn v0, ((D'.out u).erase v0).card := Finset.sum_congr rfl fun u _ => by
              rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext j; simp [and_comm]
        _ = ∑ _u ∈ D'.inn v0, 1 := Finset.sum_congr rfl fun u hu => by
              rw [Finset.card_erase_of_mem ((mem_inn D').mp hu), hreg u]
        _ = 2 := by simp [hin_reg v0]
    have hzero : ∑ j ∈ univ.erase v0, (D'.inn j ∩ D'.inn v0).card = 0 :=
      Finset.sum_eq_zero fun j hj => hc_zero j (Finset.mem_erase.mp hj).1
    omega
  · -- Case `r ≥ 3`: trace-Cauchy `‖A²‖_F² ≤ ‖AᵀA‖_F²`!
    have hr3 : 3 ≤ r := by omega
    let k : ℕ :=
      if r = 3 then 1 else if r = 4 then 1 else if r = 5 then 2
      else if r = 6 then 2 else if r = 7 then 2 else if r = 8 then 3
      else (5 * r) / 12
    have hc_le_k : ∀ v j : V, v ≠ j → (D'.inn j ∩ D'.inn v).card ≤ k := by
      intro v j hvj
      have hL := hL_bound v j hvj
      dsimp only at hL
      have hd_le : ((D'.inn j \ {v}).card : ℤ) ≤ (r : ℤ) := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) (le_of_eq (hin_reg j))
      have hF_le : (if j ∈ D'.gapSet v then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> omega
      set c := (D'.inn j ∩ D'.inn v).card
      by_cases hsmall : 8 * c < 2 * r
      · dsimp only [k]
        split_ifs <;> omega
      · have hsq' : (8 * (c : ℤ) - (2 * (r : ℤ) - 1)) ^ 2 ≤ 16 * (r : ℤ) := by
          have h1 : 8 * (c : ℤ) - (2 * (r : ℤ) - 1) ≤
              -(2 * (r : ℤ) - 1 - (if j ∈ D'.gapSet v then 1 else 0) - 8 * (c : ℤ)) := by
            split_ifs <;> linarith
          have h2 : 0 ≤ 8 * (c : ℤ) - (2 * (r : ℤ) - 1) := by omega
          nlinarith
        dsimp only [k]
        split_ifs with h3 h4 h5 h6 h7 h8
        · subst h3; have hsq3 : (8 * (c : ℤ) - 5) ^ 2 ≤ 48 := hsq'
          have : (c : ℤ) ≤ 1 := by nlinarith
          exact_mod_cast this
        · subst h4; have hsq4 : (8 * (c : ℤ) - 7) ^ 2 ≤ 64 := hsq'
          have : (c : ℤ) ≤ 1 := by nlinarith
          exact_mod_cast this
        · subst h5; have hsq5 : (8 * (c : ℤ) - 9) ^ 2 ≤ 80 := hsq'
          have : (c : ℤ) ≤ 2 := by nlinarith
          exact_mod_cast this
        · subst h6; have hsq6 : (8 * (c : ℤ) - 11) ^ 2 ≤ 96 := hsq'
          have : (c : ℤ) ≤ 2 := by nlinarith
          exact_mod_cast this
        · subst h7; have hsq7 : (8 * (c : ℤ) - 13) ^ 2 ≤ 112 := hsq'
          have : (c : ℤ) ≤ 2 := by nlinarith
          exact_mod_cast this
        · subst h8; have hsq8 : (8 * (c : ℤ) - 15) ^ 2 ≤ 128 := hsq'
          have : (c : ℤ) ≤ 3 := by nlinarith
          exact_mod_cast this
        · have hr9 : 9 ≤ r := by omega
          have hdiv : 12 * (5 * r / 12) + 11 ≥ 5 * r := by omega
          by_contra hgt; push Not at hgt
          have hcz : (c : ℤ) ≥ ((5 * r / 12 : ℕ) : ℤ) + 1 := by omega
          have h12 : (12 : ℤ) * (c : ℤ) ≥ 5 * (r : ℤ) + 1 := by omega
          nlinarith
    -- Define `A, A2, C` as `Matrix V V ℝ`.
    let A : Matrix V V ℝ := fun i j => if j ∈ D'.out i then 1 else 0
    let A2 : Matrix V V ℝ := A * A
    let C : Matrix V V ℝ := Aᵀ * A
    have hA_row : ∀ i : V, ∑ j : V, A i j = (r : ℝ) := fun i => by
      simp [A, hreg i]
    have hA_col : ∀ j : V, ∑ i : V, A i j = (r : ℝ) := fun j => by
      have : (univ.filter fun i : V => j ∈ D'.out i) = D'.inn j := by ext i; simp
      simp [A, this, hin_reg j]
    -- `‖A2‖_F² ≤ ‖C‖_F²` via `Tr((A2)ᵀ A2) = Tr(C (A Aᵀ)) ≤ ‖C‖_F ‖A Aᵀ‖_F = ‖C‖_F²`.
    have hFrob_le : ∑ i : V, ∑ j : V, (A2 i j) ^ 2 ≤ ∑ i : V, ∑ j : V, (C i j) ^ 2 := by
      let B : Matrix V V ℝ := A * Aᵀ
      have htr1 : ∑ i : V, ∑ j : V, (A2 i j) ^ 2 = ∑ i : V, ∑ j : V, C i j * B i j := by
        have hL : ∑ i : V, ∑ j : V, (A2 i j) ^ 2 = (A2ᵀ * A2).trace := by
          rw [Matrix.trace]
          calc ∑ i : V, ∑ j : V, (A2 i j) ^ 2
              = ∑ j : V, ∑ i : V, (A2 i j) ^ 2 := Finset.sum_comm
            _ = ∑ j : V, (A2ᵀ * A2) j j := Finset.sum_congr rfl fun j _ => by
                simp [Matrix.mul_apply, sq]
        have hR : ∑ i : V, ∑ j : V, C i j * B i j = (Cᵀ * B).trace := by
          rw [Matrix.trace]
          calc ∑ i : V, ∑ j : V, C i j * B i j
              = ∑ j : V, ∑ i : V, C i j * B i j := Finset.sum_comm
            _ = ∑ j : V, (Cᵀ * B) j j := Finset.sum_congr rfl fun j _ => by
                simp [Matrix.mul_apply]
        have hCsym : Cᵀ = C := by simp [C, Matrix.transpose_mul]
        rw [hL, hR, hCsym]
        dsimp only [A2, C, B]
        rw [Matrix.transpose_mul]
        calc (Aᵀ * Aᵀ * (A * A)).trace
            = (Aᵀ * (Aᵀ * A) * A).trace := by simp [Matrix.mul_assoc]
          _ = (A * (Aᵀ * (Aᵀ * A))).trace := Matrix.trace_mul_comm _ _
          _ = ((A * Aᵀ) * (Aᵀ * A)).trace := by simp [Matrix.mul_assoc]
          _ = ((Aᵀ * A) * (A * Aᵀ)).trace := Matrix.trace_mul_comm _ _
      have hB_sq : ∑ i : V, ∑ j : V, (B i j) ^ 2 = ∑ i : V, ∑ j : V, (C i j) ^ 2 := by
        have h1 : ∑ i : V, ∑ j : V, (B i j) ^ 2 = (B * B).trace := by
          have hBs : Bᵀ = B := by simp [B, Matrix.transpose_mul]
          rw [Matrix.trace]
          calc ∑ i : V, ∑ j : V, (B i j) ^ 2
              = ∑ j : V, ∑ i : V, B j i * B i j := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                  have := congrFun (congrFun hBs j) i; dsimp only [Matrix.transpose_apply] at this; rw [this, sq]
            _ = ∑ j : V, (B * B) j j := Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]
        have h2 : ∑ i : V, ∑ j : V, (C i j) ^ 2 = (C * C).trace := by
          have hCs : Cᵀ = C := by simp [C, Matrix.transpose_mul]
          rw [Matrix.trace]
          calc ∑ i : V, ∑ j : V, (C i j) ^ 2
              = ∑ j : V, ∑ i : V, C j i * C i j := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                  have := congrFun (congrFun hCs j) i; dsimp only [Matrix.transpose_apply] at this; rw [this, sq]
            _ = ∑ j : V, (C * C) j j := Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]
        rw [h1, h2]; dsimp only [B, C]
        calc (A * Aᵀ * (A * Aᵀ)).trace
            = (A * (Aᵀ * A * Aᵀ)).trace := by simp [Matrix.mul_assoc]
          _ = (Aᵀ * A * Aᵀ * A).trace := Matrix.trace_mul_comm _ _
          _ = (Aᵀ * A * (Aᵀ * A)).trace := by simp [Matrix.mul_assoc]
      rw [htr1]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
        (fun p => C p.1 p.2) (fun p => B p.1 p.2)
      simp only [Fintype.sum_prod_type] at hcs
      rw [hB_sq] at hcs
      have hnn : 0 ≤ ∑ i : V, ∑ j : V, (C i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    -- Upper bound: `‖C‖_F² ≤ n * (r^2 + k * r * (r - 1))`.
    have hC_ub : ∑ i : V, ∑ j : V, (C i j) ^ 2 ≤
        (Fintype.card V : ℝ) * ((r : ℝ) ^ 2 + (k : ℝ) * (r : ℝ) * ((r : ℝ) - 1)) := by
      have hC_eq : ∀ i j : V, C i j = ((D'.inn i ∩ D'.inn j).card : ℝ) := fun i j => by
        rw [show C i j = ∑ u : V, Aᵀ i u * A u j from Matrix.mul_apply]
        have : ∀ u : V, Aᵀ i u * A u j = if u ∈ D'.inn i ∩ D'.inn j then (1 : ℝ) else 0 := fun u => by
          change (if i ∈ D'.out u then (1 : ℝ) else 0) * (if j ∈ D'.out u then 1 else 0) = _
          by_cases h1 : i ∈ D'.out u <;> by_cases h2 : j ∈ D'.out u <;>
            simp [h1, h2, mem_inter, OrientedDigraph.mem_inn]
        simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact congrArg (fun s : Finset V => (s.card : ℝ)) (by ext u; simp)
      have hrow_sum : ∀ v : V, ∑ j ∈ univ.erase v, ((D'.inn j ∩ D'.inn v).card : ℝ) =
          (r : ℝ) * ((r : ℝ) - 1) := fun v => by
        have hnat : ∑ j ∈ univ.erase v, (D'.inn j ∩ D'.inn v).card = r * (r - 1) := by
          calc ∑ j ∈ univ.erase v, (D'.inn j ∩ D'.inn v).card
              = ∑ j ∈ univ.erase v, ∑ u ∈ D'.inn v, if j ∈ D'.out u then 1 else 0 :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
                  exact Finset.sum_congr rfl fun u _ => by simp [OrientedDigraph.mem_inn]
            _ = ∑ u ∈ D'.inn v, ∑ j ∈ univ.erase v, if j ∈ D'.out u then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ D'.inn v, ((D'.out u).erase v).card := Finset.sum_congr rfl fun u _ => by
                  rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext j; simp [and_comm]
            _ = ∑ _u ∈ D'.inn v, (r - 1) := Finset.sum_congr rfl fun u hu => by
                  rw [Finset.card_erase_of_mem ((mem_inn D').mp hu), hreg u]
            _ = r * (r - 1) := by simp [hin_reg v]
        have : (∑ j ∈ univ.erase v, ((D'.inn j ∩ D'.inn v).card : ℝ)) = (r * (r - 1) : ℕ) := by
          exact_mod_cast hnat
        rw [this, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hrow_le : ∀ v : V, ∑ j : V, (C j v) ^ 2 ≤
          (r : ℝ) ^ 2 + (k : ℝ) * (r : ℝ) * ((r : ℝ) - 1) := fun v => by
        rw [← Finset.add_sum_erase univ _ (mem_univ v), hC_eq v v, Finset.inter_self, hin_reg v]
        have hsum_le : ∑ j ∈ univ.erase v, (C j v) ^ 2 ≤
            (k : ℝ) * ∑ j ∈ univ.erase v, ((D'.inn j ∩ D'.inn v).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [hC_eq j v]
          have hck : ((D'.inn j ∩ D'.inn v).card : ℝ) ≤ (k : ℝ) :=
            Nat.cast_le.mpr (hc_le_k v j (Finset.mem_erase.mp hj).1.symm)
          have hnn : 0 ≤ ((D'.inn j ∩ D'.inn v).card : ℝ) := Nat.cast_nonneg _
          nlinarith
        rw [hrow_sum v] at hsum_le; linarith
      calc ∑ i : V, ∑ j : V, (C i j) ^ 2
          = ∑ j : V, ∑ i : V, (C i j) ^ 2 := Finset.sum_comm
        _ ≤ ∑ _j : V, ((r : ℝ) ^ 2 + (k : ℝ) * (r : ℝ) * ((r : ℝ) - 1)) :=
            Finset.sum_le_sum fun j _ => hrow_le j
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    -- Lower bound on `‖A2‖_F²` using `QFree 4` (support of `A2` is asymmetric and loopless!).
    let supp : Finset (V × V) := univ.filter fun p => A2 p.1 p.2 ≠ 0
    have hA2_nat : ∀ i j : V, ∃ m : ℕ, A2 i j = (m : ℝ) := fun i j => by
      refine ⟨(D'.out i ∩ D'.inn j).card, ?_⟩
      rw [show A2 i j = ∑ u : V, A i u * A u j from Matrix.mul_apply]
      have : ∀ u : V, A i u * A u j = if u ∈ D'.out i ∩ D'.inn j then (1 : ℝ) else 0 := fun u => by
        change (if u ∈ D'.out i then (1 : ℝ) else 0) * (if j ∈ D'.out u then 1 else 0) = _
        by_cases h1 : u ∈ D'.out i <;> by_cases h2 : j ∈ D'.out u <;>
          simp [h1, h2, mem_inter, OrientedDigraph.mem_inn]
      simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact congrArg (fun s : Finset V => (s.card : ℝ)) (by ext u; simp)
    have hsupp_card : 2 * supp.card ≤ Fintype.card V * (Fintype.card V - 1) := by
      have hdisj : Disjoint supp (supp.image Prod.swap) := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_image.mp h2 with ⟨p', hp', rfl⟩
        have hnz1 : A2 p'.2 p'.1 ≠ 0 := (Finset.mem_filter.mp h1).2
        have hnz2 : A2 p'.1 p'.2 ≠ 0 := (Finset.mem_filter.mp hp').2
        have hwalk2 : ∀ a b : V, A2 a b ≠ 0 → ∃ w : V, w ∈ D'.out a ∧ b ∈ D'.out w := fun a b hnz => by
          rw [show A2 a b = ∑ u : V, A a u * A u b from Matrix.mul_apply] at hnz
          obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          change (if w ∈ D'.out a then (1 : ℝ) else 0) * (if b ∈ D'.out w then 1 else 0) ≠ 0 at hw
          split_ifs at hw with h1' h2'
          · exact ⟨w, h1', h2'⟩
          · simp at hw
          · simp at hw
          · simp at hw
        obtain ⟨w1, ha1, hb1⟩ := hwalk2 p'.2 p'.1 hnz1
        obtain ⟨w2, ha2, hb2⟩ := hwalk2 p'.1 p'.2 hnz2
        exact hQF' 4 (by omega) le_rfl p'.1
          (OrientedDigraph.DirWalk.cons ha2 (OrientedDigraph.DirWalk.cons hb2
            (OrientedDigraph.DirWalk.cons ha1 (OrientedDigraph.DirWalk.cons hb1 (OrientedDigraph.DirWalk.nil _)))))
      have hsub_off : supp ∪ supp.image Prod.swap ⊆ (univ : Finset V).offDiag := fun p hp => by
        have hne : p.1 ≠ p.2 := fun heq => by
          have hnz : A2 p.1 p.1 ≠ 0 := by
            rcases Finset.mem_union.mp hp with h | h
            · exact heq ▸ (Finset.mem_filter.mp h).2
            · rcases Finset.mem_image.mp h with ⟨p', hp', hp_eq⟩
              have := (Finset.mem_filter.mp hp').2
              have hp1 : p'.1 = p.1 := by rw [show p'.1 = p.2 from (congrArg Prod.snd hp_eq).symm ▸ rfl]; exact heq.symm
              have hp2 : p'.2 = p.1 := (congrArg Prod.fst hp_eq)
              rw [hp1, hp2] at this; exact this
          rw [show A2 p.1 p.1 = ∑ u : V, A p.1 u * A u p.1 from Matrix.mul_apply] at hnz
          obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          change (if w ∈ D'.out p.1 then (1 : ℝ) else 0) * (if p.1 ∈ D'.out w then 1 else 0) ≠ 0 at hw
          split_ifs at hw with h1' h2'
          · exact D'.oriented p.1 w h1' h2'
          · simp at hw
          · simp at hw
          · simp at hw
        exact Finset.mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hne⟩
      have hle := Finset.card_le_card hsub_off
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective,
          Finset.offDiag_card, Finset.card_univ] at hle
      have : Fintype.card V * Fintype.card V - Fintype.card V = Fintype.card V * (Fintype.card V - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    have hA2_sum : ∑ p ∈ supp, A2 p.1 p.2 = (Fintype.card V : ℝ) * (r : ℝ) ^ 2 := by
      have hall : ∑ p ∈ supp, A2 p.1 p.2 = ∑ i : V, ∑ j : V, A2 i j := by
        have hprod : ∑ i : V, ∑ j : V, A2 i j = ∑ p : V × V, A2 p.1 p.2 :=
          (Fintype.sum_prod_type (f := fun p : V × V => A2 p.1 p.2)).symm
        rw [hprod]
        exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
          simpa [supp] using hp
      rw [hall]
      calc ∑ i : V, ∑ j : V, A2 i j
          = ∑ i : V, ∑ w : V, A i w * ∑ j : V, A w j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hstep : ∀ j : V, A2 i j = ∑ w : V, A i w * A w j := fun j => Matrix.mul_apply
            simp_rw [hstep]
            calc ∑ j : V, ∑ w : V, A i w * A w j
                = ∑ w : V, ∑ j : V, A i w * A w j := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
        _ = (Fintype.card V : ℝ) * (r : ℝ) ^ 2 := by
            simp_rw [hA_row, ← Finset.sum_mul, hA_row]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hA2_frob : ∑ p ∈ supp, (A2 p.1 p.2) ^ 2 = ∑ i : V, ∑ j : V, (A2 i j) ^ 2 := by
      have hprod : ∑ i : V, ∑ j : V, (A2 i j) ^ 2 = ∑ p : V × V, (A2 p.1 p.2) ^ 2 :=
        (Fintype.sum_prod_type (f := fun p : V × V => (A2 p.1 p.2) ^ 2)).symm
      rw [hprod]
      exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
        have : A2 p.1 p.2 = 0 := by simpa [supp] using hp
        simp [this]
    -- Final arithmetic contradiction for every `r ≥ 3`!
    have hcomb : ∑ p ∈ supp, (A2 p.1 p.2) ^ 2 ≤
        (Fintype.card V : ℝ) * ((r : ℝ) ^ 2 + (k : ℝ) * (r : ℝ) * ((r : ℝ) - 1)) := by
      linarith [hA2_frob, hFrob_le, hC_ub]
    by_cases hr3_eq : r = 3
    · subst hr3_eq
      have hnat_lb : 3 * ∑ p ∈ supp, A2 p.1 p.2 ≤ (∑ p ∈ supp, (A2 p.1 p.2) ^ 2) + 2 * (supp.card : ℝ) := by
        choose fn hfn using fun p : V × V => hA2_nat p.1 p.2
        have h := sum_sq_ge_three_sum_sub_two_card supp (fun p => fn p)
        have hcast : (3 : ℝ) * ∑ p ∈ supp, (fn p : ℝ) ≤ (∑ p ∈ supp, (fn p : ℝ) ^ 2) + 2 * (supp.card : ℝ) := by
          exact_mod_cast h
        simp_rw [← hfn] at hcast; exact hcast
      have hsc : (supp.card : ℝ) ≤ 66 := by
        rw [hn_eq] at hsupp_card; exact_mod_cast (by omega : supp.card ≤ 66)
      rw [hA2_sum, hn_eq] at hnat_lb
      rw [hn_eq] at hcomb
      dsimp only [k] at hcomb
      norm_num at hnat_lb hcomb; linarith
    · -- For `r ≥ 4`, Cauchy–Schwarz alone suffices!
      have hcs : (∑ p ∈ supp, A2 p.1 p.2) ^ 2 ≤ (supp.card : ℝ) * ∑ p ∈ supp, (A2 p.1 p.2) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq supp (fun _ => (1 : ℝ)) (fun p => A2 p.1 p.2)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this; exact this
      rw [hA2_sum] at hcs
      have hn_r : (Fintype.card V : ℝ) = 4 * (r : ℝ) := by exact_mod_cast hn_eq
      have hsc_le : 2 * (supp.card : ℝ) ≤ (4 * (r : ℝ)) * (4 * (r : ℝ) - 1) := by
        rw [hn_eq] at hsupp_card
        have : (2 * supp.card : ℝ) ≤ ((4 * r) * (4 * r - 1) : ℕ) := by exact_mod_cast hsupp_card
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4 * r)] at this
        push_cast at this; linarith
      have hr4 : 4 ≤ r := by omega
      have hk_bd : 2 * ((r : ℝ) ^ 2 + (k : ℝ) * (r : ℝ) * ((r : ℝ) - 1)) * (4 * (r : ℝ) - 1) <
          4 * (r : ℝ) ^ 4 := by
        by_cases hle8 : r ≤ 8
        · have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · have hk1 : k = 1 := by simp [k]
            rw [hk1]; norm_num
          · have hk2 : k = 2 := by simp [k]
            rw [hk2]; norm_num
          · have hk2 : k = 2 := by simp [k]
            rw [hk2]; norm_num
          · have hk2 : k = 2 := by simp [k]
            rw [hk2]; norm_num
          · have hk3 : k = 3 := by simp [k]
            rw [hk3]; norm_num
        · have hr9n : 9 ≤ r := by omega
          have hk_eq : k = (5 * r) / 12 := by
            dsimp only [k]; split_ifs <;> omega
          have hk_mul : 12 * k ≤ 5 * r := by
            rw [hk_eq]; exact Nat.mul_div_le (5 * r) 12
          have hk_le : (12 : ℝ) * (k : ℝ) ≤ 5 * (r : ℝ) := by
            have hR : ((12 * k : ℕ) : ℝ) ≤ ((5 * r : ℕ) : ℝ) := Nat.cast_le.mpr hk_mul
            push_cast at hR; exact hR
          have hr9 : (9 : ℝ) ≤ (r : ℝ) := by
            have hR : ((9 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr9n
            push_cast at hR; exact hR
          exact quartic_core_ge9 (r : ℝ) (k : ℝ) hr9 hk_le
      have hcomb_nn : 0 ≤ ∑ p ∈ supp, (A2 p.1 p.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [hn_r] at hcs hcomb
      exact final_cs_contradiction (r : ℝ) (k : ℝ) (supp.card : ℝ) (∑ p ∈ supp, (A2 p.1 p.2) ^ 2)
        (Nat.cast_le.mpr hr4) hcomb_nn hcs hsc_le hcomb hk_bd

/-- **Turn 22 Theorem 6 Corollary:** At `q = 3` and `q = 4`, any minimum-order failure of
`SatisfiesThreshold q` already satisfies ordinary `CH(q)` (`q * r + 1 ≤ n`)! -/
theorem min_threshold_failure_satisfies_CH_q3_q4 {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {q r : ℕ} (hq : q = 3 ∨ q = 4) (hr : 0 < r)
    (D : OrientedDigraph V) (hQF : D.QFree q)
    (hdeg : ∀ i, r ≤ (D.out i).card)
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ univ → SatisfiesThreshold q (D.induced S)) :
    q * r + 1 ≤ Fintype.card V := by
  by_contra hlt; push Not at hlt
  obtain ⟨v, hv⟩ := ordinary_CH_failure_has_threshold_deletion_q3_q4 hq hr (by omega) D hQF hdeg
  have hne : (univ.erase v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard : (univ.erase v).card = 0 := by rw [hemp]; simp
    rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ] at hcard
    have h1 : Fintype.card V = 1 := by
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
    have := Finset.card_le_univ (D.out u)
    have hnot : u ∉ D.out u := D.loopless u
    have : (D.out u).card = 0 := by
      have hsub : D.out u ⊆ ∅ := fun w hw => by rw [hu w] at hw; exact absurd hw hnot
      rw [Finset.subset_empty.mp hsub]; simp
    have := hdeg u; omega
  have hne_univ : univ.erase v ≠ univ := fun h => by
    have : v ∈ univ.erase v := by rw [h]; exact mem_univ v
    exact (Finset.mem_erase.mp this).1 rfl
  exact hv (hproper (univ.erase v) hne hne_univ)

end DATG.ArcVar
