/-
  LeanCH/DATG/RadiusOneAndCoveringQP.lean
  Standalone Lean 4.35 formalization of DATG Batch 5 — Module 11:
  Turn 23 (`research/dag_ch/dag_turn23_trackA.md`, §§1–6):
    1. Exact implications (§1):
       `SatisfiesRadiusOne q D → SatisfiesThreshold q D → SatisfiesCoveringQP q D → CH(q)`,
       and `h * coveringQ q D z = q * (∑ z)² - 2 * ∑ z_i * (B z)_i`.
    2. Theorem 1 (`§2 (1)–(3)`): Radius-one fiber induction at `q = 3` and `q = 4`,
       yielding `SatisfiesRadiusOne q` on all DAGs, all acyclic-`O_i` graphs, and all
       admissible cyclic intervals `C_N^{1..k}` (`N ≥ q k + 1`), and showing every
       least-order failure of `SatisfiesRadiusOne q` (`q ∈ {3, 4}`) has a sinkless
       nonempty out-neighborhood.
    3. Theorem 2 (`§2 (4)`): Disjoint terminal sets `C_j ⊆ O_i` (`∑ T(C_j) ≤ ∑ T(S_j)`)
       proving `SatisfiesRadiusOne q` at `q = 3, 4`, plus arbitrary substitution closure.
    4. Theorem 3 (`§2`): Bare-first-moment proof of `SatisfiesThreshold 3` for the
       unbounded-root sinkless cycle-root class (including independent or `C_4` out-neighborhoods
       with no arc between cycle roots).
    5. Theorem 4 (`§3 (5)–(6)`): Uncapped sharpened Euclidean-ball obstruction at any
       strict violation of `V_D(x; b) ≥ b²` (and `D_{q, 1} ≥ 0`).
    6. Theorems 5 & 6 (`§4 (11)–(16)`): Mod-`d` arithmetic (`d = q / gcd(q, q - 2) > 1`),
       nonvanishing of every principal minor of `T_B = Uᵀ L U`, unique rational face
       candidate per slack set `S`, strict complementarity (`s_S ≡ -1`, `z ≡ μ ≡ 1_{Sᶜ}`,
       `m ≡ |Sᶜ|` mod `d`), and exact unclipped reversal identities `(14)–(16)`.
    7. Theorem 8 (`§6 (20)–(21)`): Simultaneous double-packing (`B w ≤ 1 ∧ Bᵀ w ≤ 1`)
       excludes every solution of the paired Rayleigh equations at every `q ≥ 3`.

  Self-contained (`import Mathlib`), 0 `sorry`, 0 `native_decide`, 0 `admit`,
  strict axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

open scoped BigOperators Matrix
open Finset

namespace DATG.Turn23

/-! ### 0. Core Definitions: Oriented Digraphs, Girth, Threshold, Radius-One, Covering QP -/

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

/-- Directed walk of length `k` from `u` to `v`. -/
inductive DirWalk (D : OrientedDigraph V) : ℕ → V → V → Prop
  | nil (u : V) : DirWalk D 0 u u
  | cons {k : ℕ} {u w v : V} : w ∈ D.out u → DirWalk D k w v → DirWalk D (k + 1) u v

omit [Fintype V] in
lemma DirWalk.trans {D : OrientedDigraph V} {m n : ℕ} {u v w : V}
    (h1 : D.DirWalk m u v) (h2 : D.DirWalk n v w) : D.DirWalk (m + n) u w := by
  induction h1 with
  | nil _ => simpa using h2
  | cons he _ ih => rw [Nat.succ_add]; exact DirWalk.cons he (ih h2)

/-- Directed girth strictly greater than `q`: no closed directed walk of length `1 ≤ k ≤ q`. -/
def QFree (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ u, ¬ D.DirWalk k u u

omit [Fintype V] in
lemma qfree_no_triangle {q : ℕ} {D : OrientedDigraph V} (hQF : D.QFree q) (hq : 3 ≤ q)
    {a b c : V} (hab : b ∈ D.out a) (hbc : c ∈ D.out b) (hca : a ∈ D.out c) : False :=
  hQF 3 (by omega) hq a (DirWalk.cons hab (DirWalk.cons hbc (DirWalk.cons hca (DirWalk.nil a))))

omit [Fintype V] in
lemma qfree_no_4cycle {q : ℕ} {D : OrientedDigraph V} (hQF : D.QFree q) (hq : 4 ≤ q)
    {a b c d : V} (hab : b ∈ D.out a) (hbc : c ∈ D.out b) (hcd : d ∈ D.out c) (hda : a ∈ D.out d) : False :=
  hQF 4 (by omega) hq a
    (DirWalk.cons hab (DirWalk.cons hbc (DirWalk.cons hcd (DirWalk.cons hda (DirWalk.nil a)))))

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

noncomputable def outSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.out i, x j
noncomputable def inSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.inn i, x j
noncomputable def gapSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.gapSet i, x j
noncomputable def gapQuad (D : OrientedDigraph V) (x : V → ℝ) : ℝ := ∑ i : V, x i * D.gapSum x i
noncomputable def unorderedGap (D : OrientedDigraph V) (x : V → ℝ) : ℝ := D.gapQuad x / 2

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
      exact ⟨⟨u, (Finset.mem_inter.mp hu).2⟩, (mem_gapSet (D.induced S)).mpr
        ⟨fun heq => h.1 (congrArg Subtype.val heq),
         fun h1 => h.2.1 ((mem_out_induced D S _ _).mp h1),
         fun h2 => h.2.2 ((mem_out_induced D S _ _).mp h2)⟩, rfl⟩)
    (fun _ _ => rfl)

lemma gapQuad_induced (D : OrientedDigraph V) (S : Finset V) (x : V → ℝ) :
    (D.induced S).gapQuad (fun u => x u.1) = ∑ i ∈ S, x i * ∑ u ∈ D.gapSet i ∩ S, x u := by
  unfold gapQuad
  rw [Finset.sum_congr rfl fun i _ => congrArg (x i.1 * ·) (gapSum_induced D S x i)]
  exact Finset.sum_coe_sort S (fun i => x i * ∑ u ∈ D.gapSet i ∩ S, x u)

lemma gapQuad_nonneg (D : OrientedDigraph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ D.gapQuad x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)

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

/-- The threshold functional `V_D(x; b) = ∑ (max(0, b - q (Ax)_i))² + (q/(q-2)) xᵀ F x`. -/
noncomputable def thresholdV (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) +
    ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad x

def SatisfiesThreshold (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ∀ b : ℝ, 0 ≤ b → b ^ 2 ≤ thresholdV q D x b

/-- The radius-one local minimum `l_i = min_{j ∈ {i} ∪ O_i} ((Ax)_j + v_j)`. -/
noncomputable def radiusOneL (D : OrientedDigraph V) (x v : V → ℝ) (i : V) : ℝ :=
  (insert i (D.out i)).inf' (Finset.insert_nonempty i _) fun j => D.outSum x j + v j

/-- Weighted average `W = ∑_i x_i * l_i`. -/
noncomputable def radiusOneW (D : OrientedDigraph V) (x v : V → ℝ) : ℝ :=
  ∑ i : V, x i * D.radiusOneL x v i

/-- Normalized radius-one functional `D_{q,1}/q² = ∑ v_i² + (2/(q(q-2))) T(x) - W²`. -/
noncomputable def radiusOneD (q : ℕ) (D : OrientedDigraph V) (x v : V → ℝ) : ℝ :=
  (∑ i : V, (v i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x - (D.radiusOneW x v) ^ 2

/-- The exact radius-one property `(1)` on all mass-one nonnegative `x` and nonnegative `v`. -/
def SatisfiesRadiusOne (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ x v : V → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ v i) → (∑ i : V, x i = 1) →
    0 ≤ D.radiusOneD q x v

/-- Covering quadratic `Q_D(z) = ∑ z_i² + (q/(q-2)) zᵀ F z`. -/
noncomputable def coveringQ (q : ℕ) (D : OrientedDigraph V) (z : V → ℝ) : ℝ :=
  (∑ i : V, (z i) ^ 2) + ((q : ℝ) / ((q : ℝ) - 2)) * D.gapQuad z

/-- Covering QP property: `∀ z ≥ 0, (I + q A) z ≥ 1 → Q_D(z) ≥ 1`. -/
def SatisfiesCoveringQP (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → (∀ i, 1 ≤ z i + (q : ℝ) * D.outSum z i) → 1 ≤ D.coveringQ q z

/-- A graph `D` is acyclic (a DAG): no nonempty directed cycle. -/
def IsDAG (D : OrientedDigraph V) : Prop :=
  ∀ k, 1 ≤ k → ∀ u, ¬ D.DirWalk k u u

/-- A cyclic interval digraph `C_N^{1..k}` on `Fin N`. -/
def cyclicInterval (N k : ℕ) (hk : 2 * k < N) : OrientedDigraph (Fin N) where
  out i := univ.filter fun j : Fin N => 1 ≤ (j - i).val ∧ (j - i).val ≤ k
  loopless i := by
    have : NeZero N := ⟨by omega⟩
    simp only [mem_filter, mem_univ, true_and, sub_self, Fin.val_zero]; omega
  oriented i j h1 h2 := by
    have : NeZero N := ⟨by omega⟩
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    have hsum : (j - i) + (i - j) = 0 := by abel
    have hval := congrArg Fin.val hsum
    rw [Fin.val_add, Fin.val_zero] at hval
    have hpos : 0 < (j - i).val + (i - j).val := by omega
    have hlt : (j - i).val + (i - j).val < N := by omega
    rw [Nat.mod_eq_of_lt hlt] at hval
    omega

/-- Digraph substitution `G[H]` (uniformly indexed fiber family `H i : OrientedDigraph (W i)`). -/
def subst (G : OrientedDigraph V) {W : V → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (H : ∀ i, OrientedDigraph (W i)) : OrientedDigraph (Σ i, W i) where
  out p := univ.filter fun q : Σ i, W i =>
    (∃ h : q.1 = p.1, (h ▸ q.2) ∈ (H p.1).out p.2) ∨ q.1 ∈ G.out p.1
  loopless p := by
    simp only [mem_filter, mem_univ, true_and, not_or, not_exists]
    exact ⟨fun _ => (H p.1).loopless p.2, G.loopless p.1⟩
  oriented p q hp hq := by
    simp only [mem_filter, mem_univ, true_and] at hp hq
    rcases hp with ⟨h1, h2⟩ | h1
    · rcases hq with ⟨h3, h4⟩ | h3
      · cases p with | mk p1 pw =>
        cases q with | mk q1 qw =>
        dsimp at h1 h2 h3 h4; subst h1; exact (H q1).oriented pw qw h2 h4
      · exact G.loopless p.1 (h1 ▸ h3)
    · rcases hq with ⟨h3, _⟩ | h3
      · exact G.loopless p.1 (h3 ▸ h1)
      · exact G.oriented p.1 q.1 h1 h3

end OrientedDigraph

open OrientedDigraph

/-! ### Helper Inequalities -/

private lemma cs_two_term {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d ≤ Real.sqrt (a + b) * Real.sqrt (c + d) := by
  have h1 : (Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d) ^ 2 ≤ (a + b) * (c + d) := by
    have ha2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
    have hb2 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
    have hc2 : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc
    have hd2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd
    have hdiff : 0 ≤ (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c) ^ 2 := sq_nonneg _
    nlinarith only [ha2, hb2, hc2, hd2, hdiff]
  have h2 : (Real.sqrt (a + b) * Real.sqrt (c + d)) ^ 2 = (a + b) * (c + d) := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg ha hb), Real.sq_sqrt (add_nonneg hc hd)]
  have hnn_l : 0 ≤ Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d := by positivity
  have hnn_r : 0 ≤ Real.sqrt (a + b) * Real.sqrt (c + d) := by positivity
  nlinarith only [h1, h2, hnn_l, hnn_r]

/-! ### 1. Exact Implications (`dag_turn23_trackA.md`, §1) -/

/-- Exact identity: `h * Q_D(z) = q * (∑ z)² - 2 * ∑ z_i * (z_i + q (Az)_i)`. -/
theorem coveringQ_eq_sq_sub {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) (z : V → ℝ) :
    ((q : ℝ) - 2) * D.coveringQ q z =
      (q : ℝ) * (∑ i : V, z i) ^ 2 - 2 * ∑ i : V, z i * (z i + (q : ℝ) * D.outSum z i) := by
  have hh_ne : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  unfold OrientedDigraph.coveringQ
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hh_ne, D.gapQuad_eq_sq_sub z]
  have hsp : ∑ i : V, z i * (z i + (q : ℝ) * D.outSum z i) =
      (∑ i : V, (z i) ^ 2) + (q : ℝ) * ∑ i : V, z i * D.outSum z i := by
    rw [Finset.sum_congr rfl fun i _ => show z i * (z i + (q : ℝ) * D.outSum z i) =
        (z i) ^ 2 + (q : ℝ) * (z i * D.outSum z i) by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsp]; ring

/-- Homogeneous scaling of the radius-one inequality to arbitrary mass `X ≥ 0`. -/
lemma radiusOne_homogeneous {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : OrientedDigraph V} (hR : D.SatisfiesRadiusOne q)
    (x v : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, 0 ≤ v i) :
    D.radiusOneW x v ≤
      (∑ i : V, x i) * Real.sqrt ((∑ i : V, (v i) ^ 2) +
        (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hκ_nn : 0 ≤ 2 / ((q : ℝ) * ((q : ℝ) - 2)) :=
    div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  set X : ℝ := ∑ i : V, x i
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun i _ => hx i
  by_cases hX0 : X = 0
  · have hxz : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).mp hX0 i (mem_univ i)
    have hW0 : D.radiusOneW x v = 0 := Finset.sum_eq_zero fun i _ => by rw [hxz i, zero_mul]
    rw [hW0, hX0, zero_mul]
  · have hX_pos : 0 < X := lt_of_le_of_ne hX_nn (Ne.symm hX0)
    let x' : V → ℝ := fun i => x i / X
    let v' : V → ℝ := fun i => v i / X
    have hsum' : ∑ i : V, x' i = 1 := by
      dsimp only [x']; rw [← Finset.sum_div, div_self hX_pos.ne']
    have h0 := hR x' v' (fun i => div_nonneg (hx i) hX_pos.le)
      (fun i => div_nonneg (hv i) hX_pos.le) hsum'
    unfold OrientedDigraph.radiusOneD at h0
    have hW_sc : D.radiusOneW x' v' = D.radiusOneW x v / X ^ 2 := by
      unfold OrientedDigraph.radiusOneW OrientedDigraph.radiusOneL
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      have hinf : (insert i (D.out i)).inf' (Finset.insert_nonempty i _)
            (fun j => D.outSum x' j + v' j) =
          (insert i (D.out i)).inf' (Finset.insert_nonempty i _)
            (fun j => (D.outSum x j + v j) / X) :=
        congrArg _ (funext fun j => by unfold outSum; dsimp only [x', v']; rw [← Finset.sum_div, add_div])
      have hpull : (insert i (D.out i)).inf' (Finset.insert_nonempty i _)
            (fun j => (D.outSum x j + v j) / X) =
          (insert i (D.out i)).inf' (Finset.insert_nonempty i _)
            (fun j => D.outSum x j + v j) / X := by
        apply le_antisymm
        · rw [le_div_iff₀ hX_pos]
          apply Finset.le_inf'; intro j hj
          have := Finset.inf'_le (f := fun k => (D.outSum x k + v k) / X) hj
          rwa [le_div_iff₀ hX_pos] at this
        · apply Finset.le_inf'; intro j hj
          exact div_le_div_of_nonneg_right (Finset.inf'_le (f := fun k => D.outSum x k + v k) hj) hX_pos.le
      rw [hinf, hpull]; dsimp only [x']; ring
    have hv_sc : ∑ i : V, (v' i) ^ 2 = (∑ i : V, (v i) ^ 2) / X ^ 2 := by
      dsimp only [v']; simp_rw [div_pow, ← Finset.sum_div]
    have hT_sc : D.unorderedGap x' = D.unorderedGap x / X ^ 2 := by
      unfold OrientedDigraph.unorderedGap OrientedDigraph.gapQuad OrientedDigraph.gapSum
      dsimp only [x']
      have : ∑ i : V, x i / X * ∑ j ∈ D.gapSet i, x j / X =
          (∑ i : V, x i * ∑ j ∈ D.gapSet i, x j) / X ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_div]; ring
      rw [this]; ring
    rw [hW_sc, hv_sc, hT_sc] at h0
    have hsq : (D.radiusOneW x v) ^ 2 ≤
        X ^ 2 * ((∑ i : V, (v i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x) := by
      have hX4 : 0 < X ^ 4 := by positivity
      have hm := mul_le_mul_of_nonneg_right h0 hX4.le
      have hX_ne : X ≠ 0 := hX_pos.ne'
      have hl : (D.radiusOneW x v / X ^ 2) ^ 2 * X ^ 4 = (D.radiusOneW x v) ^ 2 := by
        field_simp [hX_ne]
      have hr : ((∑ i : V, (v i) ^ 2) / X ^ 2 +
            2 / ((q : ℝ) * ((q : ℝ) - 2)) * (D.unorderedGap x / X ^ 2)) * X ^ 4 =
          X ^ 2 * ((∑ i : V, (v i) ^ 2) +
            2 / ((q : ℝ) * ((q : ℝ) - 2)) * D.unorderedGap x) := by
        field_simp [hX_ne]
      linarith only [hm, hl, hr]
    have hrad_nn : 0 ≤ (∑ i : V, (v i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg hκ_nn (div_nonneg (D.gapQuad_nonneg hx) (by norm_num)))
    have hr_sq : (X * Real.sqrt ((∑ i : V, (v i) ^ 2) +
          (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x)) ^ 2 =
        X ^ 2 * ((∑ i : V, (v i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x) := by
      rw [mul_pow, Real.sq_sqrt hrad_nn]
    have hnn_r : 0 ≤ X * Real.sqrt ((∑ i : V, (v i) ^ 2) +
        (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x) :=
      mul_nonneg hX_pos.le (Real.sqrt_nonneg _)
    nlinarith only [hsq, hr_sq, hnn_r]

/-- **Turn 23 §1:** Radius-one inequality implies the threshold inequality `V_D(x; b) ≥ b²`. -/
theorem radiusOne_implies_threshold {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) {D : OrientedDigraph V} (hR : D.SatisfiesRadiusOne q) :
    D.SatisfiesThreshold q := by
  intro x hx b hb
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  by_cases hX0 : ∑ i : V, x i = 0
  · have hxz : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).mp hX0 i (mem_univ i)
    unfold thresholdV
    have hV : (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) =
        ∑ _i : V, b ^ 2 := Finset.sum_congr rfl fun i _ => by
      simp [outSum, hxz, max_eq_right hb]
    have hG0 : D.gapQuad x = 0 := Finset.sum_eq_zero fun i _ => by rw [hxz i, zero_mul]
    rw [hV, hG0, mul_zero, add_zero]
    obtain ⟨i0⟩ := ‹Nonempty V›
    exact Finset.single_le_sum (f := fun _ => b ^ 2) (fun _ _ => sq_nonneg b) (mem_univ i0)
  · have hX_pos : 0 < ∑ i : V, x i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hx i) (Ne.symm hX0)
    let x' : V → ℝ := fun i => x i / ∑ j : V, x j
    let v' : V → ℝ := fun i => max 0 (b - (q : ℝ) * D.outSum x i) / ((q : ℝ) * ∑ j : V, x j)
    have hx'_nn : ∀ i, 0 ≤ x' i := fun i => div_nonneg (hx i) hX_pos.le
    have hv'_nn : ∀ i, 0 ≤ v' i := fun i => div_nonneg (le_max_left _ _) (mul_pos hq_pos hX_pos).le
    have hsum' : ∑ i : V, x' i = 1 := by
      dsimp only [x']; rw [← Finset.sum_div, div_self hX_pos.ne']
    have h0 := hR x' v' hx'_nn hv'_nn hsum'
    have hW_ge : b / ((q : ℝ) * ∑ j : V, x j) ≤ D.radiusOneW x' v' := by
      have hpt : ∀ i : V, b / ((q : ℝ) * ∑ j : V, x j) ≤ D.radiusOneL x' v' i := fun i => by
        apply Finset.le_inf'; intro j _
        have ho : D.outSum x' j = D.outSum x j / ∑ k : V, x k := by
          unfold outSum; dsimp only [x']; rw [← Finset.sum_div]
        rw [ho]; dsimp only [v']
        have h1 : b - (q : ℝ) * D.outSum x j ≤ max 0 (b - (q : ℝ) * D.outSum x j) := le_max_right _ _
        have hden : 0 < (q : ℝ) * ∑ k : V, x k := mul_pos hq_pos hX_pos
        have hrew : D.outSum x j / ∑ k : V, x k = ((q : ℝ) * D.outSum x j) / ((q : ℝ) * ∑ k : V, x k) := by
          field_simp [hq_pos.ne', hX_pos.ne']
        rw [hrew, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [h1]) hden.le
      calc b / ((q : ℝ) * ∑ j : V, x j)
          = ∑ i : V, x' i * (b / ((q : ℝ) * ∑ j : V, x j)) := by rw [← Finset.sum_mul, hsum', one_mul]
        _ ≤ D.radiusOneW x' v' := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hx'_nn i)
    have hsq : (b / ((q : ℝ) * ∑ j : V, x j)) ^ 2 ≤
        (∑ i : V, (v' i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x' := by
      have hW_nn : 0 ≤ b / ((q : ℝ) * ∑ j : V, x j) := div_nonneg hb (mul_pos hq_pos hX_pos).le
      unfold radiusOneD at h0
      nlinarith only [h0, hW_ge, hW_nn]
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_pos_of_pos (mul_pos hq_pos hX_pos)).le
    have hden_ne : (q : ℝ) * ∑ j : V, x j ≠ 0 := (mul_pos hq_pos hX_pos).ne'
    have hl : ((q : ℝ) * ∑ j : V, x j) ^ 2 * (b / ((q : ℝ) * ∑ j : V, x j)) ^ 2 = b ^ 2 := by
      field_simp [hden_ne]
    have hT_sc : D.unorderedGap x' = D.gapQuad x / (2 * (∑ j : V, x j) ^ 2) := by
      unfold unorderedGap gapQuad gapSum; dsimp only [x']
      have : ∑ i : V, x i / (∑ j : V, x j) * ∑ k ∈ D.gapSet i, x k / (∑ j : V, x j) =
          (∑ i : V, x i * ∑ k ∈ D.gapSet i, x k) / (∑ j : V, x j) ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_div]; ring
      rw [this]; ring
    have hv_sc : ∑ i : V, (v' i) ^ 2 =
        (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) / ((q : ℝ) * ∑ j : V, x j) ^ 2 := by
      dsimp only [v']; simp_rw [div_pow, ← Finset.sum_div]
    have hr : ((q : ℝ) * ∑ j : V, x j) ^ 2 *
          ((∑ i : V, (v' i) ^ 2) + (2 / ((q : ℝ) * ((q : ℝ) - 2))) * D.unorderedGap x') =
        thresholdV q D x b := by
      rw [hv_sc, hT_sc]; unfold thresholdV
      have hX_ne : ∑ j : V, x j ≠ 0 := hX_pos.ne'
      field_simp [hden_ne, hX_ne, hq_pos.ne', hh_pos.ne']
    linarith only [hmul, hl, hr]

/-- **Turn 23 §1:** Threshold inequality implies the covering QP `Q_D(z) ≥ 1`. -/
theorem threshold_implies_coveringQP {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {D : OrientedDigraph V} (hT : D.SatisfiesThreshold q) :
    D.SatisfiesCoveringQP q := by
  intro z hz hcov
  have h1 := hT z hz 1 (by norm_num)
  unfold thresholdV at h1; unfold coveringQ
  have hle : ∑ i : V, (max 0 (1 - (q : ℝ) * D.outSum z i)) ^ 2 ≤ ∑ i : V, (z i) ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have hm : max 0 (1 - (q : ℝ) * D.outSum z i) ≤ z i :=
        max_le (hz i) (by linarith only [hcov i])
      exact pow_le_pow_left₀ (le_max_left _ _) hm 2
  linarith only [h1, hle]

/-- **Turn 23 §1:** Covering QP implies weighted CH (no cover `z ≥ 0` with `∑ z < 1`)
and ordinary CH (`∃ i, q * |O_i| + 1 ≤ |V|`). -/
theorem coveringQP_implies_CH {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 3 ≤ q) {D : OrientedDigraph V} (hQ : D.SatisfiesCoveringQP q) :
    (∀ z : V → ℝ, (∀ i, 0 ≤ z i) → (∀ i, 1 ≤ z i + (q : ℝ) * D.outSum z i) → 1 ≤ ∑ i : V, z i) ∧
    (∃ i : V, q * (D.out i).card + 1 ≤ Fintype.card V) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hw : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → (∀ i, 1 ≤ z i + (q : ℝ) * D.outSum z i) →
      1 ≤ ∑ i : V, z i := by
    intro z hz hcov
    by_contra hlt; push Not at hlt
    set Z : ℝ := ∑ i : V, z i
    have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun i _ => hz i
    have hq_id := coveringQ_eq_sq_sub hq D z
    have hzc : Z ≤ ∑ i : V, z i * (z i + (q : ℝ) * D.outSum z i) := by
      calc Z = ∑ i : V, z i * 1 := by simp [Z]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcov i) (hz i)
    have hQ1 : 1 ≤ D.coveringQ q z := hQ z hz hcov
    have hbad : (q : ℝ) * Z ^ 2 - 2 * Z < (q : ℝ) - 2 := by
      have hfac : (q : ℝ) - 2 - ((q : ℝ) * Z ^ 2 - 2 * Z) = (1 - Z) * ((q : ℝ) * (1 + Z) - 2) := by ring
      have hpos : 0 < (1 - Z) * ((q : ℝ) * (1 + Z) - 2) :=
        mul_pos (by linarith only [hlt]) (by nlinarith only [hq3, hZ_nn])
      linarith only [hfac, hpos]
    nlinarith only [hq_id, hzc, hQ1, hbad, hh_pos]
  refine ⟨hw, ?_⟩
  by_contra hall; push Not at hall
  let d : ℕ := (univ : Finset V).inf' Finset.univ_nonempty fun i => (D.out i).card
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i : V => (D.out i).card
  have hqd : Fintype.card V ≤ q * d := by
    have h1 := Nat.le_of_lt_succ (hall i0)
    have h2 : (D.out i0).card = d := hi0.symm
    rwa [h2] at h1
  have hden_pos : (0 : ℝ) < 1 + (q : ℝ) * (d : ℝ) := by positivity
  let z' : V → ℝ := fun _ => 1 / (1 + (q : ℝ) * (d : ℝ))
  have hcov' : ∀ i : V, 1 ≤ z' i + (q : ℝ) * D.outSum z' i := fun i => by
    have hle : d ≤ (D.out i).card := Finset.inf'_le (f := fun j => (D.out j).card) (mem_univ i)
    have hle_r : (d : ℝ) ≤ ((D.out i).card : ℝ) := by exact_mod_cast hle
    have ho : D.outSum z' i = ((D.out i).card : ℝ) / (1 + (q : ℝ) * (d : ℝ)) := by
      unfold outSum; simp [z', div_eq_mul_inv]
    rw [ho]; dsimp only [z']
    have hsp : 1 / (1 + (q : ℝ) * (d : ℝ)) +
        (q : ℝ) * (((D.out i).card : ℝ) / (1 + (q : ℝ) * (d : ℝ))) =
        (1 + (q : ℝ) * ((D.out i).card : ℝ)) / (1 + (q : ℝ) * (d : ℝ)) := by ring
    rw [hsp, le_div_iff₀ hden_pos]; nlinarith only [hle_r, hq3]
  have hsum_ge := hw z' (fun _ => div_nonneg (by norm_num) hden_pos.le) hcov'
  have hsum_eq : ∑ _i : V, z' _i = (Fintype.card V : ℝ) / (1 + (q : ℝ) * (d : ℝ)) := by
    simp [z', div_eq_mul_inv]
  rw [hsum_eq, le_div_iff₀ hden_pos] at hsum_ge
  have hqd_r : (Fintype.card V : ℝ) ≤ (q : ℝ) * (d : ℝ) := by exact_mod_cast hqd
  linarith only [hsum_ge, hqd_r]

/-! ### 2. Turn 23 Theorems 1 & 2 (`§2 (1)–(4)`): Radius-One Fiber Induction & Disjoint Terminal Sets -/

/-- Shared quadratic closure at `q = 3` and `q = 4`:
`M, R ≥ 0`, `R ≤ (q = 3 ? 2Δ : Δ)`, `M + R ≤ (q = 3 ? K + Δ : K)` implies
`min(M, R) ≤ √(2 K) * √(κ Δ)`. -/
private lemma min_MR_le_q3_q4 {q : ℕ} (hq : q = 3 ∨ q = 4) {M R K Δ : ℝ}
    (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hΔK : Δ ≤ K)
    (hR : if q = 3 then R ≤ 2 * Δ else R ≤ Δ)
    (hMR : if q = 3 then M + R ≤ K + Δ else M + R ≤ K) :
    min M R ≤ Real.sqrt (2 * K) * Real.sqrt ((2 / ((q : ℝ) * ((q : ℝ) - 2))) * Δ) := by
  have hmin_nn_or : min M R ≤ 0 ∨ 0 ≤ min M R := le_total _ _
  rcases hmin_nn_or with hle0 | hnn
  · exact le_trans hle0 (by positivity)
  have hsq : (min M R) ^ 2 ≤ (2 * K) * ((2 / ((q : ℝ) * ((q : ℝ) - 2))) * Δ) := by
    rcases hq with rfl | rfl
    · simp only [ite_true] at hR hMR
      have h1 : min M R ≤ 2 * Δ := le_trans (min_le_right M R) hR
      have h2 : min M R ≤ (K + Δ) / 2 := by
        have := min_le_left M R; have := min_le_right M R; linarith only [hMR, this, min_le_left M R]
      have hκ : (2 * K) * ((2 / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2))) * Δ) = (4 / 3) * K * Δ := by
        norm_num; ring
      rw [hκ]
      by_cases hcase : Δ ≤ K / 3
      · nlinarith only [h1, hnn, hΔ, hcase]
      · push Not at hcase
        have hfac : 16 * K * Δ - 3 * (K + Δ) ^ 2 = -(3 * Δ - K) * (Δ - 3 * K) := by ring
        have hnonneg : 0 ≤ -(3 * Δ - K) * (Δ - 3 * K) := by
          have : 0 ≤ (3 * Δ - K) * (3 * K - Δ) := mul_nonneg (by linarith only [hcase]) (by linarith only [hΔK, hK])
          linarith only [this]
        nlinarith only [h2, hnn, hfac, hnonneg]
    · norm_num at hR hMR
      have h1 : min M R ≤ Δ := le_trans (min_le_right M R) hR
      have h2 : min M R ≤ K / 2 := by
        have := min_le_left M R; have := min_le_right M R; linarith only [hMR, this, min_le_left M R]
      have hκ : (2 * K) * ((2 / (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 2))) * Δ) = (1 / 2) * K * Δ := by
        norm_num; ring
      rw [hκ]
      have := mul_le_mul h1 h2 hnn hΔ
      nlinarith only [this]
  have hκ_nn : 0 ≤ (2 / ((q : ℝ) * ((q : ℝ) - 2))) * Δ := by
    rcases hq with rfl | rfl <;> norm_num <;> linarith only [hΔ]
  have hr_sq : (Real.sqrt (2 * K) * Real.sqrt ((2 / ((q : ℝ) * ((q : ℝ) - 2))) * Δ)) ^ 2 =
      (2 * K) * ((2 / ((q : ℝ) * ((q : ℝ) - 2))) * Δ) := by
    rw [mul_pow, Real.sq_sqrt (by linarith only [hK]), Real.sq_sqrt hκ_nn]
  have hnn_r : 0 ≤ Real.sqrt (2 * K) * Real.sqrt ((2 / ((q : ℝ) * ((q : ℝ) - 2))) * Δ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith only [hsq, hr_sq, hnn, hnn_r]

/-- **Turn 23 Theorem 2 (`dag_turn23_trackA.md`, eq. `(4)`):**
Disjoint nonempty terminal sets `C_j ⊆ O_i` (no exit from `C_j` into `O_i \ C_j`, actual sinks
hold their singleton) proving `SatisfiesRadiusOne q` at `q = 3` and `q = 4`! -/
theorem radiusOne_of_disjoint_terminal_sets_q3_q4 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : q = 3 ∨ q = 4) (D : OrientedDigraph V) (hQF : D.QFree q)
    {J : Type*} [Fintype J] [DecidableEq J]
    (S C : J → Finset V)
    (hS_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (S j1) (S j2))
    (hS_cover : ∀ i : V, ∃ j : J, i ∈ S j)
    (hC_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (C j1) (C j2))
    (hC_spec : ∀ j : J, (S j).Nonempty →
      (∃ s : V, D.out s = ∅ ∧ C j = {s} ∧ ∀ i ∈ S j, i = s ∨ s ∈ D.out i) ∨
      ((C j).Nonempty ∧ ∀ i ∈ S j, C j ⊆ D.out i ∧ ∀ u ∈ C j, D.out u ∩ (D.out i \ C j) = ∅))
    (hS_rad : ∀ j : J, (S j).Nonempty → (D.induced (S j)).SatisfiesRadiusOne q)
    (hC_rad : ∀ j : J, (C j).Nonempty → (D.induced (C j)).SatisfiesRadiusOne q)
    {x v : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, 0 ≤ v i) (hx_sum : ∑ i : V, x i = 1)
    (hgap_CS : ∑ j : J, ∑ u ∈ C j, x u * ∑ w ∈ D.gapSet u ∩ C j, x w ≤
      ∑ j : J, ∑ i ∈ S j, x i * ∑ u ∈ D.gapSet i ∩ S j, x u) :
    0 ≤ D.radiusOneD q x v := by
  have hq3 : 3 ≤ q := by rcases hq with rfl | rfl <;> omega
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hκ_pos : (0 : ℝ) < 2 / ((q : ℝ) * ((q : ℝ) - 2)) :=
    div_pos (by norm_num) (mul_pos (by linarith) hh_pos)
  set κ : ℝ := 2 / ((q : ℝ) * ((q : ℝ) - 2))
  let fib (i : V) : J := Classical.choose (hS_cover i)
  have hfib_mem : ∀ i, i ∈ S (fib i) := fun i => Classical.choose_spec (hS_cover i)
  have hfib_eq : ∀ i j, i ∈ S j → fib i = j := fun i j hij => by
    by_contra hne
    exact Finset.disjoint_left.mp (hS_disj (fib i) j hne) (hfib_mem i) hij
  have hsum_fib : ∀ f : V → ℝ, ∑ j : J, ∑ i ∈ S j, f i = ∑ i : V, f i := fun f => by
    calc ∑ j : J, ∑ i ∈ S j, f i
        = ∑ j : J, ∑ i : V, if i ∈ S j then f i else 0 :=
          Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]; simp
      _ = ∑ i : V, ∑ j : J, if i ∈ S j then f i else 0 := Finset.sum_comm
      _ = ∑ i : V, f i := Finset.sum_congr rfl fun i _ => by
          have : ∑ j : J, (if i ∈ S j then f i else 0) =
              ∑ j ∈ ({fib i} : Finset J), (if i ∈ S j then f i else 0) :=
            (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
              simp only [mem_singleton] at hj
              rw [ite_eq_right fun h => hj (hfib_eq i j h).symm]).symm
          rw [this, Finset.sum_singleton, ite_eq_left (hfib_mem i)]
  have hsum_C_le : ∀ f : V → ℝ, (∀ i, 0 ≤ f i) → ∑ j : J, ∑ u ∈ C j, f u ≤ ∑ i : V, f i := fun f hf => by
    have hdisj_all : Set.PairwiseDisjoint (↑(univ : Finset J) : Set J) C :=
      fun j1 _ j2 _ hne => hC_disj j1 j2 hne
    rw [← Finset.sum_biUnion hdisj_all]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hf _
  let p (j : J) : ℝ := ∑ i ∈ S j, x i
  have hp_nn : ∀ j, 0 ≤ p j := fun j => Finset.sum_nonneg fun _ _ => hx _
  have hp_sum : ∑ j : J, p j = 1 := by dsimp only [p]; rw [hsum_fib, hx_sum]
  let m2 : ℝ := ∑ j : J, (p j) ^ 2
  let K : ℝ := (1 - m2) / 2
  have hm2_nn : 0 ≤ m2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm2_le1 : m2 ≤ 1 := by
    calc m2 = ∑ j : J, p j * p j := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ j : J, p j * 1 := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by
            have := Finset.single_le_sum (f := p) (fun k _ => hp_nn k) (mem_univ j)
            linarith only [this, hp_sum]) (hp_nn j)
      _ = 1 := by simp [hp_sum]
  have hK_nn : 0 ≤ K := by dsimp only [K]; linarith only [hm2_le1]
  have h2K : 2 * K = 1 - m2 := by dsimp only [K]; ring
  let T (S0 : Finset V) : ℝ := (∑ i ∈ S0, x i * ∑ u ∈ D.gapSet i ∩ S0, x u) / 2
  let TS : ℝ := ∑ j : J, T (S j)
  let Ttot : ℝ := D.unorderedGap x
  let Δ : ℝ := Ttot - TS
  have hT_cross : Δ = (∑ j : J, ∑ i ∈ S j, x i * ∑ u ∈ D.gapSet i \ S j, x u) / 2 := by
    dsimp only [Δ, Ttot, TS, T, unorderedGap, gapQuad]
    rw [← Finset.sum_div, ← hsum_fib (fun i => x i * D.gapSum x i), ← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub]; congr 1; unfold gapSum
    have hsp : D.gapSet i = (D.gapSet i ∩ S j) ∪ (D.gapSet i \ S j) := by
      ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hd : Disjoint (D.gapSet i ∩ S j) (D.gapSet i \ S j) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have := congrArg (fun s : Finset V => ∑ u ∈ s, x u) hsp
    rw [Finset.sum_union hd] at this; linarith only [this]
  have hΔ_nn : 0 ≤ Δ := by
    rw [hT_cross]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (hx _) (Finset.sum_nonneg fun _ _ => hx _)) (by norm_num)
  have hK_cross : K = (∑ j : J, ∑ i ∈ S j, x i * ∑ u ∈ univ \ S j, x u) / 2 := by
    dsimp only [K, m2, p]
    have hsub : 1 - ∑ j : J, (p j) ^ 2 = ∑ j : J, p j * (1 - p j) := by
      have h1 : (1 : ℝ) = ∑ j : J, p j := hp_sum.symm
      have h2 : ∑ j : J, (p j) ^ 2 = ∑ j : J, p j * p j := Finset.sum_congr rfl fun _ _ => sq _
      conv_lhs => rw [h1, h2]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [p]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hsp := Finset.sum_union (s₁ := univ \ S j) (s₂ := S j) (f := x)
      (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
    rw [Finset.sdiff_union_of_subset (Finset.subset_univ _), hx_sum] at hsp
    linarith only [hsp]
  have hΔ_le_K : Δ ≤ K := by
    rw [hT_cross, hK_cross]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu =>
          Finset.mem_sdiff.mpr ⟨mem_univ u, (Finset.mem_sdiff.mp hu).2⟩) fun _ _ _ => hx _) (hx _))
      (by norm_num)
  let U (i : V) : Finset V :=
    ((insert i (D.out i)) ∩ S (fib i)).biUnion fun k => D.out k \ S (fib i)
  let X (j : J) : Finset V :=
    if ∃ s : V, D.out s = ∅ ∧ C j = {s} ∧ ∀ i ∈ S j, i = s ∨ s ∈ D.out i then ∅
    else (C j).biUnion D.out \ C j
  let M : ℝ := ∑ i : V, x i * ∑ z ∈ U i, x z
  let R : ℝ := ∑ i : V, x i * ∑ z ∈ X (fib i), x z
  let u : ℝ := Real.sqrt ((∑ i : V, (v i) ^ 2) + κ * TS)
  have hTS_nn : 0 ≤ TS := Finset.sum_nonneg fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (hx _) (Finset.sum_nonneg fun _ _ => hx _)) (by norm_num)
  have hu_sq : u ^ 2 = (∑ i : V, (v i) ^ 2) + κ * TS :=
    Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hκ_pos.le hTS_nn))
  -- Bound 1: `W ≤ √m2 * u + M`.
  have hW_M : D.radiusOneW x v ≤ Real.sqrt m2 * u + M := by
    let wS (j : J) : ℝ := Real.sqrt ((∑ i ∈ S j, (v i) ^ 2) + κ * T (S j))
    have hfib_bd : ∀ j : J, ∑ i ∈ S j, x i * D.radiusOneL x v i ≤
        p j * wS j + ∑ i ∈ S j, x i * ∑ z ∈ U i, x z := by
      intro j
      by_cases hSne : (S j).Nonempty
      · let Hj := D.induced (S j)
        have hhom := radiusOne_homogeneous hq3 (hS_rad j hSne)
          (fun i => x i.1) (fun i => v i.1) (fun i => hx i.1) (fun i => hv i.1)
        have hXeq : ∑ i : S j, x i.1 = p j := Finset.sum_coe_sort (S j) x
        have hveq : ∑ i : S j, (v i.1) ^ 2 = ∑ i ∈ S j, (v i) ^ 2 :=
          Finset.sum_coe_sort (S j) (fun i => (v i) ^ 2)
        have hTeq : Hj.unorderedGap (fun i => x i.1) = T (S j) := by
          unfold unorderedGap; dsimp only [T]; rw [gapQuad_induced]
        rw [hXeq, hveq, hTeq] at hhom
        have hpt : ∀ i : S j, D.radiusOneL x v i.1 ≤
            Hj.radiusOneL (fun a => x a.1) (fun a => v a.1) i + ∑ z ∈ U i.1, x z := by
          intro i
          obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty i (Hj.out i))
            fun k => Hj.outSum (fun a => x a.1) k + v k.1
          have hki : k.1 ∈ insert i.1 (D.out i.1) := by
            rcases Finset.mem_insert.mp hk_mem with rfl | hko
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem ((mem_out_induced D (S j) i k).mp hko)
          have hle := Finset.inf'_le (f := fun a => D.outSum x a + v a) hki
          have hout_k : D.outSum x k.1 = Hj.outSum (fun a => x a.1) k + ∑ z ∈ D.out k.1 \ S j, x z := by
            rw [outSum_induced]; unfold outSum
            rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
            congr 1; ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          have hsub_U : D.out k.1 \ S j ⊆ U i.1 := by
            intro z hz; dsimp only [U]
            rw [hfib_eq i.1 j i.2]
            exact Finset.mem_biUnion.mpr ⟨k.1, Finset.mem_inter.mpr ⟨hki, k.2⟩, hz⟩
          have hsum_le : ∑ z ∈ D.out k.1 \ S j, x z ≤ ∑ z ∈ U i.1, x z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_U fun _ _ _ => hx _
          change D.radiusOneL x v i.1 ≤
            (insert i (Hj.out i)).inf' (Finset.insert_nonempty i (Hj.out i))
              (fun k => Hj.outSum (fun a => x a.1) k + v k.1) + ∑ z ∈ U i.1, x z
          rw [hk_eq]
          unfold radiusOneL
          linarith only [hle, hout_k, hsum_le]
        have hsum_pt : ∑ i ∈ S j, x i * D.radiusOneL x v i ≤
            Hj.radiusOneW (fun a => x a.1) (fun a => v a.1) + ∑ i ∈ S j, x i * ∑ z ∈ U i, x z := by
          rw [← Finset.sum_coe_sort (S j) (fun i => x i * D.radiusOneL x v i),
              ← Finset.sum_coe_sort (S j) (fun i => x i * ∑ z ∈ U i, x z)]
          unfold radiusOneW; rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpt i) (hx i.1)
        linarith only [hsum_pt, hhom]
      · have : p j = 0 := by dsimp only [p]; rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
        rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp [this]
    have hcs : ∑ j : J, p j * wS j ≤ Real.sqrt m2 * u := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ p wS
      have hwS_sq : ∑ j : J, (wS j) ^ 2 = u ^ 2 := by
        rw [hu_sq]
        have hpt : ∀ j : J, (wS j) ^ 2 = (∑ i ∈ S j, (v i) ^ 2) + κ * T (S j) := fun j =>
          Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg hκ_pos.le (div_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (hx _) (Finset.sum_nonneg fun _ _ => hx _)) (by norm_num))))
        rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fib]
      rw [hwS_sq] at h1
      have hm2_sq : (Real.sqrt m2 * u) ^ 2 = m2 * u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm2_nn]
      have hsum_nn : 0 ≤ ∑ j : J, p j * wS j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (Real.sqrt_nonneg _)
      have hprod_nn : 0 ≤ Real.sqrt m2 * u := mul_nonneg (Real.sqrt_nonneg m2) (Real.sqrt_nonneg _)
      nlinarith only [h1, hm2_sq, hsum_nn, hprod_nn]
    calc D.radiusOneW x v = ∑ j : J, ∑ i ∈ S j, x i * D.radiusOneL x v i := (hsum_fib _).symm
      _ ≤ ∑ j : J, (p j * wS j + ∑ i ∈ S j, x i * ∑ z ∈ U i, x z) := Finset.sum_le_sum fun j _ => hfib_bd j
      _ = (∑ j : J, p j * wS j) + M := by rw [Finset.sum_add_distrib]; congr 1; exact hsum_fib _
      _ ≤ Real.sqrt m2 * u + M := by linarith only [hcs]
  -- Bound 2: `W ≤ √m2 * u + R`.
  have hW_R : D.radiusOneW x v ≤ Real.sqrt m2 * u + R := by
    let wC (j : J) : ℝ := Real.sqrt ((∑ i ∈ C j, (v i) ^ 2) + κ * T (C j))
    have hfib_bd : ∀ j : J, ∑ i ∈ S j, x i * D.radiusOneL x v i ≤
        p j * wC j + ∑ i ∈ S j, x i * ∑ z ∈ X j, x z := by
      intro j
      by_cases hSne : (S j).Nonempty
      · by_cases hsing : ∃ s : V, D.out s = ∅ ∧ C j = {s} ∧ ∀ i ∈ S j, i = s ∨ s ∈ D.out i
        · obtain ⟨s, hsink, hCj, hSsub⟩ := hsing
          have hpt : ∀ i ∈ S j, D.radiusOneL x v i ≤ v s := fun i hi => by
            have hmem : s ∈ insert i (D.out i) := by
              rcases hSsub i hi with rfl | ho
              · exact Finset.mem_insert_self i _
              · exact Finset.mem_insert_of_mem ho
            have hinf := Finset.inf'_le (f := fun a => D.outSum x a + v a) hmem
            have hout0 : D.outSum x s = 0 := by simp [outSum, hsink]
            unfold radiusOneL; linarith only [hinf, hout0]
          have hvw : v s ≤ wC j := by
            dsimp only [wC]; rw [hCj]; simp only [Finset.sum_singleton, T,
              show D.gapSet s ∩ {s} = ∅ by ext w; simp [D.gapSet_irrefl s], Finset.sum_empty,
              mul_zero, zero_div, add_zero, Real.sqrt_sq (hv s)]
            exact le_rfl
          calc ∑ i ∈ S j, x i * D.radiusOneL x v i
              ≤ ∑ i ∈ S j, x i * wC j :=
                Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_trans (hpt i hi) hvw) (hx i)
            _ = p j * wC j := by rw [← Finset.sum_mul]
            _ ≤ p j * wC j + ∑ i ∈ S j, x i * ∑ z ∈ X j, x z :=
                le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
                  mul_nonneg (hx _) (Finset.sum_nonneg fun _ _ => hx _))
        · have hspec := (hC_spec j hSne).resolve_left hsing
          obtain ⟨hCne, hCsub⟩ := hspec
          have hXeq : X j = (C j).biUnion D.out \ C j := by
            dsimp only [X]; rw [ite_eq_right hsing]
          have hex_c : ∃ c : C j, (D.induced (C j)).outSum (fun a => x a.1) c + v c.1 ≤ wC j := by
            let Hj := D.induced (C j)
            by_cases hxC0 : ∑ c ∈ C j, x c = 0
            · obtain ⟨c0, hc0⟩ := hCne
              have hxz : ∀ c ∈ C j, x c = 0 := fun c hc =>
                (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hx a).mp hxC0 c hc
              refine ⟨⟨c0, hc0⟩, ?_⟩
              have ho0 : Hj.outSum (fun a => x a.1) ⟨c0, hc0⟩ = 0 := by
                rw [outSum_induced]; exact Finset.sum_eq_zero fun a ha => hxz a (Finset.mem_inter.mp ha).2
              rw [ho0, zero_add]
              have hv_sq_le : (v c0) ^ 2 ≤ (∑ i ∈ C j, (v i) ^ 2) + κ * T (C j) := by
                have h1 := Finset.single_le_sum (f := fun i => (v i) ^ 2) (fun _ _ => sq_nonneg _) hc0
                have h2 : 0 ≤ κ * T (C j) := mul_nonneg hκ_pos.le (div_nonneg (Finset.sum_nonneg fun _ _ =>
                  mul_nonneg (hx _) (Finset.sum_nonneg fun _ _ => hx _)) (by norm_num))
                linarith only [h1, h2]
              have hw_sq : (wC j) ^ 2 = (∑ i ∈ C j, (v i) ^ 2) + κ * T (C j) :=
                Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (mul_nonneg hκ_pos.le (div_nonneg (Finset.sum_nonneg fun _ _ =>
                    mul_nonneg (hx _) (Finset.sum_nonneg fun _ _ => hx _)) (by norm_num))))
              have hnn_w : 0 ≤ wC j := Real.sqrt_nonneg _
              nlinarith only [hv_sq_le, hw_sq, hv c0, hnn_w]
            · have hxC_pos : 0 < ∑ c ∈ C j, x c :=
                lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => hx _) (Ne.symm hxC0)
              have hhom := radiusOne_homogeneous hq3 (hC_rad j hCne)
                (fun a => x a.1) (fun a => v a.1) (fun a => hx a.1) (fun a => hv a.1)
              have hXeq' : ∑ a : C j, x a.1 = ∑ c ∈ C j, x c := Finset.sum_coe_sort (C j) x
              have hveq' : ∑ a : C j, (v a.1) ^ 2 = ∑ c ∈ C j, (v c) ^ 2 :=
                Finset.sum_coe_sort (C j) (fun c => (v c) ^ 2)
              have hTeq' : Hj.unorderedGap (fun a => x a.1) = T (C j) := by
                unfold unorderedGap; dsimp only [T]; rw [gapQuad_induced]
              rw [hXeq', hveq', hTeq'] at hhom
              have hex_a : ∃ a : C j, Hj.radiusOneL (fun c => x c.1) (fun c => v c.1) a ≤ wC j := by
                by_contra hall; push Not at hall
                have hlt_s : (∑ a : C j, x a.1) * wC j < Hj.radiusOneW (fun c => x c.1) (fun c => v c.1) := by
                  rw [Finset.sum_mul]; unfold radiusOneW
                  have hex_pos : ∃ a0 : C j, 0 < x a0.1 := by
                    by_contra hnp; push Not at hnp
                    linarith only [hxC_pos, hXeq', Finset.sum_nonpos fun a (_ : a ∈ univ) => hnp a]
                  obtain ⟨a0, ha0⟩ := hex_pos
                  exact Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hall a).le (hx a.1))
                    ⟨a0, mem_univ a0, mul_lt_mul_of_pos_left (hall a0) ha0⟩
                rw [hXeq'] at hlt_s; linarith only [hhom, hlt_s]
              obtain ⟨a, ha⟩ := hex_a
              obtain ⟨c, _, hc_eq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty a (Hj.out a))
                fun c => Hj.outSum (fun b => x b.1) c + v c.1
              refine ⟨c, ?_⟩
              change (insert a (Hj.out a)).inf' (Finset.insert_nonempty a (Hj.out a))
                (fun c => Hj.outSum (fun b => x b.1) c + v c.1) ≤ wC j at ha
              rw [hc_eq] at ha; exact ha
          obtain ⟨c, hc_le⟩ := hex_c
          have hpt : ∀ i ∈ S j, D.radiusOneL x v i ≤ wC j + ∑ z ∈ X j, x z := fun i hi => by
            have hci : c.1 ∈ insert i (D.out i) := Finset.mem_insert_of_mem ((hCsub i hi).1 c.2)
            have hinf := Finset.inf'_le (f := fun a => D.outSum x a + v a) hci
            have hout_c : D.outSum x c.1 = (D.induced (C j)).outSum (fun a => x a.1) c +
                ∑ z ∈ D.out c.1 \ C j, x z := by
              rw [outSum_induced]; unfold outSum
              rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
                (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
              congr 1; ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
            have hsub_X : D.out c.1 \ C j ⊆ X j := by
              rw [hXeq]; intro z hz
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨c.1, c.2, (Finset.mem_sdiff.mp hz).1⟩,
                (Finset.mem_sdiff.mp hz).2⟩
            have hle_X : ∑ z ∈ D.out c.1 \ C j, x z ≤ ∑ z ∈ X j, x z :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_X fun _ _ _ => hx _
            unfold radiusOneL
            linarith only [hinf, hout_c, hc_le, hle_X]
          calc ∑ i ∈ S j, x i * D.radiusOneL x v i
              ≤ ∑ i ∈ S j, x i * (wC j + ∑ z ∈ X j, x z) :=
                Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hx i)
            _ = p j * wC j + ∑ i ∈ S j, x i * ∑ z ∈ X j, x z := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      · have : p j = 0 := by dsimp only [p]; rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
        rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp [this]
    have hcs : ∑ j : J, p j * wC j ≤ Real.sqrt m2 * u := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ p wC
      have hwC_le : ∑ j : J, (wC j) ^ 2 ≤ u ^ 2 := by
        rw [hu_sq]
        have hpt : ∀ j : J, (wC j) ^ 2 = (∑ i ∈ C j, (v i) ^ 2) + κ * T (C j) := fun j =>
          Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg hκ_pos.le (div_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (hx _) (Finset.sum_nonneg fun _ _ => hx _)) (by norm_num))))
        rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hv_le := hsum_C_le (fun i => (v i) ^ 2) fun i => sq_nonneg (v i)
        have hT_le' : ∑ j : J, T (C j) ≤ TS := by
          dsimp only [TS, T]; rw [← Finset.sum_div, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right hgap_CS (by norm_num)
        linarith only [hv_le, mul_le_mul_of_nonneg_left hT_le' hκ_pos.le]
      have hm2_sq : (Real.sqrt m2 * u) ^ 2 = m2 * u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm2_nn]
      have hle_rhs : m2 * ∑ j : J, (wC j) ^ 2 ≤ m2 * u ^ 2 := mul_le_mul_of_nonneg_left hwC_le hm2_nn
      have hsum_nn : 0 ≤ ∑ j : J, p j * wC j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (Real.sqrt_nonneg _)
      have hprod_nn : 0 ≤ Real.sqrt m2 * u := mul_nonneg (Real.sqrt_nonneg m2) (Real.sqrt_nonneg _)
      nlinarith only [h1, hle_rhs, hm2_sq, hsum_nn, hprod_nn]
    calc D.radiusOneW x v = ∑ j : J, ∑ i ∈ S j, x i * D.radiusOneL x v i := (hsum_fib _).symm
      _ ≤ ∑ j : J, (p j * wC j + ∑ i ∈ S j, x i * ∑ z ∈ X j, x z) := Finset.sum_le_sum fun j _ => hfib_bd j
      _ = (∑ j : J, p j * wC j) + R := by
          rw [Finset.sum_add_distrib]; congr 1
          dsimp only [R]; rw [← hsum_fib (fun i => x i * ∑ z ∈ X (fib i), x z)]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
          rw [hfib_eq i j hi]
      _ ≤ Real.sqrt m2 * u + R := by linarith only [hcs]
  -- Structural facts for `U i` and `X (fib i)`:
  have hX_prop : ∀ i z, z ∈ X (fib i) → z ∉ S (fib i) ∧ z ∈ D.gapSet i ∧ D.DirWalk 2 i z := by
    intro i z hz
    dsimp only [X] at hz
    by_cases hsing : ∃ s : V, D.out s = ∅ ∧ C (fib i) = {s} ∧ ∀ a ∈ S (fib i), a = s ∨ s ∈ D.out a
    · rw [ite_eq_left hsing] at hz; simp at hz
    · rw [ite_eq_right hsing] at hz
      have hspec := (hC_spec (fib i) ⟨i, hfib_mem i⟩).resolve_left hsing
      obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz).1
      have hz_notC : z ∉ C (fib i) := (Finset.mem_sdiff.mp hz).2
      have hci : c ∈ D.out i := hspec.2 i (hfib_mem i) |>.1 hc
      have hz_notS : z ∉ S (fib i) := fun hzS =>
        D.oriented c z hzc (hspec.2 z hzS |>.1 hc)
      have hz_ne : z ≠ i := fun heq => hz_notS (heq ▸ hfib_mem i)
      have hz_not_out : z ∉ D.out i := fun hzi => by
        have hmem : z ∈ D.out c ∩ (D.out i \ C (fib i)) :=
          Finset.mem_inter.mpr ⟨hzc, Finset.mem_sdiff.mpr ⟨hzi, hz_notC⟩⟩
        rw [(hspec.2 i (hfib_mem i)).2 c hc] at hmem; simp at hmem
      have hi_not_out : i ∉ D.out z := fun hiz => qfree_no_triangle hQF hq3 hci hzc hiz
      exact ⟨hz_notS, (mem_gapSet D).mpr ⟨hz_ne, hz_not_out, hi_not_out⟩,
        DirWalk.cons hci (DirWalk.cons hzc (DirWalk.nil z))⟩
  have hU_disj_X : ∀ i, Disjoint (U i) (X (fib i)) := fun i =>
    Finset.disjoint_left.mpr fun z hzU hzX => by
      dsimp only [X] at hzX
      by_cases hsing : ∃ s : V, D.out s = ∅ ∧ C (fib i) = {s} ∧ ∀ a ∈ S (fib i), a = s ∨ s ∈ D.out a
      · rw [ite_eq_left hsing] at hzX; simp at hzX
      · rw [ite_eq_right hsing] at hzX
        have hspec := (hC_spec (fib i) ⟨i, hfib_mem i⟩).resolve_left hsing
        obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hzX).1
        have hz_notC : z ∉ C (fib i) := (Finset.mem_sdiff.mp hzX).2
        obtain ⟨k, hk_mem, hzk⟩ := Finset.mem_biUnion.mp hzU
        have hkS : k ∈ S (fib i) := (Finset.mem_inter.mp hk_mem).2
        have hz_out_k : z ∈ D.out k := (Finset.mem_sdiff.mp hzk).1
        have hmem : z ∈ D.out c ∩ (D.out k \ C (fib i)) :=
          Finset.mem_inter.mpr ⟨hzc, Finset.mem_sdiff.mpr ⟨hz_out_k, hz_notC⟩⟩
        rw [(hspec.2 k hkS).2 c hc] at hmem; simp at hmem
  have hU_prop : ∀ i z, z ∈ U i → z ∉ S (fib i) ∧ (D.DirWalk 1 i z ∨ D.DirWalk 2 i z) := by
    intro i z hz
    obtain ⟨k, hk_mem, hzk⟩ := Finset.mem_biUnion.mp hz
    have hki := (Finset.mem_inter.mp hk_mem).1
    have hzk' := (Finset.mem_sdiff.mp hzk).1
    refine ⟨(Finset.mem_sdiff.mp hzk).2, ?_⟩
    rcases Finset.mem_insert.mp hki with rfl | hko
    · exact Or.inl (DirWalk.cons hzk' (DirWalk.nil z))
    · exact Or.inr (DirWalk.cons hko (DirWalk.cons hzk' (DirWalk.nil z)))
  -- Prove `(3)` by exact double-sum symmetrization!
  let cR (i z : V) : ℝ := if z ∈ X (fib i) then 1 else 0
  let cM (i z : V) : ℝ := if z ∈ U i then 1 else 0
  have hR_bound : if q = 3 then R ≤ 2 * Δ else R ≤ Δ := by
    have hR_eq : R = ∑ i : V, ∑ z : V, cR i z * (x i * x z) := by
      dsimp only [R, cR]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      calc ∑ z ∈ X (fib i), x i * x z
          = ∑ z ∈ univ.filter (fun z => z ∈ X (fib i)), x i * x z := by
              congr 1; ext z; simp
        _ = ∑ z : V, if z ∈ X (fib i) then x i * x z else 0 := Finset.sum_filter _ _
        _ = _ := Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    have hΔ_eq : 2 * Δ = ∑ i : V, ∑ z : V, (if z ∈ D.gapSet i \ S (fib i) then (1 : ℝ) else 0) * (x i * x z) := by
      have : 2 * Δ = ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ D.gapSet i \ S j, x z := by
        rw [hT_cross]; ring
      rw [this]
      have hrew : ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ D.gapSet i \ S j, x z =
          ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ D.gapSet i \ S (fib i), x z :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by rw [hfib_eq i j hi]
      rw [hrew, hsum_fib (fun i => x i * ∑ z ∈ D.gapSet i \ S (fib i), x z)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      calc ∑ z ∈ D.gapSet i \ S (fib i), x i * x z
          = ∑ z ∈ univ.filter (fun z => z ∈ D.gapSet i \ S (fib i)), x i * x z := by congr 1; ext z; simp
        _ = ∑ z : V, if z ∈ D.gapSet i \ S (fib i) then x i * x z else 0 := Finset.sum_filter _ _
        _ = _ := Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    have hsym_R : 2 * R = ∑ i : V, ∑ z : V, (cR i z + cR z i) * (x i * x z) := by
      have hcomm : ∑ i : V, ∑ z : V, cR z i * (x i * x z) = ∑ i : V, ∑ z : V, cR i z * (x i * x z) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      calc 2 * R = R + R := two_mul R
        _ = (∑ i : V, ∑ z : V, cR i z * (x i * x z)) + ∑ i : V, ∑ z : V, cR z i * (x i * x z) := by
              rw [hR_eq, hcomm]
        _ = _ := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
    have hno_both4 : q = 4 → ∀ i z, z ∈ X (fib i) → i ∈ X (fib z) → False := by
      intro hq4 i z h1 h2; subst hq4
      exact hQF 4 (by omega) le_rfl i (DirWalk.trans (hX_prop i z h1).2.2 (hX_prop z i h2).2.2)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) => Finset.sum_le_sum fun z (_ : z ∈ univ) =>
      show (cR i z + cR z i) * (x i * x z) ≤
          (if q = 3 then (2 : ℝ) else 1) * ((if z ∈ D.gapSet i \ S (fib i) then (1 : ℝ) else 0) * (x i * x z)) by
        have hxx : 0 ≤ x i * x z := mul_nonneg (hx i) (hx z)
        have hgap_sym : z ∈ D.gapSet i \ S (fib i) ↔ i ∈ D.gapSet z \ S (fib z) := by
          simp only [mem_sdiff]; constructor
          · rintro ⟨hg, hns⟩; exact ⟨D.gapSet_symm.mp hg, fun h => hns (by
              have heq := hfib_eq i (fib z) h; rw [heq]; exact hfib_mem z)⟩
          · rintro ⟨hg, hns⟩; exact ⟨D.gapSet_symm.mp hg, fun h => hns (by
              have heq := hfib_eq z (fib i) h; rw [heq]; exact hfib_mem i)⟩
        rcases hq with rfl | rfl
        · simp only [ite_true]
          by_cases h1 : z ∈ X (fib i)
          · have hmem := Finset.mem_sdiff.mpr ⟨(hX_prop i z h1).2.1, (hX_prop i z h1).1⟩
            by_cases h2 : i ∈ X (fib z)
            · simp only [cR, h1, h2, hmem, ite_true]; linarith only [hxx]
            · simp only [cR, h1, h2, hmem, ite_true, ite_false]; linarith only [hxx]
          · by_cases h2 : i ∈ X (fib z)
            · have hmem := hgap_sym.mpr (Finset.mem_sdiff.mpr ⟨(hX_prop z i h2).2.1, (hX_prop z i h2).1⟩)
              simp only [cR, h1, h2, hmem, ite_true, ite_false]; linarith only [hxx]
            · simp only [cR, h1, h2, ite_false, add_zero, zero_mul]
              exact mul_nonneg (by norm_num) (mul_nonneg (by split_ifs <;> norm_num) hxx)
        · have hne43 : ¬ (4 = 3) := by omega
          simp only [hne43, ite_false, one_mul]
          by_cases h1 : z ∈ X (fib i)
          · have hmem := Finset.mem_sdiff.mpr ⟨(hX_prop i z h1).2.1, (hX_prop i z h1).1⟩
            have hnot2 : i ∉ X (fib z) := hno_both4 rfl i z h1
            simp only [cR, h1, hnot2, hmem, ite_true, ite_false, add_zero, one_mul, le_refl]
          · by_cases h2 : i ∈ X (fib z)
            · have hmem := hgap_sym.mpr (Finset.mem_sdiff.mpr ⟨(hX_prop z i h2).2.1, (hX_prop z i h2).1⟩)
              simp only [cR, h1, h2, hmem, ite_true, ite_false, zero_add, one_mul, le_refl]
            · simp only [cR, h1, h2, ite_false, add_zero, zero_mul]
              exact mul_nonneg (by split_ifs <;> norm_num) hxx
    simp_rw [← Finset.mul_sum] at hsum
    rw [← hsym_R, ← hΔ_eq] at hsum
    rcases hq with rfl | rfl
    · simp only [ite_true] at hsum ⊢; linarith only [hsum]
    · have hne43 : ¬ (4 = 3) := by omega
      simp only [hne43, ite_false, one_mul] at hsum ⊢; linarith only [hsum]
  have hMR_bound : if q = 3 then M + R ≤ K + Δ else M + R ≤ K := by
    let cMR (i z : V) : ℝ := cM i z + cR i z
    have hMR_eq : M + R = ∑ i : V, ∑ z : V, cMR i z * (x i * x z) := by
      dsimp only [M, R, cMR, cM, cR]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      calc (∑ z ∈ U i, x i * x z) + ∑ z ∈ X (fib i), x i * x z
          = (∑ z : V, (if z ∈ U i then 1 else 0) * (x i * x z)) +
            (∑ z : V, (if z ∈ X (fib i) then 1 else 0) * (x i * x z)) := by
              congr 1
              · rw [show (∑ z : V, (if z ∈ U i then (1 : ℝ) else 0) * (x i * x z)) =
                      ∑ z : V, if z ∈ U i then x i * x z else 0 from
                    Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring,
                  ← Finset.sum_filter]; congr 1; ext z; simp
              · rw [show (∑ z : V, (if z ∈ X (fib i) then (1 : ℝ) else 0) * (x i * x z)) =
                      ∑ z : V, if z ∈ X (fib i) then x i * x z else 0 from
                    Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring,
                  ← Finset.sum_filter]; congr 1; ext z; simp
        _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hK_eq : 2 * K = ∑ i : V, ∑ z : V, (if z ∉ S (fib i) then (1 : ℝ) else 0) * (x i * x z) := by
      have : 2 * K = ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ univ \ S j, x z := by rw [hK_cross]; ring
      rw [this]
      calc ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ univ \ S j, x z
          = ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ univ \ S (fib i), x z :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by rw [hfib_eq i j hi]
        _ = ∑ i : V, x i * ∑ z ∈ univ \ S (fib i), x z := hsum_fib _
        _ = _ := Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum, show (∑ z : V, (if z ∉ S (fib i) then (1 : ℝ) else 0) * (x i * x z)) =
                  ∑ z : V, if z ∉ S (fib i) then x i * x z else 0 from
                Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring,
              ← Finset.sum_filter]; congr 1; ext z; simp
    have hΔ_eq : 2 * Δ = ∑ i : V, ∑ z : V, (if z ∈ D.gapSet i \ S (fib i) then (1 : ℝ) else 0) * (x i * x z) := by
      have : 2 * Δ = ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ D.gapSet i \ S j, x z := by rw [hT_cross]; ring
      rw [this]
      calc ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ D.gapSet i \ S j, x z
          = ∑ j : J, ∑ i ∈ S j, x i * ∑ z ∈ D.gapSet i \ S (fib i), x z :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by rw [hfib_eq i j hi]
        _ = ∑ i : V, x i * ∑ z ∈ D.gapSet i \ S (fib i), x z := hsum_fib _
        _ = _ := Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum, show (∑ z : V, (if z ∈ D.gapSet i \ S (fib i) then (1 : ℝ) else 0) * (x i * x z)) =
                  ∑ z : V, if z ∈ D.gapSet i \ S (fib i) then x i * x z else 0 from
                Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring,
              ← Finset.sum_filter]; congr 1; ext z; simp
    have hsym_MR : 2 * (M + R) = ∑ i : V, ∑ z : V, (cMR i z + cMR z i) * (x i * x z) := by
      have hcomm : ∑ i : V, ∑ z : V, cMR z i * (x i * x z) = ∑ i : V, ∑ z : V, cMR i z * (x i * x z) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      calc 2 * (M + R) = (M + R) + (M + R) := two_mul _
        _ = (∑ i : V, ∑ z : V, cMR i z * (x i * x z)) + ∑ i : V, ∑ z : V, cMR z i * (x i * x z) := by
              rw [hMR_eq, hcomm]
        _ = _ := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
    have hcMR_prop : ∀ i z, cMR i z = 1 → z ∉ S (fib i) ∧ (D.DirWalk 1 i z ∨ D.DirWalk 2 i z) := by
      intro i z h1; dsimp only [cMR, cM, cR] at h1
      by_cases hU : z ∈ U i
      · exact hU_prop i z hU
      · by_cases hX : z ∈ X (fib i)
        · exact ⟨(hX_prop i z hX).1, Or.inr (hX_prop i z hX).2.2⟩
        · simp [hU, hX] at h1
    have hcMR_01 : ∀ i z, cMR i z = 0 ∨ cMR i z = 1 := fun i z => by
      dsimp only [cMR, cM, cR]
      by_cases h1 : z ∈ U i
      · have h2 : z ∉ X (fib i) := Finset.disjoint_left.mp (hU_disj_X i) h1
        right; simp [h1, h2]
      · by_cases h2 : z ∈ X (fib i)
        · right; simp [h1, h2]
        · left; simp [h1, h2]
    have hns_sym : ∀ i z, z ∉ S (fib i) ↔ i ∉ S (fib z) := fun i z =>
      ⟨fun h1 h2 => h1 (by rw [hfib_eq i (fib z) h2]; exact hfib_mem z),
       fun h1 h2 => h1 (by rw [hfib_eq z (fib i) h2]; exact hfib_mem i)⟩
    have hpt : ∀ i z : V,
        (cMR i z + cMR z i) * (x i * x z) ≤
          ((if z ∉ S (fib i) then (1 : ℝ) else 0) +
            if q = 3 then (if z ∈ D.gapSet i \ S (fib i) then (1 : ℝ) else 0) else 0) * (x i * x z) := by
      intro i z
      have hxx : 0 ≤ x i * x z := mul_nonneg (hx i) (hx z)
      refine mul_le_mul_of_nonneg_right ?_ hxx
      rcases hcMR_01 i z with h1 | h1 <;> rcases hcMR_01 z i with h2 | h2
      · rw [h1, h2]; norm_num
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      · rw [h1, h2]; have hns := (hns_sym i z).mpr (hcMR_prop z i h2).1
        rw [ite_eq_left hns, zero_add]
        have hnn : 0 ≤ if q = 3 then (if z ∈ D.gapSet i \ S (fib i) then (1 : ℝ) else 0) else 0 := by
          split_ifs <;> norm_num
        exact le_add_of_nonneg_right hnn
      · rw [h1, h2]; have hns := (hcMR_prop i z h1).1
        rw [ite_eq_left hns, add_zero]
        have hnn : 0 ≤ if q = 3 then (if z ∈ D.gapSet i \ S (fib i) then (1 : ℝ) else 0) else 0 := by
          split_ifs <;> norm_num
        exact le_add_of_nonneg_right hnn
      · have hns := (hcMR_prop i z h1).1
        have hw1 := (hcMR_prop i z h1).2
        have hw2 := (hcMR_prop z i h2).2
        rcases hq with rfl | rfl
        · -- `q = 3`: must be a gap!
          have hg : z ∈ D.gapSet i := (mem_gapSet D).mpr ⟨fun heq => hns (heq ▸ hfib_mem i),
            fun hiz => by
              rcases hw2 with w | w
              · exact hQF 2 (by omega) (by omega) i (DirWalk.trans (DirWalk.cons hiz (DirWalk.nil z)) w)
              · exact hQF 3 (by omega) le_rfl i (DirWalk.trans (DirWalk.cons hiz (DirWalk.nil z)) w),
            fun hzi => by
              rcases hw1 with w | w
              · exact hQF 2 (by omega) (by omega) z (DirWalk.trans (DirWalk.cons hzi (DirWalk.nil i)) w)
              · exact hQF 3 (by omega) le_rfl z (DirWalk.trans (DirWalk.cons hzi (DirWalk.nil i)) w)⟩
          rw [h1, h2]; simp [hns, hg]
        · -- `q = 4`: impossible!
          exfalso
          rcases hw1 with w1 | w1 <;> rcases hw2 with w2 | w2
          · exact hQF 2 (by omega) (by omega) i (DirWalk.trans w1 w2)
          · exact hQF 3 (by omega) (by omega) i (DirWalk.trans w1 w2)
          · exact hQF 3 (by omega) (by omega) i (DirWalk.trans w1 w2)
          · exact hQF 4 (by omega) le_rfl i (DirWalk.trans w1 w2)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) => Finset.sum_le_sum fun z (_ : z ∈ univ) => hpt i z
    rw [← hsym_MR] at hsum
    rcases hq with rfl | rfl
    · simp only [ite_true] at hsum ⊢
      have hrhs : ∑ i : V, ∑ z : V,
            ((if z ∉ S (fib i) then (1 : ℝ) else 0) + (if z ∈ D.gapSet i \ S (fib i) then (1 : ℝ) else 0)) * (x i * x z) =
          2 * K + 2 * Δ := by
        rw [hK_eq, hΔ_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrhs] at hsum; linarith only [hsum]
    · have hne43 : ¬ (4 = 3) := by omega
      simp only [hne43, ite_false, add_zero] at hsum ⊢
      rw [← hK_eq] at hsum; linarith only [hsum]
  -- Final Cauchy–Schwarz closure `(1)`!
  have hmin_le := min_MR_le_q3_q4 hq hK_nn hΔ_nn hΔ_le_K hR_bound hMR_bound
  have hW_le : D.radiusOneW x v ≤ Real.sqrt m2 * u + Real.sqrt (1 - m2) * Real.sqrt (κ * Δ) := by
    have h1 : D.radiusOneW x v ≤ Real.sqrt m2 * u + min M R := by
      have hm := le_min hW_M hW_R
      by_cases hMR : M ≤ R
      · rwa [min_eq_left hMR]
      · rwa [min_eq_right (le_of_not_ge hMR)]
    rw [h2K] at hmin_le
    change min M R ≤ Real.sqrt (1 - m2) * Real.sqrt (κ * Δ) at hmin_le
    linarith only [h1, hmin_le]
  have hcs := cs_two_term hm2_nn (sub_nonneg.mpr hm2_le1)
    (add_nonneg (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (v i)) (mul_nonneg hκ_pos.le hTS_nn))
    (mul_nonneg hκ_pos.le hΔ_nn)
  have hu_eq : Real.sqrt ((∑ i : V, (v i) ^ 2) + κ * TS) = u := rfl
  have hm_sum : m2 + (1 - m2) = 1 := by ring
  have hrad_sum : ((∑ i : V, (v i) ^ 2) + κ * TS) + κ * Δ =
      (∑ i : V, (v i) ^ 2) + κ * Ttot := by dsimp only [Δ]; ring
  rw [hu_eq, hm_sum, Real.sqrt_one, one_mul, hrad_sum] at hcs
  have hW_final : D.radiusOneW x v ≤ Real.sqrt ((∑ i : V, (v i) ^ 2) + κ * Ttot) :=
    le_trans hW_le hcs
  have hW_nn : 0 ≤ D.radiusOneW x v :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hx i)
      (Finset.le_inf' _ _ fun j _ => add_nonneg (Finset.sum_nonneg fun a _ => hx a) (hv j))
  have hsq_final : (D.radiusOneW x v) ^ 2 ≤ (∑ i : V, (v i) ^ 2) + κ * Ttot := by
    have hT_nn : 0 ≤ Ttot := div_nonneg (D.gapQuad_nonneg hx) (by norm_num : (0 : ℝ) ≤ 2)
    have hr := Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (v i))
      (mul_nonneg hκ_pos.le hT_nn))
    nlinarith only [hW_final, hW_nn, hr]
  unfold radiusOneD; linarith only [hsq_final]

/-- **Turn 23 Theorem 1 (`dag_turn23_trackA.md`, eq. `(1)–(3)`):**
At `q = 3` or `q = 4`, given a local sink `σ i ∈ O_i` at every non-sink (and `σ i = i` at actual sinks),
if every nonempty proper fiber satisfies `SatisfiesRadiusOne q`, then `D` satisfies `SatisfiesRadiusOne q`! -/
theorem radiusOne_of_local_sinks_in_fibers_q3_q4 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : q = 3 ∨ q = 4) (D : OrientedDigraph V) (hQF : D.QFree q)
    (σ : V → V)
    (hσ_mem : ∀ i, (D.out i).Nonempty → σ i ∈ D.out i)
    (hσ_sink : ∀ i, (D.out i).Nonempty → D.out (σ i) ∩ D.out i = ∅)
    (hσ_held : ∀ i, D.out i = ∅ → σ i = i)
    (hfib : ∀ j : V, ∀ S : Finset V, S.Nonempty → S ⊆ univ.filter (fun i => σ i = j) →
      (D.induced S).SatisfiesRadiusOne q) :
    D.SatisfiesRadiusOne q := by
  intro x v hx hv hx_sum
  have hq3 : 3 ≤ q := by rcases hq with rfl | rfl <;> omega
  let S (j : V) : Finset V := univ.filter fun i => σ i = j
  let C (j : V) : Finset V := {j}
  refine radiusOne_of_disjoint_terminal_sets_q3_q4 hq D hQF S C
    (fun j1 j2 hne => Finset.disjoint_left.mpr fun i h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    (fun i => ⟨σ i, Finset.mem_filter.mpr ⟨mem_univ i, rfl⟩⟩)
    (fun j1 j2 hne => Finset.disjoint_singleton.mpr hne)
    (fun j hSne => by
      by_cases hj_sink : D.out j = ∅
      · refine Or.inl ⟨j, hj_sink, rfl, fun i hi => ?_⟩
        have hσi : σ i = j := (Finset.mem_filter.mp hi).2
        by_cases hi_sink : (D.out i).Nonempty
        · right; rw [← hσi]; exact hσ_mem i hi_sink
        · left; rw [← hσi]; exact (hσ_held i (Finset.not_nonempty_iff_eq_empty.mp hi_sink)).symm
      · refine Or.inr ⟨Finset.singleton_nonempty j, fun i hi => ?_⟩
        have hσi : σ i = j := (Finset.mem_filter.mp hi).2
        have hi_nh : (D.out i).Nonempty := by
          by_contra hemp
          have heq := hσ_held i (Finset.not_nonempty_iff_eq_empty.mp hemp)
          rw [heq] at hσi; subst hσi
          exact hj_sink (Finset.not_nonempty_iff_eq_empty.mp hemp)
        refine ⟨by rw [Finset.singleton_subset_iff, ← hσi]; exact hσ_mem i hi_nh,
          fun u hu => by
            rw [Finset.mem_singleton.mp hu, ← hσi]
            ext w; simp only [mem_inter, mem_sdiff, Finset.notMem_empty, iff_false]
            rintro ⟨h1, h2, _⟩
            have hm : w ∈ D.out (σ i) ∩ D.out i := Finset.mem_inter.mpr ⟨h1, h2⟩
            rw [hσ_sink i hi_nh] at hm; simp at hm⟩)
    (fun j hSne => hfib j (S j) hSne Finset.Subset.rfl)
    (fun j _ => by
      intro x' v' hx' hv' hx'_sum
      have hx1 : x' ⟨j, Finset.mem_singleton_self j⟩ = 1 := by
        have hsum_eq : ∑ a : ({j} : Finset V), x' a = x' ⟨j, Finset.mem_singleton_self j⟩ := by
          rw [Finset.sum_eq_single ⟨j, Finset.mem_singleton_self j⟩]
          · intro b _ hb; exfalso; apply hb; exact Subtype.ext (Finset.mem_singleton.mp b.2)
          · intro h; exact absurd (mem_univ _) h
        linarith only [hx'_sum, hsum_eq]
      have h1 : (D.induced ({j} : Finset V)).radiusOneW x' v' = v' ⟨j, Finset.mem_singleton_self j⟩ := by
        unfold radiusOneW radiusOneL outSum
        rw [Finset.sum_eq_single ⟨j, Finset.mem_singleton_self j⟩]
        · have hout_emp : (D.induced ({j} : Finset V)).out ⟨j, Finset.mem_singleton_self j⟩ = ∅ := by
            ext w; simp only [mem_out_induced, Finset.notMem_empty, iff_false]
            rw [Finset.mem_singleton.mp w.2]; exact D.loopless j
          simp [hout_emp, hx1]
        · intro b _ hb; exfalso; apply hb; exact Subtype.ext (Finset.mem_singleton.mp b.2)
        · intro h; exact absurd (mem_univ _) h
      unfold radiusOneD; rw [h1]
      have hG_nn : 0 ≤ (D.induced ({j} : Finset V)).unorderedGap x' :=
        div_nonneg ((D.induced ({j} : Finset V)).gapQuad_nonneg hx') (by norm_num)
      have hv_eq : ∑ a : ({j} : Finset V), (v' a) ^ 2 = (v' ⟨j, Finset.mem_singleton_self j⟩) ^ 2 := by
        rw [Finset.sum_eq_single ⟨j, Finset.mem_singleton_self j⟩]
        · intro b _ hb; exfalso; apply hb; exact Subtype.ext (Finset.mem_singleton.mp b.2)
        · intro h; exact absurd (mem_univ _) h
      have hκ_nn : 0 ≤ 2 / ((q : ℝ) * ((q : ℝ) - 2)) := by
        rcases hq with rfl | rfl <;> norm_num
      rw [hv_eq]; linarith only [mul_nonneg hκ_nn hG_nn])
    hx hv hx_sum ?_
  have hC0 : ∑ j : V, ∑ u ∈ C j, x u * ∑ w ∈ D.gapSet u ∩ C j, x w = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u hu => by
      rw [Finset.mem_singleton.mp hu]
      have : D.gapSet j ∩ {j} = ∅ := by ext w; simp [D.gapSet_irrefl j]
      simp [C, this]
  rw [hC0]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hx _) (Finset.sum_nonneg fun _ _ => hx _)

/-- **Turn 23 Theorem 1 Corollary A:** Every `q ∈ {3, 4}` graph in which every nonempty
induced subgraph has a sink in every nonempty out-neighborhood satisfies `SatisfiesRadiusOne q`!
(In particular, ALL DAGs and ALL acyclic-`O_i` graphs at `q = 3` and `q = 4`!) -/
theorem radiusOne_of_has_local_sinks_q3_q4 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : q = 3 ∨ q = 4) (D : OrientedDigraph V) (hQF : D.QFree q)
    (hlocal : ∀ S : Finset V, ∀ i ∈ S, (D.out i ∩ S).Nonempty →
      ∃ z ∈ D.out i ∩ S, D.out z ∩ (D.out i ∩ S) = ∅) :
    D.SatisfiesRadiusOne q := by
  -- Strong induction on `|S|` proving `(D.induced S).SatisfiesRadiusOne q` for all nonempty `S`.
  have hmain : ∀ m : ℕ, ∀ S : Finset V, S.card = m → S.Nonempty → (D.induced S).SatisfiesRadiusOne q := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hcard hSne
      by_cases hm1 : S.card = 1
      · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hm1
        intro x' v' hx' _ hx'_sum
        have hx1 : x' ⟨s, Finset.mem_singleton_self s⟩ = 1 := by
          have hsum_eq : ∑ a : ({s} : Finset V), x' a = x' ⟨s, Finset.mem_singleton_self s⟩ := by
            rw [Finset.sum_eq_single ⟨s, Finset.mem_singleton_self s⟩]
            · intro b _ hb; exfalso; apply hb; exact Subtype.ext (Finset.mem_singleton.mp b.2)
            · intro h; exact absurd (mem_univ _) h
          linarith only [hx'_sum, hsum_eq]
        have hW : (D.induced ({s} : Finset V)).radiusOneW x' v' = v' ⟨s, Finset.mem_singleton_self s⟩ := by
          unfold radiusOneW radiusOneL outSum
          rw [Finset.sum_eq_single ⟨s, Finset.mem_singleton_self s⟩]
          · have hout_emp : (D.induced ({s} : Finset V)).out ⟨s, Finset.mem_singleton_self s⟩ = ∅ := by
              ext w; simp only [mem_out_induced, Finset.notMem_empty, iff_false]
              rw [Finset.mem_singleton.mp w.2]; exact D.loopless s
            simp [hout_emp, hx1]
          · intro b _ hb; exfalso; apply hb; exact Subtype.ext (Finset.mem_singleton.mp b.2)
          · intro h; exact absurd (mem_univ _) h
        unfold radiusOneD; rw [hW]
        have hv_eq : ∑ a : ({s} : Finset V), (v' a) ^ 2 = (v' ⟨s, Finset.mem_singleton_self s⟩) ^ 2 := by
          rw [Finset.sum_eq_single ⟨s, Finset.mem_singleton_self s⟩]
          · intro b _ hb; exfalso; apply hb; exact Subtype.ext (Finset.mem_singleton.mp b.2)
          · intro h; exact absurd (mem_univ _) h
        have hκ_nn : 0 ≤ 2 / ((q : ℝ) * ((q : ℝ) - 2)) := by rcases hq with rfl | rfl <;> norm_num
        have hG_nn : 0 ≤ (D.induced ({s} : Finset V)).unorderedGap x' :=
          div_nonneg ((D.induced ({s} : Finset V)).gapQuad_nonneg hx') (by norm_num)
        rw [hv_eq]; linarith only [mul_nonneg hκ_nn hG_nn]
      · -- Choose a local sink selector `σ` on `D.induced S`.
        let HS := D.induced S
        have hex : ∀ i : S, (HS.out i).Nonempty → ∃ z ∈ HS.out i, HS.out z ∩ HS.out i = ∅ := fun i hi => by
          obtain ⟨u, hu⟩ := hi
          have hne : (D.out i.1 ∩ S).Nonempty := ⟨u.1, Finset.mem_inter.mpr ⟨(mem_out_induced D S i u).mp hu, u.2⟩⟩
          obtain ⟨z, hz, hemp⟩ := hlocal S i.1 i.2 hne
          refine ⟨⟨z, (Finset.mem_inter.mp hz).2⟩, (mem_out_induced D S i _).mpr (Finset.mem_inter.mp hz).1, ?_⟩
          ext w; simp only [HS, mem_inter, mem_out_induced, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          have hw : w.1 ∈ D.out z ∩ (D.out i.1 ∩ S) :=
            Finset.mem_inter.mpr ⟨h1, Finset.mem_inter.mpr ⟨h2, w.2⟩⟩
          rw [hemp] at hw; simp at hw
        let σ (i : S) : S := if hi : (HS.out i).Nonempty then Classical.choose (hex i hi) else i
        have hσ_mem : ∀ i, (HS.out i).Nonempty → σ i ∈ HS.out i := fun i hi => by
          dsimp only [σ]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hex i hi)).1
        have hσ_sink : ∀ i, (HS.out i).Nonempty → HS.out (σ i) ∩ HS.out i = ∅ := fun i hi => by
          dsimp only [σ]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hex i hi)).2
        have hσ_held : ∀ i, HS.out i = ∅ → σ i = i := fun i hi => by
          dsimp only [σ]; rw [dite_eq_right (by simp [hi])]
        have : Nonempty S := hSne.to_subtype
        refine radiusOne_of_local_sinks_in_fibers_q3_q4 hq HS (qfree_induced hQF S) σ hσ_mem hσ_sink hσ_held ?_
        intro j T hTne hTsub
        by_cases hT_full : T = univ
        · -- `T = univ` forces `σ i = j` for all `i ∈ S`, so `j` is an actual sink seen by every `i ∈ S`!
          have hσj : σ j = j := (Finset.mem_filter.mp (hTsub (hT_full ▸ mem_univ j))).2
          have hj_sink : HS.out j = ∅ := by
            by_contra hne
            have hm := hσ_mem j (Finset.nonempty_iff_ne_empty.mpr hne); rw [hσj] at hm
            exact HS.loopless j hm
          intro x' v' hx' hv' hx'_sum
          have hW_le : (HS.induced T).radiusOneW x' v' ≤ v' ⟨j, hT_full ▸ mem_univ j⟩ := by
            calc (HS.induced T).radiusOneW x' v'
                ≤ ∑ a : T, x' a * v' ⟨j, hT_full ▸ mem_univ j⟩ :=
                  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by
                    have hσa : σ a.1 = j := (Finset.mem_filter.mp (hTsub (hT_full ▸ mem_univ a.1))).2
                    have hmem : (⟨j, hT_full ▸ mem_univ j⟩ : T) ∈ insert a ((HS.induced T).out a) := by
                      by_cases ha_nh : (HS.out a.1).Nonempty
                      · rw [← hσa]; exact Finset.mem_insert_of_mem ((mem_out_induced HS T _ _).mpr (hσ_mem a.1 ha_nh))
                      · have := hσ_held a.1 (Finset.not_nonempty_iff_eq_empty.mp ha_nh)
                        rw [this] at hσa
                        have heq : (⟨j, hT_full ▸ mem_univ j⟩ : T) = a := Subtype.ext hσa.symm
                        rw [heq]; exact Finset.mem_insert_self a _
                    have hinf := Finset.inf'_le (f := fun c => (HS.induced T).outSum x' c + v' c) hmem
                    have hout0 : (HS.induced T).outSum x' ⟨j, hT_full ▸ mem_univ j⟩ = 0 :=
                      Finset.sum_eq_zero fun c hc => by
                        have := (mem_out_induced HS T _ _).mp hc; simp [hj_sink] at this
                    unfold radiusOneL; linarith only [hinf, hout0]) (hx' a)
              _ = v' ⟨j, hT_full ▸ mem_univ j⟩ := by rw [← Finset.sum_mul, hx'_sum, one_mul]
          have hv_le : (v' ⟨j, hT_full ▸ mem_univ j⟩) ^ 2 ≤ ∑ a : T, (v' a) ^ 2 :=
            Finset.single_le_sum (f := fun a => (v' a) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
          have hκ_nn : 0 ≤ 2 / ((q : ℝ) * ((q : ℝ) - 2)) := by rcases hq with rfl | rfl <;> norm_num
          have hG_nn : 0 ≤ (HS.induced T).unorderedGap x' :=
            div_nonneg ((HS.induced T).gapQuad_nonneg hx') (by norm_num)
          have hW_nn : 0 ≤ (HS.induced T).radiusOneW x' v' :=
            Finset.sum_nonneg fun a _ => mul_nonneg (hx' a)
              (Finset.le_inf' _ _ fun c _ => add_nonneg (Finset.sum_nonneg fun _ _ => hx' _) (hv' c))
          unfold radiusOneD; nlinarith only [hW_le, hW_nn, hv_le, mul_nonneg hκ_nn hG_nn]
        let T' : Finset V := T.image Subtype.val
        have hT'_ne : T'.Nonempty := hTne.image Subtype.val
        have hT'_sub : T' ⊆ S := fun u hu => by rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩; exact a.2
        have hT'_lt : T'.card < m := by
          rw [← hcard]
          have hnot_eq : T' ≠ S := fun heq => hT_full (by
            ext a; simp only [mem_univ, iff_true]
            have ha' : a.1 ∈ T' := by rw [heq]; exact a.2
            rcases Finset.mem_image.mp ha' with ⟨b, hb, hbv⟩
            have hba : b = a := Subtype.ext hbv
            rwa [← hba])
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT'_sub, hnot_eq⟩)
        -- Transport `ih` from `D.induced T'` to `HS.induced T`.
        have hrad_T' := ih T'.card hT'_lt T' rfl hT'_ne
        intro x' v' hx' hv' hx'_sum
        let e : T ≃ T' :=
          { toFun := fun a => ⟨a.1.1, Finset.mem_image_of_mem _ a.2⟩
            invFun := fun b => ⟨⟨b.1, hT'_sub b.2⟩, by
              rcases Finset.mem_image.mp b.2 with ⟨a, ha, heq⟩
              convert ha using 1; exact Subtype.ext heq.symm⟩
            left_inv := fun a => Subtype.ext (Subtype.ext rfl)
            right_inv := fun b => Subtype.ext rfl }
        let x'' : T' → ℝ := fun b => x' (e.symm b)
        let v'' : T' → ℝ := fun b => v' (e.symm b)
        have hx''_sum : ∑ b : T', x'' b = 1 := by
          rw [← hx'_sum]; exact Fintype.sum_equiv e.symm x'' x' fun _ => rfl
        have h0 := hrad_T' x'' v'' (fun b => hx' _) (fun b => hv' _) hx''_sum
        have hout_eq : ∀ a : T, (HS.induced T).outSum x' a = (D.induced T').outSum x'' (e a) := fun a => by
          unfold outSum
          refine Finset.sum_bij (fun c _ => e c)
            (fun c hc => (mem_out_induced D T' _ _).mpr ((mem_out_induced D S _ _).mp ((mem_out_induced HS T _ _).mp hc)))
            (fun _ _ _ _ h => e.injective h)
            (fun b hb => ⟨e.symm b, (mem_out_induced HS T _ _).mpr ((mem_out_induced D S _ _).mpr
              (by simpa [e] using (mem_out_induced D T' _ _).mp hb)), e.apply_symm_apply b⟩)
            (fun c _ => by simp [x''])
        have hgap_eq : ∀ a : T, (HS.induced T).gapSum x' a = (D.induced T').gapSum x'' (e a) := fun a => by
          unfold gapSum
          refine Finset.sum_bij (fun c _ => e c)
            (fun c hc => by
              have h := (mem_gapSet (HS.induced T)).mp hc
              exact (mem_gapSet (D.induced T')).mpr
                ⟨fun heq => h.1 (e.injective heq),
                 fun h1 => h.2.1 ((mem_out_induced HS T _ _).mpr ((mem_out_induced D S _ _).mpr ((mem_out_induced D T' _ _).mp h1))),
                 fun h2 => h.2.2 ((mem_out_induced HS T _ _).mpr ((mem_out_induced D S _ _).mpr ((mem_out_induced D T' _ _).mp h2)))⟩)
            (fun _ _ _ _ h => e.injective h)
            (fun b hb => by
              have h := (mem_gapSet (D.induced T')).mp hb
              refine ⟨e.symm b, (mem_gapSet (HS.induced T)).mpr
                ⟨fun heq => h.1 (by simpa using congrArg e heq),
                 fun h1 => h.2.1 ((mem_out_induced D T' _ _).mpr
                   (by simpa [e] using (mem_out_induced D S _ _).mp ((mem_out_induced HS T _ _).mp h1))),
                 fun h2 => h.2.2 ((mem_out_induced D T' _ _).mpr
                   (by simpa [e] using (mem_out_induced D S _ _).mp ((mem_out_induced HS T _ _).mp h2)))⟩, e.apply_symm_apply b⟩)
            (fun c _ => by simp [x''])
        have hD_eq : (HS.induced T).radiusOneD q x' v' = (D.induced T').radiusOneD q x'' v'' := by
          unfold radiusOneD
          have hveq : ∑ a : T, (v' a) ^ 2 = ∑ b : T', (v'' b) ^ 2 :=
            Fintype.sum_equiv e (fun a => (v' a) ^ 2) (fun b => (v'' b) ^ 2) fun a => by simp [v'']
          have hTeq : (HS.induced T).unorderedGap x' = (D.induced T').unorderedGap x'' := by
            unfold unorderedGap gapQuad; congr 1
            exact Fintype.sum_equiv e _ _ fun a => by simp [x'', hgap_eq a]
          have hWeq : (HS.induced T).radiusOneW x' v' = (D.induced T').radiusOneW x'' v'' := by
            unfold radiusOneW
            refine Fintype.sum_equiv e _ _ fun a => ?_
            have hL : (HS.induced T).radiusOneL x' v' a = (D.induced T').radiusOneL x'' v'' (e a) := by
              unfold radiusOneL; apply le_antisymm
              · apply Finset.le_inf'; intro b hb
                have hbi : e.symm b ∈ insert a ((HS.induced T).out a) := by
                  rcases Finset.mem_insert.mp hb with rfl | hbo
                  · exact Finset.mem_insert_self a _
                  · exact Finset.mem_insert_of_mem ((mem_out_induced HS T _ _).mpr
                      ((mem_out_induced D S _ _).mpr (by simpa [e] using (mem_out_induced D T' _ _).mp hbo)))
                have := Finset.inf'_le (f := fun c => (HS.induced T).outSum x' c + v' c) hbi
                rw [hout_eq (e.symm b), e.apply_symm_apply b] at this; exact this
              · apply Finset.le_inf'; intro c hc
                have hci : e c ∈ insert (e a) ((D.induced T').out (e a)) := by
                  rcases Finset.mem_insert.mp hc with rfl | hco
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem ((mem_out_induced D T' _ _).mpr
                      ((mem_out_induced D S _ _).mp ((mem_out_induced HS T _ _).mp hco)))
                have := Finset.inf'_le (f := fun b => (D.induced T').outSum x'' b + v'' b) hci
                rw [← hout_eq c] at this; dsimp only [v''] at this; rwa [e.symm_apply_apply] at this
            simp [x'', hL]
          rw [hveq, hTeq, hWeq]
        rw [hD_eq]; exact h0
  by_cases hne : (univ : Finset V).Nonempty
  · have h := hmain (univ : Finset V).card univ rfl hne
    intro x v hx hv hx_sum
    let U : Finset V := univ
    let x' : U → ℝ := fun a => x a.1
    let v' : U → ℝ := fun a => v a.1
    have hx'_sum : ∑ a : U, x' a = 1 := (Finset.sum_coe_sort U x).trans hx_sum
    have h0 := h x' v' (fun a => hx a.1) (fun a => hv a.1) hx'_sum
    have hveq : ∑ a : U, (v' a) ^ 2 = ∑ a : V, (v a) ^ 2 := Finset.sum_coe_sort U (fun a => (v a) ^ 2)
    have hTeq : (D.induced U).unorderedGap x' = D.unorderedGap x := by
      unfold unorderedGap gapQuad; congr 1
      have : ∀ a : U, (D.induced U).gapSum x' a = D.gapSum x a.1 := fun a => by
        rw [gapSum_induced]; unfold gapSum; simp [U]
      simp_rw [this]; exact Finset.sum_coe_sort U (fun a => x a * D.gapSum x a)
    have hWeq : (D.induced U).radiusOneW x' v' = D.radiusOneW x v := by
      unfold radiusOneW
      have hL : ∀ a : U, (D.induced U).radiusOneL x' v' a = D.radiusOneL x v a.1 := fun a => by
        unfold radiusOneL; apply le_antisymm
        · apply Finset.le_inf'; intro b hb
          have hbi : (⟨b, mem_univ b⟩ : U) ∈ insert a ((D.induced U).out a) := by
            rcases Finset.mem_insert.mp hb with rfl | hbo
            · exact Finset.mem_insert_self a _
            · exact Finset.mem_insert_of_mem ((mem_out_induced D U _ _).mpr hbo)
          have hle := Finset.inf'_le (f := fun c => (D.induced U).outSum x' c + v' c) hbi
          have ho : (D.induced U).outSum x' ⟨b, mem_univ b⟩ = D.outSum x b := by
            rw [outSum_induced]; unfold outSum; simp [U]
          rw [ho] at hle; exact hle
        · apply Finset.le_inf'; intro c hc
          have hci : c.1 ∈ insert a.1 (D.out a.1) := by
            rcases Finset.mem_insert.mp hc with rfl | hco
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem ((mem_out_induced D U _ _).mp hco)
          have hle := Finset.inf'_le (f := fun b => D.outSum x b + v b) hci
          have ho : (D.induced U).outSum x' c = D.outSum x c.1 := by
            rw [outSum_induced]; unfold outSum; simp [U]
          rw [ho]; exact hle
      simp_rw [hL]; exact Finset.sum_coe_sort U (fun a => x a * D.radiusOneL x v a)
    unfold radiusOneD at h0 ⊢; rwa [hveq, hTeq, hWeq] at h0
  · intro x _ _ _ hx_sum
    have : univ = (∅ : Finset V) := Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : ∑ i : V, x i = 0 := by rw [this, Finset.sum_empty]
    linarith only [hx_sum, h0]

/-- **Turn 23 Theorem 1 Corollary B:** Every admissible cyclic interval `C_N^{1..k}`
(`N ≥ q * k + 1`, `q = 3` or `4`) satisfies `SatisfiesRadiusOne q`! -/
theorem radiusOne_cyclic_interval_q3_q4 {q N k : ℕ} (hq : q = 3 ∨ q = 4) (hN : q * k + 1 ≤ N) :
    (cyclicInterval N k (by rcases hq with rfl | rfl <;> omega)).SatisfiesRadiusOne q := by
  have h2k : 2 * k < N := by rcases hq with rfl | rfl <;> omega
  let D := cyclicInterval N k h2k
  have hQF : D.QFree q := by
    intro m hm1 hmq u hw
    have hwalk : ∀ (t : ℕ) (a b : Fin N), D.DirWalk t a b → t * k < N →
        t ≤ (b - a).val ∧ (b - a).val ≤ t * k := by
      intro t a b w
      induction w with
      | nil u =>
        intro _; have : NeZero N := ⟨by omega⟩; simp
      | @cons t' x y z hxy _ ih =>
        intro hlt
        have : NeZero N := ⟨by omega⟩
        simp only [D, cyclicInterval, mem_filter, mem_univ, true_and] at hxy
        have ⟨h1, h2⟩ := ih (by nlinarith)
        have hsum : (z - x) = (z - y) + (y - x) := by rw [sub_add_sub_cancel]
        have hval := congrArg Fin.val hsum
        rw [Fin.val_add] at hval
        have hlt_add : (z - y).val + (y - x).val < N := by nlinarith
        rw [Nat.mod_eq_of_lt hlt_add] at hval
        exact ⟨by omega, by nlinarith⟩
    have ⟨hlo, _⟩ := hwalk m u u hw (by nlinarith)
    have : NeZero N := ⟨by omega⟩
    simp at hlo; omega
  refine radiusOne_of_has_local_sinks_q3_q4 hq D hQF ?_
  intro S i _ hne
  obtain ⟨z, hz, hz_max⟩ := Finset.exists_max_image (D.out i ∩ S) (fun u => (u - i).val) hne
  refine ⟨z, hz, ?_⟩
  ext w; simp only [mem_inter, Finset.notMem_empty, iff_false]
  rintro ⟨hzw, hwi, hwS⟩
  have hle : (w - i).val ≤ (z - i).val := hz_max w (Finset.mem_inter.mpr ⟨hwi, hwS⟩)
  have hz' := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
  have hw' := (Finset.mem_filter.mp hwi).2
  have hzw' := (Finset.mem_filter.mp hzw).2
  have : NeZero N := ⟨by omega⟩
  have hsum : (w - i) = (w - z) + (z - i) := by rw [sub_add_sub_cancel]
  have hval := congrArg Fin.val hsum
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : (w - z).val + (z - i).val < N)] at hval
  omega

/-- **Turn 23 Theorem 1 Corollary C:** At **both `q = 3` and `q = 4`**, every least-order
failure of `SatisfiesRadiusOne q` MUST contain a nonempty sinkless out-neighborhood! -/
theorem min_radiusOne_failure_has_sinkless_out_q3_q4 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : q = 3 ∨ q = 4) (D : OrientedDigraph V) (hQF : D.QFree q)
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ univ → (D.induced S).SatisfiesRadiusOne q)
    (hfail : ¬ D.SatisfiesRadiusOne q) :
    ∃ i : V, (D.out i).Nonempty ∧ ∀ z ∈ D.out i, (D.out z ∩ D.out i).Nonempty := by
  by_contra hall; push Not at hall
  let σ (i : V) : V := if hi : (D.out i).Nonempty then Classical.choose (hall i hi) else i
  have hσ_mem : ∀ i, (D.out i).Nonempty → σ i ∈ D.out i := fun i hi => by
    dsimp only [σ]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hall i hi)).1
  have hσ_sink : ∀ i, (D.out i).Nonempty → D.out (σ i) ∩ D.out i = ∅ := fun i hi => by
    dsimp only [σ]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hall i hi)).2
  have hσ_held : ∀ i, D.out i = ∅ → σ i = i := fun i hi => by
    dsimp only [σ]; rw [dite_eq_right (by simp [hi])]
  refine hfail (radiusOne_of_local_sinks_in_fibers_q3_q4 hq D hQF σ hσ_mem hσ_sink hσ_held ?_)
  intro j S hSne hSsub
  by_cases hfull : S = univ
  · exfalso
    have hσj : σ j = j := (Finset.mem_filter.mp (hSsub (hfull ▸ mem_univ j))).2
    by_cases hj_nh : (D.out j).Nonempty
    · have hm := hσ_mem j hj_nh; rw [hσj] at hm; exact D.loopless j hm
    · -- `j` is an actual sink seen by EVERY `i ∈ V`, so `W ≤ v_j ≤ √(∑ v² + κ T)`, contradicting `hfail`!
      have hj_sink : D.out j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hj_nh
      apply hfail; intro x v hx hv hx_sum
      have hW_le : D.radiusOneW x v ≤ v j := by
        calc D.radiusOneW x v
            ≤ ∑ i : V, x i * v j := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
                have hσi : σ i = j := (Finset.mem_filter.mp (hSsub (hfull ▸ mem_univ i))).2
                have hmem : j ∈ insert i (D.out i) := by
                  by_cases hi_nh : (D.out i).Nonempty
                  · rw [← hσi]; exact Finset.mem_insert_of_mem (hσ_mem i hi_nh)
                  · have := hσ_held i (Finset.not_nonempty_iff_eq_empty.mp hi_nh)
                    rw [this] at hσi; subst hσi; exact Finset.mem_insert_self i _
                have hinf := Finset.inf'_le (f := fun a => D.outSum x a + v a) hmem
                have hout0 : D.outSum x j = 0 := by simp [outSum, hj_sink]
                unfold radiusOneL; linarith only [hinf, hout0]) (hx i)
          _ = v j := by rw [← Finset.sum_mul, hx_sum, one_mul]
      have hv_le : (v j) ^ 2 ≤ ∑ i : V, (v i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (v i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
      have hκ_nn : 0 ≤ 2 / ((q : ℝ) * ((q : ℝ) - 2)) := by rcases hq with rfl | rfl <;> norm_num
      have hG_nn : 0 ≤ D.unorderedGap x := div_nonneg (D.gapQuad_nonneg hx) (by norm_num)
      have hW_nn : 0 ≤ D.radiusOneW x v :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hx i)
          (Finset.le_inf' _ _ fun a _ => add_nonneg (Finset.sum_nonneg fun _ _ => hx _) (hv a))
      unfold radiusOneD; nlinarith only [hW_le, hW_nn, hv_le, mul_nonneg hκ_nn hG_nn]
  · exact hproper S hSne hfull

/-- **Turn 23 Theorem 2 (Arbitrary Nesting / Substitution Closure):**
If `G` and every block `H i` satisfy `SatisfiesRadiusOne q` (`q ≥ 3`), then `G.subst H`
satisfies `SatisfiesRadiusOne q`! -/
theorem radiusOne_subst_closed {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (G : OrientedDigraph V)
    {W : V → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
    (H : ∀ i, OrientedDigraph (W i))
    (hG : G.SatisfiesRadiusOne q) (hH : ∀ i, (H i).SatisfiesRadiusOne q) :
    (G.subst H).SatisfiesRadiusOne q := by
  intro x v hx hv hx_sum
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hκ_nn : 0 ≤ 2 / ((q : ℝ) * ((q : ℝ) - 2)) :=
    div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  set κ : ℝ := 2 / ((q : ℝ) * ((q : ℝ) - 2))
  let X (i : V) : ℝ := ∑ w : W i, x ⟨i, w⟩
  let Vp (i : V) : ℝ := Real.sqrt ((∑ w : W i, (v ⟨i, w⟩) ^ 2) + κ * (H i).unorderedGap (fun w => x ⟨i, w⟩))
  have hX_nn : ∀ i, 0 ≤ X i := fun i => Finset.sum_nonneg fun _ _ => hx _
  have hVp_nn : ∀ i, 0 ≤ Vp i := fun _ => Real.sqrt_nonneg _
  have hX_sum : ∑ i : V, X i = 1 := by
    rw [← hx_sum]; exact (Fintype.sum_sigma _).symm
  have hout_subst : ∀ p : Σ i, W i,
      (G.subst H).outSum x p = (H p.1).outSum (fun w => x ⟨p.1, w⟩) p.2 + G.outSum X p.1 := by
    intro p; unfold outSum
    have hsplit : (G.subst H).out p =
        ((H p.1).out p.2).image (fun w => (⟨p.1, w⟩ : Σ i, W i)) ∪
        (G.out p.1).biUnion (fun j => univ.image (fun w : W j => (⟨j, w⟩ : Σ i, W i))) := by
      ext q; simp only [subst, mem_filter, mem_univ, true_and, mem_union, mem_image, mem_biUnion]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · left; cases q; dsimp at h1 h2; subst h1; exact ⟨_, h2, rfl⟩
        · right; exact ⟨q.1, h1, q.2, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨j, hj, w, rfl⟩)
        · exact Or.inl ⟨rfl, hw⟩
        · exact Or.inr hj
    have hd : Disjoint (((H p.1).out p.2).image (fun w => (⟨p.1, w⟩ : Σ i, W i)))
        ((G.out p.1).biUnion (fun j => univ.image (fun w : W j => (⟨j, w⟩ : Σ i, W i)))) := by
      refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩
      have : j = p.1 := congrArg Sigma.fst heq
      exact G.loopless p.1 (this ▸ hj)
    rw [hsplit, Finset.sum_union hd]; congr 1
    · rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
    · rw [Finset.sum_biUnion (fun j1 _ j2 _ hne => Finset.disjoint_left.mpr fun q h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Sigma.fst heq).symm)]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
  have hgap_subst : (G.subst H).unorderedGap x =
      (∑ i : V, (H i).unorderedGap (fun w => x ⟨i, w⟩)) + G.unorderedGap X := by
    have hsum_gap : ∑ p : Σ i, W i, x p * (G.subst H).gapSum x p =
        (∑ i : V, (H i).gapQuad (fun w => x ⟨i, w⟩)) + G.gapQuad X := by
      rw [Fintype.sum_sigma]
      have hrow : ∀ i : V, ∑ w : W i, x ⟨i, w⟩ * (G.subst H).gapSum x ⟨i, w⟩ =
          (H i).gapQuad (fun w => x ⟨i, w⟩) + X i * G.gapSum X i := fun i => by
        have hgi : ∀ w : W i, (G.subst H).gapSum x ⟨i, w⟩ =
            (H i).gapSum (fun u => x ⟨i, u⟩) w + G.gapSum X i := fun w => by
          unfold gapSum
          have hsp : (G.subst H).gapSet ⟨i, w⟩ =
              ((H i).gapSet w).image (fun u => (⟨i, u⟩ : Σ a, W a)) ∪
              (G.gapSet i).biUnion (fun j => univ.image (fun u : W j => (⟨j, u⟩ : Σ a, W a))) := by
            ext q; simp only [mem_gapSet, subst, mem_filter, mem_univ, true_and, mem_union, mem_image, mem_biUnion]
            constructor
            · rintro ⟨hne, hno1, hno2⟩
              by_cases heq : q.1 = i
              · left; cases q with | mk q1 qw =>
                dsimp at heq; subst heq
                exact ⟨qw, ⟨fun hw => hne (by simp [hw]),
                  fun hw => hno1 (Or.inl ⟨rfl, hw⟩),
                  fun hw => hno2 (Or.inl ⟨rfl, hw⟩)⟩, rfl⟩
              · right
                exact ⟨q.1, ⟨heq, fun hj => hno1 (Or.inr hj), fun hj => hno2 (Or.inr hj)⟩, q.2, rfl⟩
            · rintro (⟨u, ⟨hu1, hu2, hu3⟩, rfl⟩ | ⟨j, ⟨hj1, hj2, hj3⟩, u, rfl⟩)
              · exact ⟨fun h => hu1 (by simpa using h),
                  by rintro (⟨_, hw⟩ | hj); exact hu2 hw; exact G.loopless i hj,
                  by rintro (⟨_, hw⟩ | hj); exact hu3 hw; exact G.loopless i hj⟩
              · exact ⟨fun h => hj1 (congrArg Sigma.fst h),
                  by rintro (⟨heq, _⟩ | hj); exact hj1 heq; exact hj2 hj,
                  by rintro (⟨heq, _⟩ | hj); exact hj1 heq.symm; exact hj3 hj⟩
          have hd : Disjoint (((H i).gapSet w).image (fun u => (⟨i, u⟩ : Σ a, W a)))
              ((G.gapSet i).biUnion (fun j => univ.image (fun u : W j => (⟨j, u⟩ : Σ a, W a)))) := by
            refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hm⟩
            rcases Finset.mem_image.mp hm with ⟨_, _, heq⟩
            exact ((mem_gapSet G).mp hj).1 (congrArg Sigma.fst heq)
          rw [hsp, Finset.sum_union hd]; congr 1
          · rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
          · rw [Finset.sum_biUnion (fun j1 _ j2 _ hne => Finset.disjoint_left.mpr fun q h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
              exact hne (congrArg Sigma.fst heq).symm)]
            exact Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
        calc ∑ w : W i, x ⟨i, w⟩ * (G.subst H).gapSum x ⟨i, w⟩
            = ∑ w : W i, (x ⟨i, w⟩ * (H i).gapSum (fun u => x ⟨i, u⟩) w + x ⟨i, w⟩ * G.gapSum X i) :=
              Finset.sum_congr rfl fun w _ => by rw [hgi w, mul_add]
          _ = (∑ w : W i, x ⟨i, w⟩ * (H i).gapSum (fun u => x ⟨i, u⟩) w) +
              (∑ w : W i, x ⟨i, w⟩) * G.gapSum X i := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = (H i).gapQuad (fun w => x ⟨i, w⟩) + X i * G.gapSum X i := rfl
      rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib]; rfl
    unfold unorderedGap gapQuad at hsum_gap ⊢
    rw [← Finset.sum_div, ← add_div]
    exact congrArg (· / 2) hsum_gap
  -- Core substitution comparison: `W_{G[H]}(x, v) ≤ W_G(X, Vp)`.
  have hW_le : (G.subst H).radiusOneW x v ≤ G.radiusOneW X Vp := by
    unfold radiusOneW; rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hXi0 : X i = 0
    · have hxz : ∀ w : W i, x ⟨i, w⟩ = 0 := fun w =>
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hx _).mp hXi0 w (mem_univ w)
      simp [hxz, hXi0]
    · have hXi_pos : 0 < X i := lt_of_le_of_ne (hX_nn i) (Ne.symm hXi0)
      obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty i (G.out i))
        fun k => G.outSum X k + Vp k
      rcases Finset.mem_insert.mp hj_mem with hji | hjo
      · rw [hji] at hj_eq
        have hhom := radiusOne_homogeneous hq (hH i)
          (fun w => x ⟨i, w⟩) (fun w => v ⟨i, w⟩) (fun _ => hx _) (fun _ => hv _)
        have hpt : ∀ w : W i, (G.subst H).radiusOneL x v ⟨i, w⟩ ≤
            G.outSum X i + (H i).radiusOneL (fun u => x ⟨i, u⟩) (fun u => v ⟨i, u⟩) w := fun w => by
          obtain ⟨w', hw'_mem, hw'_eq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty w ((H i).out w))
            fun u => (H i).outSum (fun a => x ⟨i, a⟩) u + v ⟨i, u⟩
          have hmem : (⟨i, w'⟩ : Σ a, W a) ∈ insert ⟨i, w⟩ ((G.subst H).out ⟨i, w⟩) := by
            rcases Finset.mem_insert.mp hw'_mem with rfl | hwo
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem_univ _, Or.inl ⟨rfl, hwo⟩⟩)
          have hinf := Finset.inf'_le (f := fun p => (G.subst H).outSum x p + v p) hmem
          rw [hout_subst ⟨i, w'⟩] at hinf
          change (G.subst H).radiusOneL x v ⟨i, w⟩ ≤
            G.outSum X i + (insert w ((H i).out w)).inf' (Finset.insert_nonempty w ((H i).out w))
              (fun u => (H i).outSum (fun a => x ⟨i, a⟩) u + v ⟨i, u⟩)
          rw [hw'_eq]; unfold radiusOneL; linarith only [hinf]
        calc ∑ w : W i, x ⟨i, w⟩ * (G.subst H).radiusOneL x v ⟨i, w⟩
            ≤ ∑ w : W i, x ⟨i, w⟩ * (G.outSum X i + (H i).radiusOneL (fun u => x ⟨i, u⟩) (fun u => v ⟨i, u⟩) w) :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hx _)
          _ = X i * G.outSum X i + (H i).radiusOneW (fun u => x ⟨i, u⟩) (fun u => v ⟨i, u⟩) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
          _ ≤ X i * G.outSum X i + X i * Vp i := by linarith only [hhom]
          _ = X i * G.radiusOneL X Vp i := by
              change X i * G.outSum X i + X i * Vp i =
                X i * (insert i (G.out i)).inf' (Finset.insert_nonempty i (G.out i)) (fun k => G.outSum X k + Vp k)
              rw [hj_eq]; ring
      · -- Case 1: neighboring block `j ∈ G.out i` achieves `G.radiusOneL X Vp i`.
        have hex_wj : ∃ w' : W j, (H j).outSum (fun a => x ⟨j, a⟩) w' + v ⟨j, w'⟩ ≤ Vp j := by
          by_cases hXj0 : X j = 0
          · obtain ⟨w0⟩ := ‹∀ i, Nonempty (W i)› j
            have hxz : ∀ u : W j, x ⟨j, u⟩ = 0 := fun u =>
              (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hx _).mp hXj0 u (mem_univ u)
            refine ⟨w0, ?_⟩
            have ho0 : (H j).outSum (fun a => x ⟨j, a⟩) w0 = 0 := Finset.sum_eq_zero fun _ _ => hxz _
            rw [ho0, zero_add]
            have hsq1 : (v ⟨j, w0⟩) ^ 2 ≤ ∑ u : W j, (v ⟨j, u⟩) ^ 2 :=
              Finset.single_le_sum (f := fun u => (v ⟨j, u⟩) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ w0)
            have hG_nn : 0 ≤ κ * (H j).unorderedGap (fun u => x ⟨j, u⟩) :=
              mul_nonneg hκ_nn (div_nonneg ((H j).gapQuad_nonneg fun _ => hx _) (by norm_num))
            have hVp_sq : (Vp j) ^ 2 = (∑ u : W j, (v ⟨j, u⟩) ^ 2) +
                κ * (H j).unorderedGap (fun u => x ⟨j, u⟩) :=
              Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hG_nn)
            nlinarith only [hsq1, hG_nn, hVp_sq, hv ⟨j, w0⟩, hVp_nn j]
          · have hXj_pos : 0 < X j := lt_of_le_of_ne (hX_nn j) (Ne.symm hXj0)
            have hhom := radiusOne_homogeneous hq (hH j)
              (fun u => x ⟨j, u⟩) (fun u => v ⟨j, u⟩) (fun _ => hx _) (fun _ => hv _)
            have hex_a : ∃ a : W j, (H j).radiusOneL (fun u => x ⟨j, u⟩) (fun u => v ⟨j, u⟩) a ≤ Vp j := by
              by_contra hall; push Not at hall
              have hex_p : ∃ a0 : W j, 0 < x ⟨j, a0⟩ := by
                by_contra hnp; push Not at hnp
                linarith only [hXj_pos, Finset.sum_nonpos fun a (_ : a ∈ univ) => hnp a]
              obtain ⟨a0, ha0⟩ := hex_p
              have hlt : X j * Vp j < (H j).radiusOneW (fun u => x ⟨j, u⟩) (fun u => v ⟨j, u⟩) := by
                dsimp only [X]; rw [Finset.sum_mul]; unfold radiusOneW
                exact Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hall a).le (hx _))
                  ⟨a0, mem_univ a0, mul_lt_mul_of_pos_left (hall a0) ha0⟩
              linarith only [hhom, hlt]
            obtain ⟨a, ha⟩ := hex_a
            obtain ⟨w', _, hw'_eq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty a ((H j).out a))
              fun u => (H j).outSum (fun b => x ⟨j, b⟩) u + v ⟨j, u⟩
            exact ⟨w', by unfold radiusOneL at ha; linarith only [ha, hw'_eq]⟩
        obtain ⟨w', hw'_le⟩ := hex_wj
        have hpt : ∀ w : W i, (G.subst H).radiusOneL x v ⟨i, w⟩ ≤ G.radiusOneL X Vp i := fun w => by
          have hmem : (⟨j, w'⟩ : Σ a, W a) ∈ insert ⟨i, w⟩ ((G.subst H).out ⟨i, w⟩) :=
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem_univ _, Or.inr hjo⟩)
          have hinf := Finset.inf'_le (f := fun p => (G.subst H).outSum x p + v p) hmem
          rw [hout_subst ⟨j, w'⟩] at hinf
          change (G.subst H).radiusOneL x v ⟨i, w⟩ ≤
            (insert i (G.out i)).inf' (Finset.insert_nonempty i (G.out i)) (fun k => G.outSum X k + Vp k)
          rw [hj_eq]; unfold radiusOneL; linarith only [hinf, hw'_le]
        calc ∑ w : W i, x ⟨i, w⟩ * (G.subst H).radiusOneL x v ⟨i, w⟩
            ≤ ∑ w : W i, x ⟨i, w⟩ * G.radiusOneL X Vp i :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hx _)
          _ = X i * G.radiusOneL X Vp i := by rw [← Finset.sum_mul]
  have hG_bd := hG X Vp hX_nn hVp_nn hX_sum
  have hVp_sq_sum : ∑ i : V, (Vp i) ^ 2 =
      (∑ p : Σ i, W i, (v p) ^ 2) + κ * ∑ i : V, (H i).unorderedGap (fun w => x ⟨i, w⟩) := by
    have hpt : ∀ i : V, (Vp i) ^ 2 =
        (∑ w : W i, (v ⟨i, w⟩) ^ 2) + κ * (H i).unorderedGap (fun w => x ⟨i, w⟩) := fun i =>
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg hκ_nn (div_nonneg ((H i).gapQuad_nonneg fun _ => hx _) (by norm_num))))
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_sigma]
  unfold radiusOneD at hG_bd ⊢
  rw [hVp_sq_sum] at hG_bd
  rw [hgap_subst]
  have hW_nn : 0 ≤ (G.subst H).radiusOneW x v :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hx p)
      (Finset.le_inf' _ _ fun q _ => add_nonneg (Finset.sum_nonneg fun _ _ => hx _) (hv q))
  nlinarith only [hG_bd, hW_le, hW_nn]

/-! ### 3. Turn 23 Theorem 3 (`§2`): Sinkless Cycle-Root Class at `q = 3` -/

/-- **Turn 23 Theorem 3 (`dag_turn23_trackA.md`, §2):**
First-moment contradiction at any unshifted threshold-1 minimum (`x > 0, Fx = Aᵀ y, 3Ax + y ≥ 1,
∑ y < 1`) containing a directed `ℓ`-cycle out-neighborhood `C = O_i` (`ℓ ≥ 4`) satisfying:
(1) `I_i` is nonempty, has a source `r` (so `I_r ⊆ F_i`), and sends no arc to `C`;
(2) consecutive vertices of `C` have disjoint out-neighborhoods;
(3) for every `j ∈ I_r`, `|O_j ∩ C| ≤ ℓ - 2`. -/
theorem threshold_sinkless_cycle_root_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (hQF : D.QFree 3)
    {x y : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hy_nn : ∀ u, 0 ≤ y u)
    (hstat : ∀ u, D.gapSum x u = D.inSum y u)
    (hcov : ∀ u, 1 ≤ 3 * D.outSum x u + y u)
    (hY_lt : ∑ u : V, y u < 1)
    (i : V) {ℓ : ℕ} [NeZero ℓ] (hℓ : 4 ≤ ℓ)
    (cyc : Fin ℓ → V) (hcyc_inj : Function.Injective cyc)
    (hO_eq : D.out i = univ.image cyc)
    (hcyc_arc : ∀ t : Fin ℓ, cyc (t + 1) ∈ D.out (cyc t))
    (hC_ind : ∀ t s : Fin ℓ, cyc s ∈ D.out (cyc t) → s = t + 1)
    (hdisj_consec : ∀ t : Fin ℓ, Disjoint (D.out (cyc t)) (D.out (cyc (t + 1))))
    (hI_no_C : ∀ u ∈ D.inn i, ∀ t : Fin ℓ, cyc t ∉ D.out u)
    (r : V) (hr_mem : r ∈ D.inn i) (hr_src : ∀ u ∈ D.inn i, u ∉ D.inn r)
    (hdeg_cap : ∀ j ∈ D.inn r, (D.out j ∩ D.out i).card ≤ ℓ - 2) :
    False := by
  let C : Finset V := D.out i
  have hC_card : C.card = ℓ := by
    rw [show C = univ.image cyc from hO_eq, Finset.card_image_of_injective _ hcyc_inj, Finset.card_fin]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  set c : ℝ := y i
  set d : ℝ := ∑ u ∈ C, y u
  set e : ℝ := ∑ u ∈ D.inn i, y u
  set m : ℝ := ∑ u ∈ C, x u
  have he_eq : e = ∑ u ∈ D.gapSet i, x u := (hstat i).symm
  -- No arc between `r` and `C`, hence `C ⊆ F_r` and `m ≤ y(I_r)`.
  have hC_sub_Fr : C ⊆ D.gapSet r := fun u hu => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (by rwa [← hO_eq])
    refine (mem_gapSet D).mpr ⟨fun heq => D.oriented r i ((mem_inn D).mp hr_mem) (heq ▸ hu),
      hI_no_C r hr_mem t,
      fun htr => qfree_no_triangle hQF le_rfl hu htr ((mem_inn D).mp hr_mem)⟩
  have hm_le_yIr : m ≤ ∑ j ∈ D.inn r, y j := by
    calc m ≤ ∑ u ∈ D.gapSet r, x u := Finset.sum_le_sum_of_subset_of_nonneg hC_sub_Fr fun _ _ _ => hx_nn _
      _ = ∑ j ∈ D.inn r, y j := hstat r
  -- `I_r ⊆ F_i`.
  have hIr_sub_Fi : D.inn r ⊆ D.gapSet i := fun j hj => by
    have hjr : r ∈ D.out j := (mem_inn D).mp hj
    have hri : i ∈ D.out r := (mem_inn D).mp hr_mem
    refine (mem_gapSet D).mpr ⟨fun heq => D.oriented r i hri (heq ▸ hjr),
      fun hij => qfree_no_triangle hQF le_rfl hij hjr hri,
      fun hji => hr_src j ((mem_inn D).mpr hji) hj⟩
  -- For any `u ∈ F_i`, `I_u ∩ C` contains no consecutive pair on `C`, hence `2 * |I_u ∩ C| ≤ ℓ`!
  have hC_indep_bd : ∀ u : V, 2 * (D.inn u ∩ C).card ≤ ℓ := by
    intro u
    let S : Finset (Fin ℓ) := univ.filter fun t => cyc t ∈ D.inn u
    have hScard : S.card = (D.inn u ∩ C).card := by
      refine Finset.card_bij (fun t _ => cyc t)
        (fun t ht => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).2,
          by change cyc t ∈ D.out i; rw [hO_eq]; exact Finset.mem_image_of_mem cyc (mem_univ t)⟩)
        (fun _ _ _ _ h => hcyc_inj h)
        (fun v hv => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (by rw [← hO_eq]; exact (Finset.mem_inter.mp hv).2)
          exact ⟨t, Finset.mem_filter.mpr ⟨mem_univ t, (Finset.mem_inter.mp hv).1⟩, rfl⟩)
    let S1 : Finset (Fin ℓ) := S.image (· + 1)
    have hS1_card : S1.card = S.card :=
      Finset.card_image_of_injective S fun _ _ h => add_right_cancel h
    have hdisj : Disjoint S S1 := Finset.disjoint_left.mpr fun t ht1 ht2 => by
      rcases Finset.mem_image.mp ht2 with ⟨t0, ht0, heq⟩
      have hu1 : u ∈ D.out (cyc t0) := (mem_inn D).mp (Finset.mem_filter.mp ht0).2
      have h2 : cyc (t0 + 1) ∈ D.inn u := heq ▸ (Finset.mem_filter.mp ht1).2
      have hu2 : u ∈ D.out (cyc (t0 + 1)) := (mem_inn D).mp h2
      exact Finset.disjoint_left.mp (hdisj_consec t0) hu1 hu2
    have hle := Finset.card_le_univ (S ∪ S1)
    rw [Finset.card_union_of_disjoint hdisj, hS1_card, Fintype.card_fin] at hle
    rw [← hScard]; omega
  -- Every external exit `u ∈ O(t) \ C` lies in `F_i`.
  have hC_exit_Fi : ∀ t : Fin ℓ, ∀ u ∈ D.out (cyc t), u ∉ C → u ∈ D.gapSet i := fun t u hu hunC => by
    have hti : cyc t ∈ D.out i := by rw [hO_eq]; exact Finset.mem_image_of_mem cyc (mem_univ t)
    refine (mem_gapSet D).mpr ⟨fun heq => D.oriented i (cyc t) hti (heq ▸ hu), hunC,
      fun hui => qfree_no_triangle hQF le_rfl hti hu hui⟩
  -- Bound 1: `ℓ ≤ d + 3 m + (3 ℓ / 2) e`.
  have hbd1 : (ℓ : ℝ) ≤ d + 3 * m + (3 / 2) * (ℓ : ℝ) * e := by
    have hsum_cov : (ℓ : ℝ) ≤ d + 3 * ∑ t : Fin ℓ, D.outSum x (cyc t) := by
      have h1 : ∑ t : Fin ℓ, (1 : ℝ) ≤ ∑ t : Fin ℓ, (3 * D.outSum x (cyc t) + y (cyc t)) :=
        Finset.sum_le_sum fun t _ => hcov (cyc t)
      have h2 : ∑ t : Fin ℓ, y (cyc t) = d :=
        (Finset.sum_image (fun a _ b _ h => hcyc_inj h)).symm.trans (by rw [← hO_eq])
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        Finset.sum_add_distrib, ← Finset.mul_sum, h2] at h1
      linarith only [h1]
    have hsum_out : ∑ t : Fin ℓ, D.outSum x (cyc t) ≤ m + ((ℓ : ℝ) / 2) * e := by
      have hpt : ∀ t : Fin ℓ, D.outSum x (cyc t) =
          (∑ u ∈ D.out (cyc t) ∩ C, x u) + (∑ u ∈ D.out (cyc t) ∩ D.gapSet i, x u) := fun t => by
        unfold outSum
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
          ((mem_gapSet D).mp (Finset.mem_inter.mp h2).2).2.1 (Finset.mem_inter.mp h1).2)]
        congr 1; ext u; simp only [mem_union, mem_inter]; constructor
        · intro hu; by_cases huC : u ∈ C
          · exact Or.inl ⟨hu, huC⟩
          · exact Or.inr ⟨hu, hC_exit_Fi t u hu huC⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hO_int_C : ∀ t : Fin ℓ, D.out (cyc t) ∩ C = {cyc (t + 1)} := fun t => by
        ext u; simp only [mem_inter, mem_singleton]; constructor
        · rintro ⟨hu1, hu2⟩
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (by rw [← hO_eq]; exact hu2)
          exact congrArg cyc (hC_ind t s hu1)
        · rintro rfl
          exact ⟨hcyc_arc t, by change cyc (t + 1) ∈ D.out i; rw [hO_eq]; exact Finset.mem_image_of_mem cyc (mem_univ (t + 1))⟩
      rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_add_distrib]
      have hpart1 : ∑ t : Fin ℓ, ∑ u ∈ D.out (cyc t) ∩ C, x u = m := by
        simp_rw [hO_int_C, Finset.sum_singleton]
        calc ∑ t : Fin ℓ, x (cyc (t + 1)) = ∑ t : Fin ℓ, x (cyc t) :=
              Fintype.sum_equiv (Equiv.addRight (1 : Fin ℓ)) _ _ fun _ => rfl
          _ = m := (Finset.sum_image (fun a _ b _ h => hcyc_inj h)).symm.trans (by rw [← hO_eq])
      have hpart2 : ∑ t : Fin ℓ, ∑ u ∈ D.out (cyc t) ∩ D.gapSet i, x u ≤ ((ℓ : ℝ) / 2) * e := by
        rw [he_eq, Finset.mul_sum]
        calc ∑ t : Fin ℓ, ∑ u ∈ D.out (cyc t) ∩ D.gapSet i, x u
            = ∑ t : Fin ℓ, ∑ u ∈ D.gapSet i, if u ∈ D.out (cyc t) then x u else 0 :=
              Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_filter]; congr 1; ext u; simp [and_comm]
          _ = ∑ u ∈ D.gapSet i, ∑ t : Fin ℓ, if u ∈ D.out (cyc t) then x u else 0 := Finset.sum_comm
          _ = ∑ u ∈ D.gapSet i, ((D.inn u ∩ C).card : ℝ) * x u := Finset.sum_congr rfl fun u _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; congr 1
              refine Finset.card_bij (fun t _ => cyc t)
                (fun t ht => Finset.mem_inter.mpr ⟨(mem_inn D).mpr (Finset.mem_filter.mp ht).2,
                  by change cyc t ∈ D.out i; rw [hO_eq]; exact Finset.mem_image_of_mem cyc (mem_univ t)⟩)
                (fun _ _ _ _ h => hcyc_inj h)
                (fun v hv => by
                  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (by rw [← hO_eq]; exact (Finset.mem_inter.mp hv).2)
                  exact ⟨t, Finset.mem_filter.mpr ⟨mem_univ t, (mem_inn D).mp (Finset.mem_inter.mp hv).1⟩, rfl⟩)
          _ ≤ ∑ u ∈ D.gapSet i, ((ℓ : ℝ) / 2) * x u := Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_right (by
                have h2 : (2 : ℝ) * ((D.inn u ∩ C).card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hC_indep_bd u
                linarith only [h2]) (hx_nn u)
      linarith only [hpart1, hpart2]
    linarith only [hsum_cov, hsum_out]
  -- Bound 2: `ℓ ≤ 4 d + 3 ℓ c + 3 ∑_{j ∈ F_i} |O_j ∩ C| * y_j`.
  have hbd2 : (ℓ : ℝ) ≤ 4 * d + 3 * (ℓ : ℝ) * c +
      3 * ∑ j ∈ D.gapSet i, ((D.out j ∩ C).card : ℝ) * y j := by
    have hO_sub_F : ∀ t : Fin ℓ, D.out (cyc (t + 1)) ⊆ D.gapSet (cyc t) := fun t u hu =>
      (mem_gapSet D).mpr
        ⟨fun heq => D.oriented (cyc t) (cyc (t + 1)) (hcyc_arc t) (heq ▸ hu),
         fun h1 => Finset.disjoint_left.mp (hdisj_consec t) h1 hu,
         fun h2 => qfree_no_triangle hQF le_rfl (hcyc_arc t) hu h2⟩
    have hstep : ∀ t : Fin ℓ, 1 ≤ 3 * D.inSum y (cyc t) + y (cyc (t + 1)) := fun t => by
      have h1 := hcov (cyc (t + 1))
      have h2 : D.outSum x (cyc (t + 1)) ≤ D.inSum y (cyc t) := by
        calc D.outSum x (cyc (t + 1))
            ≤ D.gapSum x (cyc t) := Finset.sum_le_sum_of_subset_of_nonneg (hO_sub_F t) fun _ _ _ => hx_nn _
          _ = D.inSum y (cyc t) := hstat (cyc t)
      have h2' : 3 * D.outSum x (cyc (t + 1)) ≤ 3 * D.inSum y (cyc t) := by linarith only [h2]
      linarith only [h1, h2']
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ univ) => hstep t
    have hsum_y1 : ∑ t : Fin ℓ, y (cyc (t + 1)) = d :=
      (Fintype.sum_equiv (Equiv.addRight (1 : Fin ℓ)) _ _ fun _ => rfl).trans
        ((Finset.sum_image (fun a _ b _ h => hcyc_inj h)).symm.trans (by rw [← hO_eq]))
    have hsum_in : ∑ t : Fin ℓ, D.inSum y (cyc t) ≤
        d + (ℓ : ℝ) * c + ∑ j ∈ D.gapSet i, ((D.out j ∩ C).card : ℝ) * y j := by
      have hpt : ∀ t : Fin ℓ, D.inSum y (cyc t) =
          (∑ j ∈ D.inn (cyc t) ∩ C, y j) + y i + (∑ j ∈ D.inn (cyc t) ∩ D.gapSet i, y j) := fun t => by
        unfold inSum
        have hi_in : i ∈ D.inn (cyc t) := (mem_inn D).mpr (by rw [hO_eq]; exact Finset.mem_image_of_mem cyc (mem_univ t))
        have hsp : D.inn (cyc t) = (D.inn (cyc t) ∩ C) ∪ ({i} ∪ (D.inn (cyc t) ∩ D.gapSet i)) := by
          ext j; simp only [mem_union, mem_inter, mem_singleton]; constructor
          · intro hj
            by_cases h1 : j = i
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : j ∈ C
              · exact Or.inl ⟨hj, h2⟩
              · refine Or.inr (Or.inr ⟨hj, (mem_gapSet D).mpr ⟨h1, h2, fun hji => ?_⟩⟩)
                have hjt : cyc t ∈ D.out j := (mem_inn D).mp hj
                exact hI_no_C j ((mem_inn D).mpr hji) t hjt
          · rintro (⟨hj, _⟩ | rfl | ⟨hj, _⟩) <;> assumption
        have hd1 : Disjoint ({i} : Finset V) (D.inn (cyc t) ∩ D.gapSet i) := by simp [D.gapSet_irrefl i]
        have hd2 : Disjoint (D.inn (cyc t) ∩ C) ({i} ∪ (D.inn (cyc t) ∩ D.gapSet i)) :=
          Finset.disjoint_left.mpr fun j h1 h2 => by
            simp only [mem_union, mem_singleton, mem_inter] at h1 h2
            rcases h2 with rfl | ⟨_, h2⟩
            · exact D.loopless j h1.2
            · exact ((mem_gapSet D).mp h2).2.1 h1.2
        conv_lhs => rw [hsp]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, ← add_assoc]
      rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hmid : ∑ _t : Fin ℓ, y i = (ℓ : ℝ) * c := by simp [c]
      have hlast : ∑ t : Fin ℓ, ∑ j ∈ D.inn (cyc t) ∩ D.gapSet i, y j =
          ∑ j ∈ D.gapSet i, ((D.out j ∩ C).card : ℝ) * y j := by
        calc ∑ t : Fin ℓ, ∑ j ∈ D.inn (cyc t) ∩ D.gapSet i, y j
            = ∑ t : Fin ℓ, ∑ j ∈ D.gapSet i, if cyc t ∈ D.out j then y j else 0 :=
              Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp [mem_inn, and_comm]
          _ = ∑ j ∈ D.gapSet i, ∑ t : Fin ℓ, if cyc t ∈ D.out j then y j else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; congr 1
              refine Finset.card_bij (fun t _ => cyc t)
                (fun t ht => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).2,
                  by change cyc t ∈ D.out i; rw [hO_eq]; exact Finset.mem_image_of_mem cyc (mem_univ t)⟩)
                (fun _ _ _ _ h => hcyc_inj h)
                (fun v hv => by
                  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (by rw [← hO_eq]; exact (Finset.mem_inter.mp hv).2)
                  exact ⟨t, Finset.mem_filter.mpr ⟨mem_univ t, (Finset.mem_inter.mp hv).1⟩, rfl⟩)
      have hfirst : ∑ t : Fin ℓ, ∑ j ∈ D.inn (cyc t) ∩ C, y j ≤ d := by
        have hI_int_C : ∀ t : Fin ℓ, D.inn (cyc t) ∩ C = {cyc (t - 1)} := fun t => by
          ext u; simp only [mem_inter, mem_inn, mem_singleton]; constructor
          · rintro ⟨hu1, hu2⟩
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (by rw [← hO_eq]; exact hu2)
            have hs : t = s + 1 := hC_ind s t hu1
            exact congrArg cyc (by rw [hs]; abel)
          · rintro rfl
            exact ⟨by simpa using hcyc_arc (t - 1),
              by change cyc (t - 1) ∈ D.out i; rw [hO_eq]; exact Finset.mem_image_of_mem cyc (mem_univ (t - 1))⟩
        simp_rw [hI_int_C, Finset.sum_singleton]
        exact (calc ∑ t : Fin ℓ, y (cyc (t - 1)) = ∑ t : Fin ℓ, y (cyc t) :=
              Fintype.sum_equiv (Equiv.subRight (1 : Fin ℓ)) _ _ fun _ => rfl
          _ = d := (Finset.sum_image (fun a _ b _ h => hcyc_inj h)).symm.trans (by rw [← hO_eq])).le
      linarith only [hfirst, hmid, hlast]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum_y1] at hsum
    linarith only [hsum, hsum_in]
  -- Partition `Y = c + d + e + ∑_{j ∈ F_i} y_j ≥ 1`!
  have hY_eq : ∑ u : V, y u = c + d + e + ∑ j ∈ D.gapSet i, y j := by
    have := D.partition_sum y i; unfold outSum inSum gapSum at this; linarith only [this]
  have hcomb : (ℓ : ℝ) ≤ (ℓ : ℝ) * (c + d + e + ∑ j ∈ D.gapSet i, y j) := by
    have hmul : 2 * m ≤ 2 * ∑ j ∈ D.inn r, y j := by linarith only [hm_le_yIr]
    have hsum_F : ∑ j ∈ D.gapSet i, ((D.out j ∩ C).card : ℝ) * y j + 2 * ∑ j ∈ D.inn r, y j ≤
        (ℓ : ℝ) * ∑ j ∈ D.gapSet i, y j := by
      have hsp : ∑ j ∈ D.inn r, y j = ∑ j ∈ D.gapSet i, if j ∈ D.inn r then y j else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext j; simp only [mem_filter]
        exact ⟨fun h => ⟨hIr_sub_Fi h, h⟩, fun h => h.2⟩
      rw [hsp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ D.inn r
      · rw [ite_eq_left hj]
        have hcap : ((D.out j ∩ C).card : ℝ) + 2 ≤ (ℓ : ℝ) := by
          have hc := hdeg_cap j hj
          have hc' : (D.out j ∩ C).card + 2 ≤ ℓ := by
            change (D.out j ∩ D.out i).card + 2 ≤ ℓ; omega
          exact_mod_cast hc'
        nlinarith only [hcap, hy_nn j]
      · rw [ite_eq_right hj, mul_zero, add_zero]
        have hle : ((D.out j ∩ C).card : ℝ) ≤ (ℓ : ℝ) := by
          rw [← hC_card]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        exact mul_le_mul_of_nonneg_right hle (hy_nn j)
    have hd_nn : 0 ≤ d := Finset.sum_nonneg fun _ _ => hy_nn _
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
    nlinarith only [hbd1, hbd2, hmul, hsum_F, hd_nn, hℓ2]
  rw [← hY_eq] at hcomb
  nlinarith only [hcomb, hY_lt, hℓ_pos]

/-! ### 4. Turn 23 Theorem 4 (`§3 (5)–(6)`): Uncapped Euclidean-Ball Obstruction -/

/-- **Turn 23 Theorem 4 (`dag_turn23_trackA.md`, eqs. `(5)–(6)`):**
At ANY strict violation of `V_D(x; b) ≥ b²` (`x ≥ 0, ∑ x = 1, b ≥ 0, ρ = ∑ x²`),
`q * G < h * (1 - ρ)` and EVERY probability `u ≥ 0` with `∑ u² ≤ ρ` satisfies
`uᵀ (A x) > √(G * (1 - ρ) / (q * h)) ≥ G / h` (no stationarity or coordinate cap needed!). -/
theorem ball_obstruction_threshold {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x : V → ℝ} {b : ℝ} (hx : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : V, x i = 1) (hb : 0 ≤ b)
    (hviol : thresholdV q D x b < b ^ 2) :
    let h : ℝ := (q : ℝ) - 2
    let G : ℝ := D.gapQuad x
    let ρ : ℝ := ∑ i : V, (x i) ^ 2
    (q : ℝ) * G < h * (1 - ρ) ∧
    (∀ u : V → ℝ, (∀ i, 0 ≤ u i) → (∑ i : V, u i = 1) → (∑ i : V, (u i) ^ 2 ≤ ρ) →
      Real.sqrt (G * (1 - ρ) / ((q : ℝ) * h)) < ∑ i : V, u i * D.outSum x i) ∧
    G / h ≤ Real.sqrt (G * (1 - ρ) / ((q : ℝ) * h)) := by
  intro h G ρ
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hh_pos : 0 < h := by linarith
  have hqh_pos : 0 < (q : ℝ) * h := mul_pos hq_pos hh_pos
  have hG_nn : 0 ≤ G := D.gapQuad_nonneg hx
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ_le1 : ρ ≤ 1 := by
    calc ρ = ∑ i : V, x i * x i := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ i : V, x i * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by
            have := Finset.single_le_sum (f := x) (fun j _ => hx j) (mem_univ i)
            linarith only [this, hx_sum]) (hx i)
      _ = 1 := by simp [hx_sum]
  let v (i : V) : ℝ := max 0 (b - (q : ℝ) * D.outSum x i) / (q : ℝ)
  have hv_nn : ∀ i, 0 ≤ v i := fun i => div_nonneg (le_max_left _ _) hq_pos.le
  have hv_sq_lt : (∑ i : V, (v i) ^ 2) + G / ((q : ℝ) * h) < (b / (q : ℝ)) ^ 2 := by
    unfold thresholdV at hviol
    have hm := mul_lt_mul_of_pos_right hviol (inv_pos.mpr (sq_pos_of_pos hq_pos))
    have hl : ((∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) + ((q : ℝ) / h) * G) *
        ((q : ℝ) ^ 2)⁻¹ = (∑ i : V, (v i) ^ 2) + G / ((q : ℝ) * h) := by
      have hv_eq : ∑ i : V, (v i) ^ 2 =
          (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) / (q : ℝ) ^ 2 := by
        dsimp only [v]; simp_rw [div_pow, ← Finset.sum_div]
      rw [hv_eq]; field_simp [hq_pos.ne', hh_pos.ne']
    have hr : b ^ 2 * ((q : ℝ) ^ 2)⁻¹ = (b / (q : ℝ)) ^ 2 := by field_simp [hq_pos.ne']
    linarith only [hm, hl, hr]
  -- Key Cauchy–Schwarz inequality `(6)` for ANY probability `u` with `uᵀ (A x) ≤ √(G(1 - ‖u‖²)/(qh))`:
  have h6_imp : ∀ u : V → ℝ, (∀ i, 0 ≤ u i) → (∑ i : V, u i = 1) →
      (∑ i : V, u i * D.outSum x i) ^ 2 ≤ (G / ((q : ℝ) * h)) * (1 - ∑ i : V, (u i) ^ 2) → False := by
    intro u hu hu_sum h6
    set nu2 : ℝ := ∑ i : V, (u i) ^ 2
    have hnu2_nn : 0 ≤ nu2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnu2_le1 : nu2 ≤ 1 := by
      calc nu2 = ∑ i : V, u i * u i := Finset.sum_congr rfl fun _ _ => sq _
        _ ≤ ∑ i : V, u i * 1 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by
              have := Finset.single_le_sum (f := u) (fun j _ => hu j) (mem_univ i)
              linarith only [this, hu_sum]) (hu i)
        _ = 1 := by simp [hu_sum]
    have hb_le : b / (q : ℝ) ≤ (∑ i : V, u i * D.outSum x i) + ∑ i : V, u i * v i := by
      have h1 : (∑ i : V, u i * (b / (q : ℝ))) = b / (q : ℝ) := by rw [← Finset.sum_mul, hu_sum, one_mul]
      calc b / (q : ℝ) = ∑ i : V, u i * (b / (q : ℝ)) := h1.symm
        _ ≤ ∑ i : V, u i * (D.outSum x i + v i) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by
              dsimp only [v]
              have hm := le_max_right 0 (b - (q : ℝ) * D.outSum x i)
              rw [div_le_iff₀' hq_pos]
              have : (q : ℝ) * (D.outSum x i + max 0 (b - (q : ℝ) * D.outSum x i) / (q : ℝ)) =
                  (q : ℝ) * D.outSum x i + max 0 (b - (q : ℝ) * D.outSum x i) := by
                rw [mul_add, mul_div_cancel₀ _ hq_pos.ne']
              linarith only [this, hm]) (hu i)
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib]
    have hcs_uv : ∑ i : V, u i * v i ≤ Real.sqrt nu2 * Real.sqrt (∑ i : V, (v i) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ u v
      have hr : (Real.sqrt nu2 * Real.sqrt (∑ i : V, (v i) ^ 2)) ^ 2 = nu2 * ∑ i : V, (v i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnu2_nn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hprod_nn : 0 ≤ Real.sqrt nu2 * Real.sqrt (∑ i : V, (v i) ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg nu2) (Real.sqrt_nonneg _)
      have hsum_nn : 0 ≤ ∑ i : V, u i * v i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hv_nn i)
      nlinarith only [h1, hr, hsum_nn, hprod_nn]
    have hua_le : ∑ i : V, u i * D.outSum x i ≤ Real.sqrt (1 - nu2) * Real.sqrt (G / ((q : ℝ) * h)) := by
      have hr : (Real.sqrt (1 - nu2) * Real.sqrt (G / ((q : ℝ) * h))) ^ 2 =
          (G / ((q : ℝ) * h)) * (1 - nu2) := by
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hnu2_le1), Real.sq_sqrt (div_nonneg hG_nn hqh_pos.le)]; ring
      have hnn_r : 0 ≤ Real.sqrt (1 - nu2) * Real.sqrt (G / ((q : ℝ) * h)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hnn_l : 0 ≤ ∑ i : V, u i * D.outSum x i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (Finset.sum_nonneg fun _ _ => hx _)
      nlinarith only [h6, hr, hnn_l, hnn_r]
    have hcs2 := cs_two_term hnu2_nn (sub_nonneg.mpr hnu2_le1)
      (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (v i)) (div_nonneg hG_nn hqh_pos.le)
    rw [show nu2 + (1 - nu2) = 1 by ring, Real.sqrt_one, one_mul] at hcs2
    have hle_final : b / (q : ℝ) ≤ Real.sqrt ((∑ i : V, (v i) ^ 2) + G / ((q : ℝ) * h)) := by
      linarith only [hb_le, hcs_uv, hua_le, hcs2]
    have hsq := Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (v i))
      (div_nonneg hG_nn hqh_pos.le))
    nlinarith only [hle_final, div_nonneg hb hq_pos.le, hsq, hv_sq_lt]
  -- Part 1: `q * G < h * (1 - ρ)` by testing `u = x`.
  have hqG_lt : (q : ℝ) * G < h * (1 - ρ) := by
    by_contra hge; push Not at hge
    apply h6_imp x hx hx_sum
    have hxAx : ∑ i : V, x i * D.outSum x i = (1 - ρ - G) / 2 := by
      have hgq := D.gapQuad_eq_sq_sub x; rw [hx_sum] at hgq; dsimp only [G, ρ] at *; linarith only [hgq]
    rw [hxAx]
    have h1 : (1 - ρ - G) / 2 ≤ (1 - ρ) / (q : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hq_pos]; dsimp only [h] at hge; linarith only [hge]
    have h2 : ((1 - ρ) / (q : ℝ)) ^ 2 ≤ (G / ((q : ℝ) * h)) * (1 - ρ) := by
      have hfac : (G / ((q : ℝ) * h)) * (1 - ρ) - ((1 - ρ) / (q : ℝ)) ^ 2 =
          (1 - ρ) * ((q : ℝ) * G - h * (1 - ρ)) / ((q : ℝ) ^ 2 * h) := by
        field_simp [hq_pos.ne', hh_pos.ne']
      have hpos : 0 ≤ (1 - ρ) * ((q : ℝ) * G - h * (1 - ρ)) / ((q : ℝ) ^ 2 * h) :=
        div_nonneg (mul_nonneg (by linarith only [hρ_le1]) (by linarith only [hge]))
          (mul_pos (sq_pos_of_pos hq_pos) hh_pos).le
      linarith only [hfac, hpos]
    have hxAx_nn : 0 ≤ (1 - ρ - G) / 2 := by
      rw [← hxAx]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Finset.sum_nonneg fun _ _ => hx _)
    exact le_trans (pow_le_pow_left₀ hxAx_nn h1 2) h2
  -- Part 2: every probability `u` with `∑ u² ≤ ρ` has `uᵀ (Ax) > √(G(1 - ρ)/(qh))`.
  have hpart2 : ∀ u : V → ℝ, (∀ i, 0 ≤ u i) → (∑ i : V, u i = 1) → (∑ i : V, (u i) ^ 2 ≤ ρ) →
      Real.sqrt (G * (1 - ρ) / ((q : ℝ) * h)) < ∑ i : V, u i * D.outSum x i := by
    intro u hu hu_sum hu_norm
    by_contra hle; push Not at hle
    apply h6_imp u hu hu_sum
    have hsq1 : (∑ i : V, u i * D.outSum x i) ^ 2 ≤ G * (1 - ρ) / ((q : ℝ) * h) := by
      have hr := Real.sq_sqrt (div_nonneg (mul_nonneg hG_nn (sub_nonneg.mpr hρ_le1)) hqh_pos.le)
      have hnn : 0 ≤ ∑ i : V, u i * D.outSum x i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (Finset.sum_nonneg fun _ _ => hx _)
      nlinarith only [hle, hr, hnn]
    have hsq2 : G * (1 - ρ) / ((q : ℝ) * h) ≤ (G / ((q : ℝ) * h)) * (1 - ∑ i : V, (u i) ^ 2) := by
      rw [show G * (1 - ρ) / ((q : ℝ) * h) = (G / ((q : ℝ) * h)) * (1 - ρ) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hu_norm]) (div_nonneg hG_nn hqh_pos.le)
    exact le_trans hsq1 hsq2
  -- Part 3: `G / h ≤ √(G(1 - ρ)/(qh))`.
  have hpart3 : G / h ≤ Real.sqrt (G * (1 - ρ) / ((q : ℝ) * h)) := by
    have hsq : (G / h) ^ 2 ≤ G * (1 - ρ) / ((q : ℝ) * h) := by
      have hfac : G * (1 - ρ) / ((q : ℝ) * h) - (G / h) ^ 2 =
          G * (h * (1 - ρ) - (q : ℝ) * G) / ((q : ℝ) * h ^ 2) := by
        field_simp [hq_pos.ne', hh_pos.ne']
      have hnn : 0 ≤ G * (h * (1 - ρ) - (q : ℝ) * G) / ((q : ℝ) * h ^ 2) :=
        div_nonneg (mul_nonneg hG_nn (by linarith only [hqG_lt]))
          (mul_pos hq_pos (sq_pos_of_pos hh_pos)).le
      linarith only [hfac, hnn]
    have hr := Real.sq_sqrt (div_nonneg (mul_nonneg hG_nn (sub_nonneg.mpr hρ_le1)) hqh_pos.le)
    have hnn_r : 0 ≤ Real.sqrt (G * (1 - ρ) / ((q : ℝ) * h)) := Real.sqrt_nonneg _
    nlinarith only [hsq, hr, div_nonneg hG_nn hh_pos.le, hnn_r]
  exact ⟨hqG_lt, hpart2, hpart3⟩

/-! ### 5. Turn 23 Theorems 5 & 6 (`§4 (11)–(16)`): Mod-`d` Arithmetic, Strict Complementarity & Reversal -/

/-- **Turn 23 Theorem 5 (`dag_turn23_trackA.md`, eq. `(13)`):**
For `q ≥ 3`, `h = q - 2`, `g = gcd(q, h)`, `d = q / g`, `h' = h / g`:
1. `1 < d` and `Nat.Coprime h' d`;
2. `det(I + q A) ≡ 1 (mod d)` in `ℤ`, hence `det(B) ≠ 0` over `ℚ`;
3. For EVERY subset `S ⊆ Fin n`, the cleared-denominator principal minor of `h' • T_B` on `S`
   is congruent to `(h' : ZMod d)^|S|` (a unit mod `d`!), hence `det(T_B[S, S]) ≠ 0` over `ℚ`! -/
theorem covering_kkt_strict_complementarity_mod_d {n q : ℕ} (hq : 3 ≤ q)
    (A : Matrix (Fin n) (Fin n) ℤ) (hdiag : ∀ i, A i i = 0)
    (hsym : ∀ i j, A i j = 0 ∨ A j i = 0) (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    let h : ℕ := q - 2
    let g : ℕ := Nat.gcd q h
    let d : ℕ := q / g
    let h' : ℕ := h / g
    let B : Matrix (Fin n) (Fin n) ℤ := 1 + (q : ℤ) • A
    let F : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if i = j then 0 else 1 - A i j - A j i
    let Lnum : Matrix (Fin n) (Fin n) ℤ := (h' : ℤ) • 1 + (d : ℤ) • F
    let Tnum : Matrix (Fin n) (Fin n) ℤ := B.adjugateᵀ * Lnum * B.adjugate
    1 < d ∧ Nat.Coprime h' d ∧
    ((B.det : ZMod d) = 1) ∧ B.det ≠ 0 ∧
    (∀ S : Finset (Fin n),
      ((Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)).det : ZMod d) =
        ((h' : ZMod d)) ^ S.card ∧
      (Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≠ 0) := by
  intro h g d h' B F Lnum Tnum
  let _ := hdiag; let _ := hsym; let _ := h01
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left h (by omega)
  have hd_dvd_q : d ∣ q := ⟨g, by
    dsimp only [d, g]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q h)).symm.trans (by ring)⟩
  have hgt1 : 1 < d := by
    by_contra hle; push Not at hle
    have hq_eq_g : q = g := by
      have := Nat.div_mul_cancel (Nat.gcd_dvd_left q h)
      have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q h)) hg_pos
      have hd1 : d = 1 := by omega
      dsimp only [d] at hd1; rw [hd1, one_mul] at this; exact this.symm
    have hq_dvd_h : q ∣ h := by rw [hq_eq_g]; exact Nat.gcd_dvd_right q h
    have : q ≤ h := Nat.le_of_dvd (by omega) hq_dvd_h
    omega
  have hcop : Nat.Coprime h' d := by
    have hg_pos' : 0 < Nat.gcd h q := by rwa [Nat.gcd_comm]
    have := Nat.coprime_div_gcd_div_gcd hg_pos' (m := h) (n := q)
    simpa only [h', d, Nat.gcd_comm h q] using this
  have hq_zero : (q : ZMod d) = 0 := by
    rcases hd_dvd_q with ⟨k, hk⟩; push_cast [hk]; simp
  have hd_zero : (d : ZMod d) = 0 := ZMod.natCast_self d
  let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
  have hB_mod : B.map φ = 1 := by
    ext i j
    simp only [Matrix.map_apply, B, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul]
    have hqz : φ (q : ℤ) = 0 := by change ((q : ℤ) : ZMod d) = 0; exact_mod_cast hq_zero
    rw [hqz, zero_mul, add_zero]
    split_ifs <;> simp
  have hdetB_mod : (B.det : ZMod d) = 1 := by
    change φ B.det = 1
    rw [RingHom.map_det φ B, show φ.mapMatrix B = B.map φ from rfl, hB_mod, Matrix.det_one]
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨hgt1⟩
  have hdetB_ne : B.det ≠ 0 := fun h0 => by
    have h01_eq : (0 : ZMod d) = 1 := by rw [← hdetB_mod, h0]; simp
    exact absurd (congrArg ZMod.val h01_eq) (by simp [ZMod.val_one])
  have hadj_mod : B.adjugate.map φ = 1 := by
    have := RingHom.map_adjugate φ B
    change B.adjugate.map φ = (B.map φ).adjugate at this
    rw [this, hB_mod, Matrix.adjugate_one]
  have hL_mod : Lnum.map φ = (h' : ZMod d) • (1 : Matrix (Fin n) (Fin n) (ZMod d)) := by
    ext i j
    simp only [Matrix.map_apply, Lnum, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      map_add, map_mul]
    have hdz : φ (d : ℤ) = 0 := by change ((d : ℤ) : ZMod d) = 0; exact_mod_cast hd_zero
    rw [hdz, zero_mul, add_zero]
    split_ifs <;> simp
  have hT_mod : Tnum.map φ = (h' : ZMod d) • (1 : Matrix (Fin n) (Fin n) (ZMod d)) := by
    dsimp only [Tnum]
    have h1 : (B.adjugateᵀ * Lnum * B.adjugate).map φ =
        (B.adjugate.map φ)ᵀ * (Lnum.map φ) * (B.adjugate.map φ) := by
      simp [Matrix.map_mul, Matrix.transpose_map]
    rw [h1, hadj_mod, hL_mod, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hminor : ∀ S : Finset (Fin n),
      ((Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)).det : ZMod d) =
        ((h' : ZMod d)) ^ S.card ∧
      (Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≠ 0 := by
    intro S
    have hsub_mod : (Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)).map φ =
        (h' : ZMod d) • (1 : Matrix S S (ZMod d)) := by
      ext i j
      have hij := congrFun (congrFun hT_mod i.1) j.1
      simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Subtype.ext_iff] at hij ⊢
      exact hij
    have hdet_eq : ((Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)).det : ZMod d) =
        ((h' : ZMod d)) ^ S.card := by
      change φ (Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)).det = _
      let MS : Matrix S S ℤ := Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)
      change φ MS.det = _
      rw [RingHom.map_det φ MS, show φ.mapMatrix MS = MS.map φ from rfl, hsub_mod,
          Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_coe]
    have hunit : IsUnit ((h' : ZMod d)) := (ZMod.isUnit_iff_coprime h' d).mpr hcop
    have hpow_ne : ((h' : ZMod d)) ^ S.card ≠ 0 := (hunit.pow S.card).ne_zero
    have hne : (Tnum.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≠ 0 := fun h0 => by
      have : (0 : ZMod d) = ((h' : ZMod d)) ^ S.card := by rw [← hdet_eq, h0]; simp
      exact hpow_ne this.symm
    exact ⟨hdet_eq, hne⟩
  exact ⟨hgt1, hcop, hdetB_mod, hdetB_ne, hminor⟩

/-- **Turn 23 Theorem 6 (`dag_turn23_trackA.md`, eqs. `(14)–(16)`):**
Exact unclipped reversal identities at any covering KKT point (`s = Bz - 1, Lz = Bᵀ μ, m = ∑ μ`). -/
theorem covering_reversal_identities {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {z μ s : V → ℝ}
    (hs_eq : ∀ i, s i = z i + (q : ℝ) * D.outSum z i - 1)
    (hkkt : ∀ i, z i + ((q : ℝ) / ((q : ℝ) - 2)) * D.gapSum z i = μ i + (q : ℝ) * D.inSum μ i)
    (hcomp : ∀ i, μ i * s i = 0) :
    let h : ℝ := (q : ℝ) - 2
    let Z : ℝ := ∑ i : V, z i
    let m : ℝ := ∑ i : V, μ i
    let a : V → ℝ := fun i => z i + h * μ i
    let B0 : ℝ := (q : ℝ) * Z - 1
    let Drev : OrientedDigraph V :=
      ⟨D.inn, fun i h' => D.loopless i (by simpa using h'),
        fun i j h1 h2 => D.oriented j i (by simpa using h1) (by simpa using h2)⟩
    (∀ i, a i + (q : ℝ) * D.inSum a i = B0 - s i) ∧
    (∀ i, a i + ((q : ℝ) / h) * D.gapSum a i = (q : ℝ) * m - (μ i + (q : ℝ) * D.outSum μ i)) ∧
    B0 ^ 2 = 1 + (q : ℝ) * h * m + 2 * (q : ℝ) * (∑ i : V, z i * s i) ∧
    Drev.coveringQ q a = m * (1 + (q : ℝ) * h * m) ∧
    Drev.coveringQ q a - m * B0 ^ 2 = -2 * (q : ℝ) * m * (∑ i : V, z i * s i) ∧
    (∀ r : V → ℝ, (∀ i, s i ≤ r i + (q : ℝ) * D.inSum r i) →
      Drev.coveringQ q (fun i => a i + r i) - m * B0 ^ 2 =
        Drev.coveringQ q r +
          2 * (∑ i : V, r i * ((q : ℝ) * m - (μ i + (q : ℝ) * D.outSum μ i))) -
          2 * (q : ℝ) * m * (∑ i : V, z i * s i)) := by
  intro h Z m a B0 Drev
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by linarith
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hgap_rev : ∀ i, Drev.gapSet i = D.gapSet i := fun i => by
    ext j; simp only [mem_gapSet, mem_inn, Drev]; tauto
  have hgap_rev_sum : ∀ f : V → ℝ, ∀ i, Drev.gapSum f i = D.gapSum f i := fun f i => by
    unfold gapSum; rw [hgap_rev i]
  have hgap_rev_quad : ∀ f : V → ℝ, Drev.gapQuad f = D.gapQuad f := fun f => by
    unfold gapQuad; exact Finset.sum_congr rfl fun i _ => by rw [hgap_rev_sum f i]
  have hQ_rev : ∀ f : V → ℝ, Drev.coveringQ q f = D.coveringQ q f := fun f => by
    unfold coveringQ; rw [hgap_rev_quad f]
  have hBta : ∀ i, a i + (q : ℝ) * D.inSum a i = B0 - s i := fun i => by
    have hin : D.inSum a i = D.inSum z i + h * D.inSum μ i := by
      unfold inSum; dsimp only [a]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul_k := congrArg (h * ·) (hkkt i)
    have hks : h * z i + (q : ℝ) * D.gapSum z i = h * μ i + (q : ℝ) * h * D.inSum μ i := by
      have : h * (z i + (q : ℝ) / h * D.gapSum z i) = h * z i + (q : ℝ) * D.gapSum z i := by
        field_simp [hh_ne]
      linarith only [hmul_k, this]
    have hpart := congrArg ((q : ℝ) * ·) (D.partition_sum z i)
    have hs := hs_eq i
    rw [hin]; dsimp only [a, B0, h, Z] at *; linarith only [hks, hpart, hs]
  have hLa : ∀ i, a i + ((q : ℝ) / h) * D.gapSum a i =
      (q : ℝ) * m - (μ i + (q : ℝ) * D.outSum μ i) := fun i => by
    have hg : D.gapSum a i = D.gapSum z i + h * D.gapSum μ i := by
      unfold gapSum; dsimp only [a]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiv : ((q : ℝ) / h) * D.gapSum a i = ((q : ℝ) / h) * D.gapSum z i + (q : ℝ) * D.gapSum μ i := by
      rw [hg]; field_simp [hh_ne]
    have hpart := congrArg ((q : ℝ) * ·) (D.partition_sum μ i)
    rw [hdiv]; dsimp only [a, h, m] at *; linarith only [hkkt i, hpart]
  have hm_eq_Q : m = D.coveringQ q z := by
    have h1 : ∑ i : V, z i * (z i + ((q : ℝ) / h) * D.gapSum z i) = D.coveringQ q z := by
      unfold coveringQ gapQuad
      rw [Finset.sum_congr rfl fun i _ => show z i * (z i + (q : ℝ) / h * D.gapSum z i) =
          (z i) ^ 2 + ((q : ℝ) / h) * (z i * D.gapSum z i) by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : V, z i * (μ i + (q : ℝ) * D.inSum μ i) = m + ∑ i : V, μ i * s i := by
      have hcomm : ∑ i : V, z i * D.inSum μ i = ∑ i : V, μ i * D.outSum z i := (D.sum_out_eq_sum_in μ z).symm
      rw [Finset.sum_congr rfl fun i _ => show z i * (μ i + (q : ℝ) * D.inSum μ i) =
          μ i * z i + (q : ℝ) * (z i * D.inSum μ i) by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hcomm]
      have hrew : ∑ i : V, μ i * z i + (q : ℝ) * ∑ i : V, μ i * D.outSum z i =
          ∑ i : V, μ i * (z i + (q : ℝ) * D.outSum z i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]; dsimp only [m]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -μ i * hs_eq i
    have heq := Finset.sum_congr rfl fun i (_ : i ∈ univ) => congrArg (z i * ·) (hkkt i)
    rw [h1, h2] at heq
    have hc0 : ∑ i : V, μ i * s i = 0 := Finset.sum_eq_zero fun i _ => hcomp i
    linarith only [heq, hc0]
  have hB0_sq : B0 ^ 2 = 1 + (q : ℝ) * h * m + 2 * (q : ℝ) * ∑ i : V, z i * s i := by
    have hQid := coveringQ_eq_sq_sub hq D z
    have hzs : ∑ i : V, z i * (z i + (q : ℝ) * D.outSum z i) = Z + ∑ i : V, z i * s i := by
      dsimp only [Z]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -z i * hs_eq i
    rw [← hm_eq_Q, hzs] at hQid
    have hfac : B0 ^ 2 - 1 = (q : ℝ) * ((q : ℝ) * Z ^ 2 - 2 * Z) := by dsimp only [B0]; ring
    change h * m = (q : ℝ) * Z ^ 2 - 2 * (Z + ∑ i : V, z i * s i) at hQid
    linear_combination hfac - (q : ℝ) * hQid
  have hQa : Drev.coveringQ q a = m * (1 + (q : ℝ) * h * m) := by
    rw [hQ_rev]
    have h1 : D.coveringQ q a = ∑ i : V, a i * (a i + ((q : ℝ) / h) * D.gapSum a i) := by
      unfold coveringQ gapQuad
      rw [Finset.sum_congr rfl fun i _ => show a i * (a i + (q : ℝ) / h * D.gapSum a i) =
          (a i) ^ 2 + ((q : ℝ) / h) * (a i * D.gapSum a i) by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 := Finset.sum_congr rfl fun i (_ : i ∈ univ) => congrArg (a i * ·) (hLa i)
    have hsum_a : ∑ i : V, a i = Z + h * m := by
      dsimp only [a, Z, m]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpair : ∑ i : V, a i * (μ i + (q : ℝ) * D.outSum μ i) = B0 * m := by
      have hcomm : ∑ i : V, a i * D.outSum μ i = ∑ i : V, μ i * D.inSum a i := D.sum_out_eq_sum_in a μ
      rw [Finset.sum_congr rfl fun i _ => show a i * (μ i + (q : ℝ) * D.outSum μ i) =
          μ i * a i + (q : ℝ) * (a i * D.outSum μ i) by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hcomm]
      calc ∑ i : V, μ i * a i + (q : ℝ) * ∑ i : V, μ i * D.inSum a i
          = ∑ i : V, μ i * (a i + (q : ℝ) * D.inSum a i) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i : V, μ i * (B0 - s i) := Finset.sum_congr rfl fun i _ => by rw [hBta i]
        _ = B0 * m - ∑ i : V, μ i * s i := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp only [m]; ring
        _ = B0 * m := by rw [Finset.sum_eq_zero fun i _ => hcomp i, sub_zero]
    rw [h1, h2]
    have hrhs : ∑ i : V, a i * ((q : ℝ) * m - (μ i + (q : ℝ) * D.outSum μ i)) =
        (q : ℝ) * m * (∑ i : V, a i) - ∑ i : V, a i * (μ i + (q : ℝ) * D.outSum μ i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [hrhs, hsum_a, hpair]; dsimp only [B0]; ring
  have hdiff : Drev.coveringQ q a - m * B0 ^ 2 = -2 * (q : ℝ) * m * ∑ i : V, z i * s i := by
    rw [hQa, hB0_sq]; ring
  have hcorr : ∀ r : V → ℝ, (∀ i, s i ≤ r i + (q : ℝ) * D.inSum r i) →
      Drev.coveringQ q (fun i => a i + r i) - m * B0 ^ 2 =
        Drev.coveringQ q r +
          2 * (∑ i : V, r i * ((q : ℝ) * m - (μ i + (q : ℝ) * D.outSum μ i))) -
          2 * (q : ℝ) * m * (∑ i : V, z i * s i) := by
    intro r _
    have hexp : Drev.coveringQ q (fun i => a i + r i) =
        Drev.coveringQ q a + Drev.coveringQ q r +
        2 * ∑ i : V, r i * (a i + ((q : ℝ) / h) * D.gapSum a i) := by
      rw [hQ_rev, hQ_rev, hQ_rev]
      unfold coveringQ gapQuad
      have hsq : ∑ i : V, (a i + r i) ^ 2 =
          (∑ i : V, (a i) ^ 2) + (∑ i : V, (r i) ^ 2) + 2 * ∑ i : V, r i * a i := by
        rw [Finset.sum_congr rfl fun i _ => show (a i + r i) ^ 2 = (a i) ^ 2 + (r i) ^ 2 + 2 * (r i * a i) by ring,
          Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsym_g : ∑ i : V, a i * D.gapSum r i = ∑ i : V, r i * D.gapSum a i := by
        unfold gapSum
        calc ∑ i : V, a i * ∑ j ∈ D.gapSet i, r j
            = ∑ i : V, ∑ j : V, if j ∈ D.gapSet i then a i * r j else 0 :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j; simp
          _ = ∑ j : V, ∑ i : V, if j ∈ D.gapSet i then a i * r j else 0 := Finset.sum_comm
          _ = ∑ j : V, r j * ∑ i ∈ D.gapSet j, a i :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum, ← Finset.sum_filter]
                exact Finset.sum_congr (by ext i; simp [D.gapSet_symm]) fun i _ => by ring
      have hgq : ∑ i : V, (a i + r i) * D.gapSum (fun j => a j + r j) i =
          (∑ i : V, a i * D.gapSum a i) + (∑ i : V, r i * D.gapSum r i) +
          2 * ∑ i : V, r i * D.gapSum a i := by
        have hgs : ∀ i, D.gapSum (fun j => a j + r j) i = D.gapSum a i + D.gapSum r i := fun i => by
          unfold gapSum; exact Finset.sum_add_distrib
        have hexp1 : ∑ i : V, (a i + r i) * D.gapSum (fun j => a j + r j) i =
            ∑ i : V, (a i * D.gapSum a i + r i * D.gapSum r i + a i * D.gapSum r i + r i * D.gapSum a i) :=
          Finset.sum_congr rfl fun i _ => by rw [hgs i]; ring
        rw [hexp1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsym_g]; ring
      rw [hsq, hgq]
      have hdot : ∑ i : V, r i * (a i + ((q : ℝ) / h) * D.gapSum a i) =
          (∑ i : V, r i * a i) + ((q : ℝ) / h) * ∑ i : V, r i * D.gapSum a i := by
        rw [Finset.sum_congr rfl fun i _ => show r i * (a i + (q : ℝ) / h * D.gapSum a i) =
            r i * a i + ((q : ℝ) / h) * (r i * D.gapSum a i) by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdot]; ring
    rw [hexp, Finset.sum_congr rfl fun i _ => congrArg (r i * ·) (hLa i)]
    linarith only [hdiff]
  exact ⟨hBta, hLa, hB0_sq, hQa, hdiff, hcorr⟩

/-! ### 6. Turn 23 Theorem 8 (`§6 (20)–(21)`): Double-Packing Excludes Paired Rayleigh Equations -/

/-- **Turn 23 Theorem 8 (`dag_turn23_trackA.md`, §6):**
No solution of the paired Rayleigh equations `(21)` (`0 < c < 1, b₁, b₂ > 0, b₁ b₂ = 1 + q h c,
u = p + b₁ p', v = p' + b₂ p, A u + c p = 1, Aᵀ v + c p' = 1`) admits a simultaneous double-packing
probability `w ≥ 0` (`∑ w = 1, B w ≤ 1, Bᵀ w ≤ 1`) at ANY cutoff `q ≥ 3`! -/
theorem double_packing_excludes_paired_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {c b1 b2 : ℝ} {p p' w : V → ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hbb : b1 * b2 = 1 + (q : ℝ) * ((q : ℝ) - 2) * c)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : V, p i = 1)
    (hp'_nn : ∀ i, 0 ≤ p' i) (hp'_sum : ∑ i : V, p' i = 1)
    (hA : ∀ i, D.outSum (fun j => p j + b1 * p' j) i + c * p i = 1)
    (hAT : ∀ i, D.inSum (fun j => p' j + b2 * p j) i + c * p' i = 1)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : V, w i = 1)
    (hBw : ∀ i, w i + (q : ℝ) * D.outSum w i ≤ 1)
    (hBTw : ∀ i, w i + (q : ℝ) * D.inSum w i ≤ 1) :
    False := by
  have hcore : ∀ (b1 b2 : ℝ) (p p' : V → ℝ) (D0 : OrientedDigraph V),
      0 < b1 → 0 < b2 → b2 ≤ b1 →
      b1 * b2 = 1 + (q : ℝ) * ((q : ℝ) - 2) * c →
      (∀ i, 0 ≤ p i) → (∑ i : V, p i = 1) →
      (∀ i, 0 ≤ p' i) → (∑ i : V, p' i = 1) →
      (∀ i, D0.outSum (fun j => p j + b1 * p' j) i + c * p i = 1) →
      (∀ i, D0.inSum (fun j => p' j + b2 * p j) i + c * p' i = 1) →
      (∀ i, w i + (q : ℝ) * D0.outSum w i ≤ 1) →
      (∀ i, w i + (q : ℝ) * D0.inSum w i ≤ 1) → False := by
    intro b1 b2 p p' D0 hb1 hb2 hle hbb hp hp1 hp' hp'1 hA hAT hBw hBTw
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hh_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
    set a : ℝ := ∑ i : V, w i * p i
    set a' : ℝ := ∑ i : V, w i * p' i
    set k : ℝ := (q : ℝ) * c - 1
    have ha_nn : 0 ≤ a := Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (hp i)
    have ha'_nn : 0 ≤ a' := Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (hp' i)
    have h1 : b1 * a' - k * a ≤ 1 + b1 - (q : ℝ) := by
      have htest : (q : ℝ) * ∑ i : V, w i * (D0.outSum (fun j => p j + b1 * p' j) i + c * p i) = (q : ℝ) := by
        simp_rw [hA, mul_one, hw_sum, mul_one]
      have hcomm : (q : ℝ) * ∑ i : V, w i * D0.outSum (fun j => p j + b1 * p' j) i =
          ∑ j : V, (p j + b1 * p' j) * ((q : ℝ) * D0.inSum w j) := by
        rw [D0.sum_out_eq_sum_in w _, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hbound : ∑ j : V, (p j + b1 * p' j) * ((q : ℝ) * D0.inSum w j) ≤
          ∑ j : V, (p j + b1 * p' j) * (1 - w j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith only [hBTw j])
          (add_nonneg (hp j) (mul_nonneg hb1.le (hp' j)))
      have hrhs : ∑ j : V, (p j + b1 * p' j) * (1 - w j) = 1 + b1 - a - b1 * a' := by
        rw [Finset.sum_congr rfl fun j _ => show (p j + b1 * p' j) * (1 - w j) =
            p j + b1 * p' j - w j * p j - b1 * (w j * p' j) by ring,
          Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hp1, hp'1]; ring
      have hsp : (q : ℝ) * ∑ i : V, w i * (D0.outSum (fun j => p j + b1 * p' j) i + c * p i) =
          (q : ℝ) * ∑ i : V, w i * D0.outSum (fun j => p j + b1 * p' j) i + (q : ℝ) * c * a := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have : ∑ i : V, w i * (c * p i) = c * a := by
          dsimp only [a]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      dsimp only [k]; linarith only [htest, hsp, hcomm, hbound, hrhs]
    have h2 : b2 * a - k * a' ≤ 1 + b2 - (q : ℝ) := by
      have htest : (q : ℝ) * ∑ i : V, w i * (D0.inSum (fun j => p' j + b2 * p j) i + c * p' i) = (q : ℝ) := by
        simp_rw [hAT, mul_one, hw_sum, mul_one]
      have hcomm : (q : ℝ) * ∑ i : V, w i * D0.inSum (fun j => p' j + b2 * p j) i =
          ∑ j : V, (p' j + b2 * p j) * ((q : ℝ) * D0.outSum w j) := by
        rw [← D0.sum_out_eq_sum_in _ w, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hbound : ∑ j : V, (p' j + b2 * p j) * ((q : ℝ) * D0.outSum w j) ≤
          ∑ j : V, (p' j + b2 * p j) * (1 - w j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith only [hBw j])
          (add_nonneg (hp' j) (mul_nonneg hb2.le (hp j)))
      have hrhs : ∑ j : V, (p' j + b2 * p j) * (1 - w j) = 1 + b2 - a' - b2 * a := by
        rw [Finset.sum_congr rfl fun j _ => show (p' j + b2 * p j) * (1 - w j) =
            p' j + b2 * p j - w j * p' j - b2 * (w j * p j) by ring,
          Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hp'1, hp1]; ring
      have hsp : (q : ℝ) * ∑ i : V, w i * (D0.inSum (fun j => p' j + b2 * p j) i + c * p' i) =
          (q : ℝ) * ∑ i : V, w i * D0.inSum (fun j => p' j + b2 * p j) i + (q : ℝ) * c * a' := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have : ∑ i : V, w i * (c * p' i) = c * a' := by
          dsimp only [a']; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      dsimp only [k]; linarith only [htest, hsp, hcomm, hbound, hrhs]
    have hb2_lt : b2 < (q : ℝ) - 1 := by
      have hsq : b2 ^ 2 < ((q : ℝ) - 1) ^ 2 := by
        have h1' : b2 ^ 2 ≤ b1 * b2 := by nlinarith only [hle, hb2]
        have h2' : 1 + (q : ℝ) * ((q : ℝ) - 2) * c < ((q : ℝ) - 1) ^ 2 := by
          have hfac : ((q : ℝ) - 1) ^ 2 - (1 + (q : ℝ) * ((q : ℝ) - 2) * c) =
              (q : ℝ) * ((q : ℝ) - 2) * (1 - c) := by ring
          have hpos : 0 < (q : ℝ) * ((q : ℝ) - 2) * (1 - c) :=
            mul_pos (mul_pos (by linarith only [hq3]) hh_pos) (by linarith only [hc1])
          linarith only [hfac, hpos]
        linarith only [h1', hbb, h2']
      nlinarith only [hsq, hb2, hq3]
    have hb1_gt1 : 1 < b1 := by
      have hsq : 1 < b1 ^ 2 := by
        have h1' : b1 * b2 ≤ b1 ^ 2 := by nlinarith only [hle, hb1]
        have h2' : 0 < (q : ℝ) * ((q : ℝ) - 2) * c :=
          mul_pos (mul_pos (by linarith only [hq3]) hh_pos) hc0
        linarith only [h1', hbb, h2']
      nlinarith only [hsq, hb1]
    by_cases hk : k ≤ 0
    · have : 0 ≤ b2 * a - k * a' := add_nonneg (mul_nonneg hb2.le ha_nn) (by nlinarith only [hk, ha'_nn])
      linarith only [h2, hb2_lt, this]
    · push Not at hk
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 hk.le) (mul_le_mul_of_nonneg_left h2 hb1.le)
      have hlhs : k * (b1 * a' - k * a) + b1 * (b2 * a - k * a') =
          (q : ℝ) ^ 2 * c * (1 - c) * a := by
        have : b1 * b2 - k ^ 2 = (q : ℝ) ^ 2 * c * (1 - c) := by
          rw [hbb]; dsimp only [k]; ring
        linear_combination this * a
      have hrhs : k * (1 + b1 - (q : ℝ)) + b1 * (1 + b2 - (q : ℝ)) =
          (q : ℝ) * (1 - c) * (1 - b1) := by
        linear_combination hbb + (by dsimp only [k]; ring :
          k * (1 + b1 - (q : ℝ)) + b1 * (1 + b2 - (q : ℝ)) - (b1 * b2 - (1 + (q : ℝ) * ((q : ℝ) - 2) * c)) =
          (q : ℝ) * (1 - c) * (1 - b1))
      rw [hlhs, hrhs] at hcomb
      have hl_nn : 0 ≤ (q : ℝ) ^ 2 * c * (1 - c) * a :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hc0.le) (by linarith only [hc1])) ha_nn
      have hr_neg : (q : ℝ) * (1 - c) * (1 - b1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by linarith only [hq3]) (by linarith only [hc1])) (by linarith only [hb1_gt1])
      linarith only [hcomb, hl_nn, hr_neg]
  by_cases hle : b2 ≤ b1
  · exact hcore b1 b2 p p' D hb1 hb2 hle hbb hp_nn hp_sum hp'_nn hp'_sum hA hAT hBw hBTw
  · let Drev : OrientedDigraph V :=
      ⟨D.inn, fun i h' => D.loopless i (by simpa using h'),
        fun i j h1 h2 => D.oriented j i (by simpa using h1) (by simpa using h2)⟩
    have hDrev_in : ∀ i, Drev.inn i = D.out i := fun i => by ext j; simp [Drev]
    exact hcore b2 b1 p' p Drev hb2 hb1 (le_of_not_ge hle) (by rw [mul_comm]; exact hbb)
      hp'_nn hp'_sum hp_nn hp_sum hAT
      (fun i => by unfold inSum; rw [hDrev_in i]; exact hA i)
      hBTw (fun i => by unfold inSum; rw [hDrev_in i]; exact hBw i)

end DATG.Turn23

