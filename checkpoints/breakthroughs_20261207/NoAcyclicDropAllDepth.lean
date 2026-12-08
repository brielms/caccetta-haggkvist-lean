import Mathlib.Tactic

/-!
# All-Depth No-Acyclic-Drop (`NAD-EXACT`) & Bloat Theorems (`k = 2, …, ⌊q/2⌋ + 1`)

Self-contained, zero-table Lean 4 formalization of the all-depth No-Acyclic-Drop theorem
(`NAD-EXACT`) up to the full half-ball `k ≤ ⌊q/2⌋ + 1`, together with the Depth-3 Arbitrary-Bloat
theorem (`NAD-DEPTH3-BLOAT`) and the All-Depth Large-Bloat ceiling (`NAD-LARGE-BLOAT`).

## Main Theorems

1. **`nad_exact_all_depth` (Theorem 1 — `NAD-EXACT`, ALL `q ≥ 6`, ALL `1 ≤ r ≤ 2q − 4`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):**
   In any finite `q`-free digraph `(V, E)` with minimum out-degree `≥ r`, if a root `v : V` has
   acyclic BFS layers `L₁(v), …, L_{k-1}(v)` each of size `r`, then simultaneously for every
   `s ∈ {1, …, k − 1}`:
   1. **(Zero skip-back):** `E(L_s, L_j) = ∅` for all `1 ≤ j ≤ s − 2` (proved via a 5-line
      capped Pascal recurrence on out-closed `Z_t` with zero lookup tables);
   2. **(Sources only):** every back-arc sender `y ∈ supp(B_s)` has `d⁻_{L_s}(y) = 0`;
   3. **(No 2-step back-chains):** for `s ≥ 2`, every `y ∈ supp(B_{s-1})` has `d⁻_{L_s}(y) = 0`;
   4. **(Constant back-arc cap):** `B_s = |E(L_s, L_{<s})| ≤ r + 1 − q` (with `B₁ = 0`);
   5. **(All-Depth No-Acyclic-Drop):** **`r ≤ |L_k(v)|`** (an acyclic drop is impossible all the
      way to the half-ball `k = ⌊q/2⌋ + 1`!).

   Immediate corollaries cover ALL of:
   - `r = q + 2` (`q ≥ 6`, `nad_exact_subdiag2`),
   - `r = q + 3` (`q ≥ 7`, `nad_exact_subdiag3`),
   - `r = q + 4` (`q ≥ 8`, `nad_exact_subdiag4`),
   - `r ≤ 1.25 q` (`q ≥ 6`, `nad_exact_linear_cone_5_4`),
   - `r ≤ 1.5 q` (`q ≥ 8`, `nad_exact_linear_cone_3_2`).

2. **`nad_depth3_bloat_E1` & `nad_depth3_bloat_all` (Theorem 3 — `NAD-DEPTH3-BLOAT`, ALL Bloat `E ≥ 0`):**
   - `nad_depth3_bloat_E1` (100% unconditional): for ALL `q ≥ 5`, ALL `1 ≤ r ≤ 2q − 5`, if `L₁(v)`
     and `L₂(v)` are acyclic with `|L₁(v)| = r` and `|L₂(v)| = r + 1`, then `3 * r ≤ |P(v, 3)|`.
   - `nad_depth3_bloat_all`: for ALL `q ≥ 6`, ALL `1 ≤ r` with `2 * r ≤ 3 * q − 2`, and EVERY bloat
     `E ≥ 0` (`|L₁(v)| = r`, `|L₂(v)| = r + E`, both acyclic), `3 * r ≤ |P(v, 3)|` (using
     `AboveDiagCH E q` — already proved as `LeanCH.AboveDiagonal.above_diagonal_all` — for `E ≥ 2`).

3. **`nad_large_bloat` (Theorem 4 — `NAD-LARGE-BLOAT`, ALL `2 ≤ k ≤ q`):**
   Any drop `|P(v, k)| < k * r` with cumulative bloat `E = |P(v, k − 1)| − (k − 1) * r` satisfies
   `q * min q (1 + E) < (k − 1) * r + E` under `AboveDiagCH E q`, yielding `E ≤ k − 1` on
   `r = q + 2` (`q ≥ 5`) and `E ≤ k` on `r = q + 3` (`q ≥ 5`) and `r = q + 4` (`q ≥ 7`) for ALL
   `2 ≤ k ≤ ⌊q/2⌋ + 1`.
-/

namespace LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth

section Core

open scoped BigOperators
open Finset Classical

noncomputable section

/-! ### 1. Directed Walks, `ShortFree`, `AcyclicOn`, and General BFS Layers -/

section BasicDefs

variable {V : Type*}

/-- Exact-length directed walk (`k` arcs from `x` to `y`). -/
def ReachExact (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, ReachExact E k x z ∧ E z y

/-- Positive bounded-length directed walk (`1 ≤ m ≤ k`). -/
def ReachPosLe (E : V → V → Prop) (k : ℕ) (x y : V) : Prop :=
  ∃ m, 1 ≤ m ∧ m ≤ k ∧ ReachExact E m x y

/-- `E` has no directed closed walk of length `1 ≤ k ≤ q`. -/
def ShortFree (E : V → V → Prop) (q : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ x, ¬ ReachExact E k x x

/-- Subgraph edge relation induced on `S`. -/
def SubE (E : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ E x y

/-- Induced subgraph `E[S]` has no directed closed walk of length `≥ 1`. -/
def AcyclicOn (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ k, 1 ≤ k → ∀ x, ¬ ReachExact (SubE E S) k x x

/-- Above-diagonal Caccetta–Häggkvist predicate at girth `q` (proved unconditionally for all `q`
    in `checkpoints/above_diagonal/AboveDiagonalAll.lean` as `above_diagonal_all`). -/
def AboveDiagCH (E : V → V → Prop) (q : ℕ) : Prop :=
  ∀ (H : Finset V) (d : ℕ), 1 ≤ d → d ≤ q → H.Nonempty →
    (∀ x ∈ H, d ≤ (H.filter (fun y => E x y)).card) →
    q * d < H.card

lemma reachExact_trans {E : V → V → Prop} {a b : ℕ} {x y z : V}
    (h1 : ReachExact E a x y) (h2 : ReachExact E b y z) :
    ReachExact E (a + b) x z := by
  induction b generalizing z with
  | zero => simpa [ReachExact] using h2 ▸ h1
  | succ b ih =>
    rcases h2 with ⟨w, hw, hzw⟩
    exact ⟨w, ih hw, hzw⟩

lemma reachExact_mono {E₁ E₂ : V → V → Prop} (hsub : ∀ a b, E₁ a b → E₂ a b)
    {k : ℕ} {x y : V} (h : ReachExact E₁ k x y) : ReachExact E₂ k x y := by
  induction k generalizing y with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨z, hz, hzy⟩
    exact ⟨z, ih hz, hsub z y hzy⟩

lemma reachExact_one_iff {E : V → V → Prop} {x y : V} :
    ReachExact E 1 x y ↔ E x y := by
  constructor
  · rintro ⟨z, rfl, h⟩; exact h
  · intro h; exact ⟨x, rfl, h⟩

lemma shortFree_no_edge_of_reachPosLe {E : V → V → Prop} {q : ℕ} (hfree : ShortFree E q)
    {t : ℕ} (ht : t + 1 ≤ q) {x y : V} (hxy : ReachPosLe E t x y) : ¬ E y x := by
  intro hyx
  rcases hxy with ⟨m, hm1, hmt, hreach⟩
  exact hfree (m + 1) (by omega) (by omega) x ⟨y, hreach, hyx⟩

lemma shortFree_no_2cycle {E : V → V → Prop} {q : ℕ} (hq : 2 ≤ q) (hfree : ShortFree E q)
    {x y : V} (hxy : E x y) : ¬ E y x :=
  shortFree_no_edge_of_reachPosLe hfree (t := 1) (by omega)
    ⟨1, le_refl 1, le_refl 1, reachExact_one_iff.mpr hxy⟩

lemma reachPosLe_mono_len {E : V → V → Prop} {a b : ℕ} (hab : a ≤ b) {x y : V}
    (h : ReachPosLe E a x y) : ReachPosLe E b x y := by
  rcases h with ⟨m, hm1, hma, hreach⟩
  exact ⟨m, hm1, le_trans hma hab, hreach⟩

lemma reachPosLe_prepend {E : V → V → Prop} {t : ℕ} {x y z : V}
    (hxy : E x y) (hyz : ReachPosLe E t y z) : ReachPosLe E (t + 1) x z := by
  rcases hyz with ⟨m, hm1, hmt, hreach⟩
  have h1 : ReachExact E 1 x y := reachExact_one_iff.mpr hxy
  have htot := reachExact_trans h1 hreach
  exact ⟨1 + m, by omega, by omega, htot⟩

lemma reachPosLe_append {E : V → V → Prop} {t : ℕ} {x y z : V}
    (hxy : ReachPosLe E t x y) (hyz : E y z) : ReachPosLe E (t + 1) x z := by
  rcases hxy with ⟨m, hm1, hmt, hreach⟩
  exact ⟨m + 1, by omega, by omega, ⟨y, hreach, hyz⟩⟩

lemma acyclicOn_subset {E : V → V → Prop} {S T : Finset V} (hTS : T ⊆ S)
    (hacyc : AcyclicOn E S) : AcyclicOn E T := by
  intro k hk x hreach
  apply hacyc k hk x
  exact reachExact_mono (fun a b ⟨ha, hb, hab⟩ => ⟨hTS ha, hTS hb, hab⟩) hreach

end BasicDefs

section BFSDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Out-neighborhood of `x`. -/
def outN (E : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun y => E x y)

/-- Closed BFS ball of radius `k` from `v`. -/
def bfsBall (E : V → V → Prop) (v : V) : ℕ → Finset V
  | 0 => {v}
  | k + 1 => bfsBall E v k ∪ univ.filter (fun w => ∃ u ∈ bfsBall E v k, E u w)

/-- Exact BFS layer `L_k(v)` at distance `k` from `v`. -/
def bfsLayer (E : V → V → Prop) (v : V) : ℕ → Finset V
  | 0 => {v}
  | k + 1 => bfsBall E v (k + 1) \ bfsBall E v k

/-- Punctured BFS ball `P(v, k) = B(v, k) \ {v} = L₁(v) ⊔ ⋯ ⊔ L_k(v)`. -/
def puncture (E : V → V → Prop) (v : V) (k : ℕ) : Finset V :=
  bfsBall E v k \ {v}

lemma bfsBall_mono_step (E : V → V → Prop) (v : V) (k : ℕ) :
    bfsBall E v k ⊆ bfsBall E v (k + 1) :=
  subset_union_left

lemma bfsBall_mono (E : V → V → Prop) (v : V) {a b : ℕ} (hab : a ≤ b) :
    bfsBall E v a ⊆ bfsBall E v b := by
  induction hab with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (bfsBall_mono_step E v _)

lemma self_mem_bfsBall (E : V → V → Prop) (v : V) (k : ℕ) : v ∈ bfsBall E v k :=
  bfsBall_mono E v (Nat.zero_le k) (mem_singleton_self v)

lemma bfsLayer_sub_bfsBall (E : V → V → Prop) (v : V) (k : ℕ) :
    bfsLayer E v k ⊆ bfsBall E v k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k => exact sdiff_subset

lemma bfsLayer_disj (E : V → V → Prop) (v : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (bfsLayer E v i) (bfsLayer E v j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  cases j with
  | zero => omega
  | succ j' =>
    rw [disjoint_left]
    intro x hxi hxj
    have hxball : x ∈ bfsBall E v j' :=
      bfsBall_mono E v (by omega : i ≤ j') (bfsLayer_sub_bfsBall E v i hxi)
    exact (mem_sdiff.mp hxj).2 hxball

lemma bfsBall_eq_biUnion (E : V → V → Prop) (v : V) (k : ℕ) :
    bfsBall E v k = (range (k + 1)).biUnion (bfsLayer E v) := by
  induction k with
  | zero =>
    simp [bfsBall, bfsLayer]
  | succ k ih =>
    rw [range_add_one, biUnion_insert, ← ih]
    ext x
    simp only [bfsLayer, mem_union, mem_sdiff]
    constructor
    · intro hx
      by_cases hxk : x ∈ bfsBall E v k
      · exact Or.inr hxk
      · exact Or.inl ⟨hx, hxk⟩
    · rintro (⟨hx, _⟩ | hxk)
      · exact hx
      · exact bfsBall_mono_step E v k hxk

lemma puncture_eq_biUnion (E : V → V → Prop) (v : V) (k : ℕ) :
    puncture E v k = (Icc 1 k).biUnion (bfsLayer E v) := by
  ext x
  simp only [puncture, mem_sdiff, mem_singleton, bfsBall_eq_biUnion, mem_biUnion, mem_range, mem_Icc]
  constructor
  · rintro ⟨⟨s, hs, hxs⟩, hne⟩
    cases s with
    | zero => exact (hne (mem_singleton.mp hxs)).elim
    | succ s' => exact ⟨s' + 1, ⟨by omega, by omega⟩, hxs⟩
  · rintro ⟨s, ⟨hs1, hsk⟩, hxs⟩
    refine ⟨⟨s, by omega, hxs⟩, ?_⟩
    intro hx_eq; subst hx_eq
    exact disjoint_left.mp (bfsLayer_disj E x (i := 0) (j := s) (by omega)) (mem_singleton_self x) hxs

lemma puncture_card_eq_sum (E : V → V → Prop) (v : V) (k : ℕ) :
    (puncture E v k).card = ∑ s ∈ Icc 1 k, (bfsLayer E v s).card := by
  rw [puncture_eq_biUnion]
  exact card_biUnion (fun i _ j _ hij => bfsLayer_disj E v hij)

lemma bfsBall_reachLe (E : V → V → Prop) (v : V) :
    ∀ k x, x ∈ bfsBall E v k → ∃ m ≤ k, ReachExact E m v x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [bfsBall, mem_singleton] at hx
    exact ⟨0, le_refl 0, hx.symm⟩
  | succ k ih =>
    intro x hx
    rcases mem_union.mp hx with hprev | hnew
    · rcases ih x hprev with ⟨m, hmk, hr⟩
      exact ⟨m, by omega, hr⟩
    · rcases (mem_filter.mp hnew).2 with ⟨u, hu, hux⟩
      rcases ih u hu with ⟨m, hmk, hr⟩
      exact ⟨m + 1, by omega, ⟨u, hr, hux⟩⟩

lemma bfsLayer_parent (E : V → V → Prop) (v : V) {s : ℕ} (hs : 1 ≤ s) {w : V}
    (hw : w ∈ bfsLayer E v s) : ∃ u ∈ bfsLayer E v (s - 1), E u w := by
  cases s with
  | zero => omega
  | succ s' =>
    rw [Nat.add_sub_cancel]
    have hball : w ∈ bfsBall E v (s' + 1) := (mem_sdiff.mp hw).1
    have hnot : w ∉ bfsBall E v s' := (mem_sdiff.mp hw).2
    rcases mem_union.mp hball with hprev | hnew
    · exact (hnot hprev).elim
    · rcases (mem_filter.mp hnew).2 with ⟨u, hu, huw⟩
      refine ⟨u, ?_, huw⟩
      cases s' with
      | zero => exact hu
      | succ s'' =>
        refine mem_sdiff.mpr ⟨hu, ?_⟩
        intro hu_prev
        have hw_in : w ∈ bfsBall E v (s'' + 1) :=
          mem_union_right _ (mem_filter.mpr ⟨mem_univ w, u, hu_prev, huw⟩)
        exact hnot hw_in

lemma bfsLayer_out_sub {E : V → V → Prop} {q : ℕ} (hfree : ShortFree E q) (v : V)
    {s : ℕ} (hs1 : 1 ≤ s) (hsq : s + 1 ≤ q) {u : V} (hu : u ∈ bfsLayer E v s) :
    outN E u ⊆ (Icc 1 (s + 1)).biUnion (bfsLayer E v) := by
  intro w hw
  have huw : E u w := (mem_filter.mp hw).2
  have hu_ball : u ∈ bfsBall E v s := bfsLayer_sub_bfsBall E v s hu
  have hw_ball : w ∈ bfsBall E v (s + 1) :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ w, u, hu_ball, huw⟩)
  have hw_ne_v : w ≠ v := by
    intro hwv; subst hwv
    rcases bfsBall_reachLe E w s u hu_ball with ⟨m, hms, hreach⟩
    cases m with
    | zero =>
      have huv : u = w := hreach.symm
      subst huv
      exact disjoint_left.mp (bfsLayer_disj E u (i := 0) (j := s) (by omega))
        (mem_singleton_self u) hu
    | succ m' =>
      exact hfree (m' + 2) (by omega) (by omega) w ⟨u, hreach, huw⟩
  rw [← puncture_eq_biUnion]
  exact mem_sdiff.mpr ⟨hw_ball, fun h => hw_ne_v (mem_singleton.mp h)⟩

lemma puncture_out_sub {E : V → V → Prop} {q : ℕ} (hfree : ShortFree E q) (v : V)
    {k : ℕ} (hkq : k ≤ q) {u : V} (hu : u ∈ puncture E v (k - 1)) :
    outN E u ⊆ puncture E v k := by
  rw [puncture_eq_biUnion] at hu
  rcases mem_biUnion.mp hu with ⟨s, hs, hus⟩
  rcases mem_Icc.mp hs with ⟨hs1, hsk⟩
  intro w hw
  have hsub := bfsLayer_out_sub hfree v hs1 (by omega) hus hw
  rw [puncture_eq_biUnion]
  rcases mem_biUnion.mp hsub with ⟨t, ht, hwt⟩
  rcases mem_Icc.mp ht with ⟨ht1, hts⟩
  exact mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht1, by omega⟩, hwt⟩

lemma bfsLayer_one_eq_outN {E : V → V → Prop} {q : ℕ} (hq : 1 ≤ q) (hfree : ShortFree E q) (v : V) :
    bfsLayer E v 1 = outN E v := by
  ext w
  simp only [bfsLayer, bfsBall, mem_sdiff, mem_union, mem_singleton, mem_filter, mem_univ,
    true_and, outN]
  constructor
  · rintro ⟨rfl | ⟨u, rfl, hvw⟩, hne⟩
    · exact (hne rfl).elim
    · exact hvw
  · intro hvw
    refine ⟨Or.inr ⟨v, rfl, hvw⟩, ?_⟩
    intro hwv; subst hwv
    exact hfree 1 (le_refl 1) hq w (reachExact_one_iff.mpr hvw)

end BFSDefs

/-! ### 2. Sinks, Ascending Topological Ordering, and Greedy Chains -/

section AcyclicOrder

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Every nonempty subset `T` of an acyclic subgraph `S` has a sink in `T`. -/
lemma exists_sink_of_acyclic {E : V → V → Prop} {S T : Finset V}
    (hTS : T ⊆ S) (hacyc : AcyclicOn E S) (hne : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, ¬ E x y := by
  by_contra hno
  push Not at hno
  have hstep : ∀ x : {v // v ∈ T}, ∃ y : {v // v ∈ T}, E x.1 y.1 := by
    intro x
    rcases hno x.1 x.2 with ⟨y, hyT, hxy⟩
    exact ⟨⟨y, hyT⟩, hxy⟩
  choose f hf using hstep
  rcases hne with ⟨x0, hx0⟩
  let seq : Fin (T.card + 1) → {v // v ∈ T} := fun i => f^[i.1] ⟨x0, hx0⟩
  have hlt : Fintype.card {v // v ∈ T} < Fintype.card (Fin (T.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt seq hlt with ⟨i, j, hij, heq⟩
  have hwalk : ∀ d (a : {v // v ∈ T}), ReachExact (SubE E S) d a.1 (f^[d] a).1 := by
    intro d
    induction d with
    | zero => intro a; rfl
    | succ d ih =>
      intro a
      rw [Function.iterate_succ_apply']
      exact ⟨(f^[d] a).1, ih a, ⟨hTS (f^[d] a).2, hTS (f (f^[d] a)).2, hf (f^[d] a)⟩⟩
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  have heq' : (f^[j.1 - i.1] (f^[i.1] ⟨x0, hx0⟩)).1 = (f^[i.1] ⟨x0, hx0⟩).1 := by
    have : f^[j.1 - i.1] (f^[i.1] ⟨x0, hx0⟩) = f^[j.1] ⟨x0, hx0⟩ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt_ij)]
    rw [this]
    exact congrArg Subtype.val heq.symm
  have hcyc := hwalk (j.1 - i.1) (f^[i.1] ⟨x0, hx0⟩)
  rw [heq'] at hcyc
  exact hacyc (j.1 - i.1) (by omega) _ hcyc

/-- Every finite acyclic `S` admits an ascending topological ordering `e : Fin S.card ≃ S`
    with `E (e i) (e j) → i.1 < j.1` (sinks at the top). -/
lemma exists_asc_topo_order {E : V → V → Prop} (S : Finset V) (hacyc : AcyclicOn E S) :
    ∃ e : Fin S.card ≃ {x // x ∈ S}, ∀ i j : Fin S.card, E (e i).1 (e j).1 → i.1 < j.1 := by
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp hcard
    subst hS
    refine ⟨⟨fun i => Fin.elim0 i, fun x => (notMem_empty x.1 x.2).elim,
      fun i => Fin.elim0 i, fun x => (notMem_empty x.1 x.2).elim⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    rcases exists_sink_of_acyclic Subset.rfl hacyc hne with ⟨x0, hx0S, hsink⟩
    let S' := S.erase x0
    have hS'_sub : S' ⊆ S := erase_subset x0 S
    have hcard' : S'.card = n := by rw [card_erase_of_mem hx0S, hcard]; omega
    rcases ih S' (acyclicOn_subset hS'_sub hacyc) hcard' with ⟨e', he'⟩
    let hcast : Fin (n + 1) ≃ Option (Fin n) :=
      { toFun := fun i => if h : i.1 < n then some ⟨i.1, h⟩ else none
        invFun := fun o => match o with
          | none => ⟨n, Nat.lt_succ_self n⟩
          | some k => ⟨k.1, Nat.lt_succ_of_lt k.2⟩
        left_inv := fun i => by
          by_cases h : i.1 < n
          · simp [h]
          · simp only [h, ↓reduceDIte]; have hi2 := i.2; exact Fin.ext (by dsimp; omega)
        right_inv := fun o => by
          cases o with
          | none => simp
          | some k => simp [k.2] }
    let e_opt : Option (Fin n) ≃ {x // x ∈ S} :=
      { toFun := fun o => match o with
          | none => ⟨x0, hx0S⟩
          | some k => ⟨(e' k).1, hS'_sub (e' k).2⟩
        invFun := fun x =>
          if h : x.1 = x0 then none
          else some (e'.symm ⟨x.1, mem_erase.mpr ⟨h, x.2⟩⟩)
        left_inv := fun o => by
          cases o with
          | none => simp
          | some k =>
            have hne' : (e' k).1 ≠ x0 := (mem_erase.mp (e' k).2).1
            simp [hne']
        right_inv := fun x => by
          by_cases h : x.1 = x0
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp [h] }
    let e : Fin (n + 1) ≃ {x // x ∈ S} := hcast.trans e_opt
    refine ⟨e, fun i j hij => ?_⟩
    by_cases hi : i.1 < n
    · by_cases hj : j.1 < n
      · let i' : Fin n := ⟨i.1, hi⟩
        let j' : Fin n := ⟨j.1, hj⟩
        have hsi : hcast i = some i' := by simp only [hcast, Equiv.coe_fn_mk, hi, ↓reduceDIte, i']
        have hsj : hcast j = some j' := by simp only [hcast, Equiv.coe_fn_mk, hj, ↓reduceDIte, j']
        have hei : (e i).1 = (e' i').1 := by simp [e, e_opt, hsi]
        have hej : (e j).1 = (e' j').1 := by simp [e, e_opt, hsj]
        rw [hei, hej] at hij
        exact he' i' j' hij
      · omega
    · have h0 : hcast i = none := by simp only [hcast, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      have hei : (e i).1 = x0 := by simp [e, e_opt, h0]
      rw [hei] at hij
      exact (hsink (e j).1 (e j).2 hij).elim

/-- Descending topological ordering (`E (e i) (e j) → j.1 < i.1`, sinks at index `0`). -/
lemma exists_desc_topo_order {E : V → V → Prop} (S : Finset V) (hacyc : AcyclicOn E S) :
    ∃ e : Fin S.card ≃ {x // x ∈ S}, ∀ i j : Fin S.card, E (e i).1 (e j).1 → j.1 < i.1 := by
  rcases exists_asc_topo_order S hacyc with ⟨e, he⟩
  refine ⟨Fin.revPerm.trans e, fun i j hij => ?_⟩
  have hlt := he (Fin.revPerm i) (Fin.revPerm j) hij
  simp only [Fin.revPerm_apply, Fin.val_rev] at hlt
  omega

omit [DecidableEq V] in
/-- Greedy ascending step: if `e i` has `d ≥ 1` out-neighbors in `S`, some out-neighbor `e j`
    satisfies `i.1 + d ≤ j.1`. -/
lemma greedy_step_of_outDeg {E : V → V → Prop} {S : Finset V} {r d : ℕ}
    (e : Fin r ≃ {x // x ∈ S})
    (htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → i.1 < j.1)
    {i : Fin r} (hd1 : 1 ≤ d)
    (hdeg : d ≤ (S.filter (fun w => E (e i).1 w)).card) :
    ∃ j : Fin r, E (e i).1 (e j).1 ∧ i.1 + d ≤ j.1 := by
  let outIdx : Finset (Fin r) := univ.filter (fun j => E (e i).1 (e j).1)
  have hcard : (S.filter (fun w => E (e i).1 w)).card = outIdx.card := by
    refine card_bij (fun w hw => e.symm ⟨w, (mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw
      simp only [outIdx, mem_filter, mem_univ, true_and]
      have hval : (e (e.symm ⟨w, (mem_filter.mp hw).1⟩)).1 = w :=
        congrArg Subtype.val (e.apply_symm_apply _)
      rw [hval]; exact (mem_filter.mp hw).2
    · intro w₁ hw₁ w₂ hw₂ heq
      have := congrArg (fun k => (e k).1) heq
      simpa using this
    · intro j hj
      exact ⟨(e j).1, mem_filter.mpr ⟨(e j).2, (mem_filter.mp hj).2⟩, by simp⟩
  have hne : outIdx.Nonempty := card_pos.mp (by omega)
  let jMax := outIdx.max' hne
  have hjMax_mem : jMax ∈ outIdx := max'_mem outIdx hne
  have hsub : outIdx.image Fin.val ⊆ Icc (i.1 + 1) jMax.1 := by
    intro n hn
    rcases mem_image.mp hn with ⟨t, ht, rfl⟩
    have hlt := htopo i t (mem_filter.mp ht).2
    have hle : t ≤ jMax := le_max' outIdx t ht
    exact mem_Icc.mpr ⟨by omega, hle⟩
  have himg_card : (outIdx.image Fin.val).card = outIdx.card :=
    card_image_of_injective outIdx Fin.val_injective
  have hle_icc : outIdx.card ≤ (Icc (i.1 + 1) jMax.1).card := by
    rw [← himg_card]; exact card_le_card hsub
  rw [Nat.card_Icc] at hle_icc
  have hlt_ij : i.1 < jMax.1 := htopo i jMax (mem_filter.mp hjMax_mem).2
  refine ⟨jMax, (mem_filter.mp hjMax_mem).2, by omega⟩

omit [DecidableEq V] in
/-- General `L`-step ascending greedy chain bound: given a starting vertex `i₀` and step sizes
    `δ 0, …, δ (L - 1)`, reaches an index `≥ i₀ + ∑ t < L, δ t` (hence `≤ r − 1`). -/
lemma greedy_chain_bound {E : V → V → Prop} {S : Finset V} {r : ℕ}
    (e : Fin r ≃ {x // x ∈ S})
    (P : ℕ → Fin r → Prop) (δ : ℕ → ℕ) (L : ℕ) (i₀ : Fin r)
    (hinit : P 0 i₀)
    (hstep : ∀ t < L, ∀ i : Fin r, P t i →
      ∃ j : Fin r, E (e i).1 (e j).1 ∧ i.1 + δ t ≤ j.1 ∧ P (t + 1) j) :
    ∃ iL : Fin r, i₀.1 + ∑ t ∈ range L, δ t ≤ iL.1 ∧ P L iL := by
  induction L with
  | zero => exact ⟨i₀, by simp, hinit⟩
  | succ L ih =>
    rcases ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht)) with ⟨iL, hle, hPL⟩
    rcases hstep L (Nat.lt_succ_self L) iL hPL with ⟨iNext, _, hstep_le, hPNext⟩
    refine ⟨iNext, ?_, hPNext⟩
    rw [sum_range_succ]
    omega

end AcyclicOrder

/-! ### 3. Pure-`ℕ` Capped Pascal Recurrence Engine (Zero Lookup Tables!) -/

section PascalEngine

/-- **Capped Pascal Recurrence — Height 1:**
    If `1 ≤ c 0 d` for `d ≥ 1` and `min Z₀ (c 1 (d - 1) + c 0 (d - 1)) ≤ c 1 d`, then
    `min Z₀ (d - 1) ≤ c 1 d` for all `d ≥ 1`. -/
lemma pascal_h1 {c : ℕ → ℕ → ℕ} {Z₀ : ℕ}
    (h0 : ∀ d, 1 ≤ d → 1 ≤ c 0 d)
    (hrec : ∀ d, 1 ≤ d → min Z₀ (c 1 (d - 1) + c 0 (d - 1)) ≤ c 1 d) :
    ∀ d, 1 ≤ d → min Z₀ (d - 1) ≤ c 1 d := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro _
    cases d with
    | zero => simp
    | succ d' =>
      have hprev := ih (by omega)
      have hstep := hrec (d' + 2) (by omega)
      have h0' := h0 (d' + 1) (by omega)
      rw [show d' + 1 + 1 = d' + 2 from rfl]
      rw [show d' + 2 - 1 = d' + 1 from rfl] at hstep ⊢
      rw [show d' + 1 - 1 = d' from rfl] at hprev
      omega

/-- **Capped Pascal Recurrence — Height 2:**
    If `c 1` satisfies `min Zmin (d - 1) ≤ c 1 d` (all `d ≥ 1`), `c 2` satisfies
    `min Z₁ (c 2 (d - 1) + c 1 (d - 1)) ≤ c 2 d` (all `d ≥ 1`), and EVERY `d ≤ D` has either
    `d - 1 ≤ Zmin` or `Z₁ = Zmin`, then `min Z₁ ((d - 1) * (d - 2) / 2) ≤ c 2 d` for all `1 ≤ d ≤ D`. -/
lemma pascal_h2 {c : ℕ → ℕ → ℕ} {Zmin Z₁ D : ℕ}
    (h1 : ∀ d, 1 ≤ d → min Zmin (d - 1) ≤ c 1 d)
    (hrec : ∀ d, 1 ≤ d → min Z₁ (c 2 (d - 1) + c 1 (d - 1)) ≤ c 2 d)
    (hcap : D - 1 ≤ Zmin ∨ Z₁ = Zmin) :
    ∀ d, 1 ≤ d → d ≤ D → min Z₁ ((d - 1) * (d - 2) / 2) ≤ c 2 d := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro _ hdD
    cases d with
    | zero => simp
    | succ d' =>
      have hprev := ih (by omega) (by omega)
      have hstep := hrec (d' + 2) (by omega)
      have h1' := h1 (d' + 1) (by omega)
      rw [show d' + 1 + 1 = d' + 2 from rfl]
      rw [show d' + 2 - 1 = d' + 1 from rfl] at hstep ⊢
      rw [show d' + 2 - 2 = d' from rfl]
      rw [show d' + 1 - 1 = d' from rfl, show d' + 1 - 2 = d' - 1 from rfl] at hprev
      rw [show d' + 1 - 1 = d' from rfl] at h1'
      have htri : d' * (d' - 1) / 2 + d' = (d' + 1) * d' / 2 := by
        have heven : 2 ∣ d' * (d' - 1) := by
          rcases Nat.even_or_odd d' with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m - 1), by ring⟩
          · refine ⟨(2 * m + 1) * m, ?_⟩
            have : 2 * m + 1 - 1 = 2 * m := by omega
            rw [this]; ring
        have hsum : d' * (d' - 1) + 2 * d' = (d' + 1) * d' := by
          cases d' with
          | zero => simp
          | succ d'' => rw [Nat.add_sub_cancel]; ring
        omega
      rcases hcap with hle | heq
      · have h1_eq : d' ≤ c 1 (d' + 1) := by omega
        omega
      · rw [heq] at hprev hstep ⊢
        by_cases hd'Z : d' ≤ Zmin
        · have h1_eq : d' ≤ c 1 (d' + 1) := by omega
          omega
        · have h1_eq : Zmin ≤ c 1 (d' + 1) := by omega
          omega

/-- **Saturation Propagation:** Once `Zmin ≤ c h d₀`, every subsequent layer `h + p` with cap
    `≥ Zmin` saturates to `≥ Zmin` at step `d₀ + p`. -/
lemma pascal_propagate {c : ℕ → ℕ → ℕ} {Z : ℕ → ℕ} {g Zmin : ℕ}
    (hZ : ∀ h < g, Zmin ≤ Z h)
    (hrec : ∀ h < g, ∀ d, 1 ≤ d → min (Z h) (c (h + 1) (d - 1) + c h (d - 1)) ≤ c (h + 1) d)
    {h d₀ : ℕ} (hsat : Zmin ≤ c h d₀) :
    ∀ p, h + p ≤ g → Zmin ≤ c (h + p) (d₀ + p) := by
  intro p
  induction p with
  | zero => intro _; simpa using hsat
  | succ p ih =>
    intro hle
    have hprev := ih (by omega)
    have hstep := hrec (h + p) (by omega) (d₀ + p + 1) (by omega)
    have hZp := hZ (h + p) (by omega)
    rw [show h + (p + 1) = h + p + 1 by omega, show d₀ + (p + 1) = d₀ + p + 1 by omega]
    rw [Nat.add_sub_cancel] at hstep
    omega

/-- **Final-Layer Two-Step Saturation:** If `c` is monotone in `d`, `Zmin ≤ c (g - 1) d₁`, and
    `d₁ + 2 ≤ d`, then `min (Z (g - 1)) (2 * Zmin) ≤ c g d`. -/
lemma pascal_final_two_steps {c : ℕ → ℕ → ℕ} {Z : ℕ → ℕ} {g Zmin d₁ d : ℕ}
    (hg : 1 ≤ g)
    (hmono : ∀ h ≤ g, ∀ a b, a ≤ b → c h a ≤ c h b)
    (hrec : ∀ h < g, ∀ m, 1 ≤ m → min (Z h) (c (h + 1) (m - 1) + c h (m - 1)) ≤ c (h + 1) m)
    (hsat : Zmin ≤ c (g - 1) d₁) (hd : d₁ + 2 ≤ d) :
    min (Z (g - 1)) (2 * Zmin) ≤ c g d := by
  have h1 := hrec (g - 1) (by omega) (d₁ + 1) (by omega)
  have h2 := hrec (g - 1) (by omega) (d₁ + 2) (by omega)
  have hg_eq : g - 1 + 1 = g := by omega
  rw [hg_eq, Nat.add_sub_cancel] at h1
  rw [hg_eq, show d₁ + 2 - 1 = d₁ + 1 from rfl] at h2
  have hsat2 : Zmin ≤ c (g - 1) (d₁ + 1) := le_trans hsat (hmono (g - 1) (by omega) d₁ (d₁ + 1) (by omega))
  have hm := hmono g (le_refl g) (d₁ + 2) d hd
  omega

/-- **Master Symbolic Pascal Bound (ALL `q ≥ 6`, ALL `1 ≤ r ≤ 2q − 4`, ALL `2 ≤ g ≤ ⌊q/2⌋ − 1`):**
    Under the capped Pascal recurrence with `Zmin := min r (q - 1)`, `Zmin ≤ Z h ≤ r` for all `h < g`,
    and `Z h = r` whenever `r < q - 1`:
    1. For ALL `2 ≤ g ≤ q / 2 - 1`: `Z (g - 1) ≤ c g q`.
    2. For ALL `2 ≤ g ≤ q / 2 - 2` (needed when `j ≥ 2`): `Z (g - 1) ≤ c g (q - 1)` AND `q - 2 ≤ c 1 (q - 1)` (actually `min Zmin (q - 2) ≤ c (g - 1) (q - 1)`). -/
lemma pascal_master_sat {c : ℕ → ℕ → ℕ} {Z : ℕ → ℕ} {q r g : ℕ}
    (hq : 6 ≤ q) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q - 4)
    (hg2 : 2 ≤ g) (hgb : g ≤ q / 2 - 1)
    (h0 : ∀ d, 1 ≤ d → 1 ≤ c 0 d)
    (hmono : ∀ h ≤ g, ∀ a b, a ≤ b → c h a ≤ c h b)
    (hZlo : ∀ h < g, min r (q - 1) ≤ Z h)
    (hZhi : ∀ h < g, Z h ≤ r)
    (hrec : ∀ h < g, ∀ d, 1 ≤ d → min (Z h) (c (h + 1) (d - 1) + c h (d - 1)) ≤ c (h + 1) d) :
    Z (g - 1) ≤ c g q ∧
      (g ≤ q / 2 - 2 → Z (g - 1) ≤ c g (q - 1) ∧ min r (q - 2) ≤ c (g - 1) (q - 1)) := by
  set Zmin := min r (q - 1)
  have h1 : ∀ d, 1 ≤ d → min Zmin (d - 1) ≤ c 1 d := by
    intro d hd
    have hZ0 := hZlo 0 (by omega)
    have h := pascal_h1 (Z₀ := Z 0) h0 (fun m hm => hrec 0 (by omega) m hm) d hd
    omega
  have hcap : q - 1 ≤ Zmin ∨ Z 1 = Zmin := by
    by_cases hrq : q - 1 ≤ r
    · left; omega
    · right
      have hlo := hZlo 1 (by omega)
      have hhi := hZhi 1 (by omega)
      omega
  have h2 : ∀ d, 1 ≤ d → d ≤ q → min (Z 1) ((d - 1) * (d - 2) / 2) ≤ c 2 d :=
    pascal_h2 h1 (fun m hm => hrec 1 (by omega) m hm) hcap
  have h2Zmin : Z (g - 1) ≤ 2 * Zmin := by
    have hhi := hZhi (g - 1) (by omega)
    omega
  constructor
  · -- Part 1: Z (g - 1) ≤ c g q for ALL 2 ≤ g ≤ q / 2 - 1
    by_cases hg_eq2 : g = 2
    · subst hg_eq2
      rw [show 2 - 1 = 1 from rfl]
      have h2q := h2 q (by omega) (le_refl q)
      have hquad : 2 * r ≤ (q - 1) * (q - 2) := by
        obtain ⟨t, rfl⟩ : ∃ t, q = t + 6 := ⟨q - 6, by omega⟩
        have h1' : t + 6 - 1 = t + 5 := by omega
        have h2' : t + 6 - 2 = t + 4 := by omega
        have hr2' : r ≤ 2 * t + 8 := by omega
        rw [h1', h2']
        nlinarith
      have hhi := hZhi 1 (by omega)
      omega
    · have hg3 : 3 ≤ g := by omega
      have hq8 : 8 ≤ q := by omega
      by_cases hq_eq8 : q = 8
      · have hg_is3 : g = 3 := by omega
        subst hq_eq8 hg_is3
        have h2_6 := h2 6 (by omega) (by omega)
        have hZ1 := hZlo 1 (by omega)
        have hsat2 : Zmin ≤ c 2 6 := by omega
        have hfin := pascal_final_two_steps (g := 3) (Zmin := Zmin) (d₁ := 6) (d := 8)
          (by omega) hmono hrec hsat2 (by omega)
        omega
      · have hq9 : 9 ≤ q := by omega
        set d₀ := (q + 1) / 2 + 1
        have hd₀_ge : 1 ≤ d₀ := by omega
        have hd₀_le : d₀ ≤ q := by omega
        have htri_d₀ : q - 1 ≤ (d₀ - 1) * (d₀ - 2) / 2 := by
          set m := (q + 1) / 2
          have hm5 : 5 ≤ m := by omega
          have hm2 : q ≤ 2 * m := by omega
          have heq1 : d₀ - 1 = m := by omega
          have heq2 : d₀ - 2 = m - 1 := by omega
          rw [heq1, heq2]
          have hmul : 2 * (q - 1) ≤ m * (m - 1) := by
            obtain ⟨t, ht⟩ : ∃ t, m = t + 5 := ⟨m - 5, by omega⟩
            have hq_le : 2 * (q - 1) ≤ 4 * t + 18 := by omega
            rw [ht, show t + 5 - 1 = t + 4 by omega]
            nlinarith
          omega
        have h2_d0 := h2 d₀ hd₀_ge hd₀_le
        have hZ1 := hZlo 1 (by omega)
        have hsat2 : Zmin ≤ c 2 d₀ := by omega
        have hsat_gm1 := pascal_propagate hZlo hrec hsat2 (g - 3) (by omega)
        have hidx : 2 + (g - 3) = g - 1 := by omega
        rw [hidx] at hsat_gm1
        have hd1_le : d₀ + (g - 3) + 2 ≤ q := by omega
        have hfin := pascal_final_two_steps (g := g) (Zmin := Zmin) (d₁ := d₀ + (g - 3)) (d := q)
          (by omega) hmono hrec hsat_gm1 hd1_le
        omega
  · -- Part 2: g ≤ q / 2 - 2 ⇒ Z (g - 1) ≤ c g (q - 1) ∧ min r (q - 2) ≤ c (g - 1) (q - 1)
    intro hgb2
    have hq8 : 8 ≤ q := by omega
    by_cases hg_eq2 : g = 2
    · subst hg_eq2
      rw [show 2 - 1 = 1 from rfl]
      have h2qm1 := h2 (q - 1) (by omega) (by omega)
      have hquad : 2 * r ≤ (q - 2) * (q - 3) := by
        obtain ⟨t, rfl⟩ : ∃ t, q = t + 8 := ⟨q - 8, by omega⟩
        have h1' : t + 8 - 2 = t + 6 := by omega
        have h2' : t + 8 - 3 = t + 5 := by omega
        have hr2' : r ≤ 2 * t + 12 := by omega
        rw [h1', h2']
        nlinarith
      have hhi := hZhi 1 (by omega)
      have h1qm1 := h1 (q - 1) (by omega)
      refine ⟨?_, ?_⟩
      · have heq1 : q - 1 - 1 = q - 2 := by omega
        have heq2 : q - 1 - 2 = q - 3 := by omega
        rw [heq1, heq2] at h2qm1
        omega
      · have heq1 : q - 1 - 1 = q - 2 := by omega
        rw [heq1] at h1qm1
        omega
    · have hg3 : 3 ≤ g := by omega
      have hq10 : 10 ≤ q := by omega
      set d₀ := (q + 1) / 2 + 1
      have htri_d₀ : q - 1 ≤ (d₀ - 1) * (d₀ - 2) / 2 := by
        set m := (q + 1) / 2
        have hm5 : 5 ≤ m := by omega
        have hm2 : q ≤ 2 * m := by omega
        have heq1 : d₀ - 1 = m := by omega
        have heq2 : d₀ - 2 = m - 1 := by omega
        rw [heq1, heq2]
        have hmul : 2 * (q - 1) ≤ m * (m - 1) := by
          obtain ⟨t, ht⟩ : ∃ t, m = t + 5 := ⟨m - 5, by omega⟩
          have hq_le : 2 * (q - 1) ≤ 4 * t + 18 := by omega
          rw [ht, show t + 5 - 1 = t + 4 by omega]
          nlinarith
        omega
      have h2_d0 := h2 d₀ (by omega) (by omega)
      have hZ1 := hZlo 1 (by omega)
      have hsat2 : Zmin ≤ c 2 d₀ := by omega
      have hsat_gm1 := pascal_propagate hZlo hrec hsat2 (g - 3) (by omega)
      have hidx : 2 + (g - 3) = g - 1 := by omega
      rw [hidx] at hsat_gm1
      have hd1_le : d₀ + (g - 3) + 2 ≤ q - 1 := by omega
      have hfin := pascal_final_two_steps (g := g) (Zmin := Zmin) (d₁ := d₀ + (g - 3)) (d := q - 1)
        (by omega) hmono hrec hsat_gm1 hd1_le
      have hgm1_qm1 := le_trans hsat_gm1 (hmono (g - 1) (by omega) (d₀ + (g - 3)) (q - 1) (by omega))
      exact ⟨by omega, by omega⟩

end PascalEngine

/-! ### 4. Theorem 1: `NAD-EXACT` (All `q ≥ 6`, All `1 ≤ r ≤ 2q − 4`, All `2 ≤ k ≤ ⌊q/2⌋ + 1`) -/

section NADExact

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Earlier BFS layers strictly before layer `s`: `L_{<s} = ⋃_{1 ≤ j < s} L_j(v)`. -/
def earlierLayers (E : V → V → Prop) (v : V) (s : ℕ) : Finset V :=
  (Icc 1 (s - 1)).biUnion (bfsLayer E v)

/-- Number of back-arcs leaving `y` to `L_{<s}`. -/
def backDeg (E : V → V → Prop) (v : V) (s : ℕ) (y : V) : ℕ :=
  ((earlierLayers E v s).filter (fun u => E y u)).card

/-- Back-arc senders in layer `L_s(v)`. -/
def suppBack (E : V → V → Prop) (v : V) (s : ℕ) : Finset V :=
  (bfsLayer E v s).filter (fun y => 1 ≤ backDeg E v s y)

/-- Zero-back-arc vertices `Z_s = L_s(v) \ supp(B_s)`. -/
def zeroBack (E : V → V → Prop) (v : V) (s : ℕ) : Finset V :=
  bfsLayer E v s \ suppBack E v s

/-- Total back-arc count `B_s = ∑_{y ∈ L_s} b(y)`. -/
def backArcCount (E : V → V → Prop) (v : V) (s : ℕ) : ℕ :=
  ∑ y ∈ bfsLayer E v s, backDeg E v s y

lemma earlierLayers_one (E : V → V → Prop) (v : V) : earlierLayers E v 1 = ∅ := by
  simp [earlierLayers]

lemma backDeg_one (E : V → V → Prop) (v : V) (y : V) : backDeg E v 1 y = 0 := by
  simp [backDeg, earlierLayers_one]

lemma suppBack_one (E : V → V → Prop) (v : V) : suppBack E v 1 = ∅ := by
  ext y; simp [suppBack, backDeg_one]

lemma backArcCount_one (E : V → V → Prop) (v : V) : backArcCount E v 1 = 0 := by
  simp [backArcCount, backDeg_one]

lemma suppBack_card_le_backArcCount (E : V → V → Prop) (v : V) (s : ℕ) :
    (suppBack E v s).card ≤ backArcCount E v s := by
  calc (suppBack E v s).card
      = ∑ _y ∈ suppBack E v s, 1 := by rw [sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ y ∈ suppBack E v s, backDeg E v s y :=
        sum_le_sum (fun y hy => (mem_filter.mp hy).2)
    _ ≤ ∑ y ∈ bfsLayer E v s, backDeg E v s y :=
        sum_le_sum_of_subset (filter_subset _ _)

lemma zeroBack_card_add_suppBack (E : V → V → Prop) (v : V) (s : ℕ) :
    (zeroBack E v s).card + (suppBack E v s).card = (bfsLayer E v s).card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

lemma backDeg_eq_zero_of_mem_zeroBack {E : V → V → Prop} {v : V} {s : ℕ} {y : V}
    (hy : y ∈ zeroBack E v s) : backDeg E v s y = 0 := by
  have h1 := mem_sdiff.mp hy
  by_contra hne
  exact h1.2 (mem_filter.mpr ⟨h1.1, by omega⟩)

/-- If `y ∈ L_s(v)` has `backDeg E v s y = 0` and `s + 1 ≤ q`, then all out-neighbors of `y`
    lie in `L_s(v) ∪ L_{s+1}(v)`. -/
lemma outN_sub_pair_of_backDeg_zero {E : V → V → Prop} {q : ℕ} (hfree : ShortFree E q) (v : V)
    {s : ℕ} (hs1 : 1 ≤ s) (hsq : s + 1 ≤ q) {y : V}
    (hy : y ∈ bfsLayer E v s) (hb : backDeg E v s y = 0) :
    outN E y ⊆ bfsLayer E v s ∪ bfsLayer E v (s + 1) := by
  intro w hw
  have hsub := bfsLayer_out_sub hfree v hs1 hsq hy hw
  rcases mem_biUnion.mp hsub with ⟨t, ht, hwt⟩
  rcases mem_Icc.mp ht with ⟨ht1, hts⟩
  by_cases hlt : t ≤ s - 1
  · have hmem : w ∈ (earlierLayers E v s).filter (fun u => E y u) :=
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht1, hlt⟩, hwt⟩, (mem_filter.mp hw).2⟩
    have hpos : 0 < backDeg E v s y := card_pos.mpr ⟨w, hmem⟩
    omega
  · have hcases : t = s ∨ t = s + 1 := by omega
    rcases hcases with rfl | rfl
    · exact mem_union_left _ hwt
    · exact mem_union_right _ hwt

/-- If `y ∈ L_s(v)` has `b = 0` and misses a subset `M ⊆ L_{s+1}(v)` while `|L_{s+1}(v)| = r`,
    then `|N⁺_{L_s}(y)| ≥ |M|`. -/
lemma outDeg_sameLayer_ge_missed {E : V → V → Prop} {q r : ℕ} (hfree : ShortFree E q)
    (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    {s : ℕ} (hs1 : 1 ≤ s) (hsq : s + 1 ≤ q)
    (hcard_next : (bfsLayer E v (s + 1)).card = r)
    {y : V} (hy : y ∈ bfsLayer E v s) (hb : backDeg E v s y = 0)
    {M : Finset V} (hM_sub : M ⊆ bfsLayer E v (s + 1))
    (hM_miss : ∀ z ∈ M, ¬ E y z) :
    M.card ≤ ((bfsLayer E v s).filter (fun w => E y w)).card := by
  have hout := outN_sub_pair_of_backDeg_zero hfree v hs1 hsq hy hb
  have hsub : outN E y ⊆
      (bfsLayer E v s).filter (fun w => E y w) ∪ (bfsLayer E v (s + 1) \ M) := by
    intro w hw
    have hyw : E y w := (mem_filter.mp hw).2
    rcases mem_union.mp (hout hw) with hs_mem | hnext_mem
    · exact mem_union_left _ (mem_filter.mpr ⟨hs_mem, hyw⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hnext_mem, fun hM => hM_miss w hM hyw⟩)
  have hdisj : Disjoint ((bfsLayer E v s).filter (fun w => E y w)) (bfsLayer E v (s + 1) \ M) :=
    (bfsLayer_disj E v (i := s) (j := s + 1) (by omega)).mono (filter_subset _ _) sdiff_subset
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_sdiff, inter_eq_left.mpr hM_sub, hcard_next] at hle
  have hdeg := hmin y
  have hMle : M.card ≤ r := by rw [← hcard_next]; exact card_le_card hM_sub
  omega

/-- The four-part induction invariant `NADInv E v q r s` at layer `s`. -/
def NADInv (E : V → V → Prop) (v : V) (q r s : ℕ) : Prop :=
  -- (1) No skip-back from L_s to L_j (1 ≤ j ≤ s - 2)
  (∀ j ∈ Icc 1 (s - 2), ∀ w ∈ bfsLayer E v s, ∀ u ∈ bfsLayer E v j, ¬ E w u) ∧
  -- (2) Sources only: back-arc senders in L_s have d⁻_{L_s} = 0
  (∀ y ∈ suppBack E v s, ∀ y₁ ∈ bfsLayer E v s, ¬ E y₁ y) ∧
  -- (3) No 2-step back-chains: if s ≥ 2, back-arc senders in L_{s-1} have d⁻_{L_s} = 0
  (2 ≤ s → ∀ y ∈ suppBack E v (s - 1), ∀ w ∈ bfsLayer E v s, ¬ E w y) ∧
  -- (4) Constant back-arc cap: B_s ≤ r + 1 - q
  (backArcCount E v s ≤ r + 1 - q)

/-- **Step D (Zero Skip-Back via Capped Pascal's Triangle):**
    Assuming `NADInv` holds for all `1 ≤ t < s` (`s ≤ q / 2`), NO arc leaves `L_s` to `L_j`
    for any `1 ≤ j ≤ s - 2`. -/
lemma nad_stepD_no_skip {E : V → V → Prop} {q r s : ℕ}
    (hq : 6 ≤ q) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q - 4) (hsb : s ≤ q / 2)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ t ∈ Icc 1 s, (bfsLayer E v t).card = r)
    (hacyc : ∀ t ∈ Icc 1 (s - 1), AcyclicOn E (bfsLayer E v t))
    (hIH : ∀ t, 1 ≤ t → t < s → NADInv E v q r t) :
    ∀ j ∈ Icc 1 (s - 2), ∀ w ∈ bfsLayer E v s, ∀ u ∈ bfsLayer E v j, ¬ E w u := by
  intro j hj w hw u hu hwu
  rcases mem_Icc.mp hj with ⟨hj1, hjs2⟩
  set g := s - j with hg_def
  have hg2 : 2 ≤ g := by omega
  have hgb : g ≤ q / 2 - 1 := by omega
  -- Define F_d^(t) = {y ∈ L_t : ReachPosLe E d y u} and capped counts c(h, d) at layer t = s - h
  let F : ℕ → ℕ → Finset V := fun t d =>
    (bfsLayer E v t).filter (fun y => ReachPosLe E d y u)
  let Zset : ℕ → Finset V := fun h => zeroBack E v (s - 1 - h)
  let Z : ℕ → ℕ := fun h => (Zset h).card
  let c : ℕ → ℕ → ℕ := fun h d =>
    if h = 0 then (F s d).card else (F (s - h) d ∩ zeroBack E v (s - h)).card
  have hc0 : ∀ d, 1 ≤ d → 1 ≤ c 0 d := by
    intro d hd1
    simp only [c, ↓reduceIte]
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, ⟨1, le_refl 1, hd1, reachExact_one_iff.mpr hwu⟩⟩⟩
  have hmono : ∀ h ≤ g, ∀ a b, a ≤ b → c h a ≤ c h b := by
    intro h _ a b hab
    dsimp only [c]
    split_ifs
    · exact card_le_card (fun y hy =>
        mem_filter.mpr ⟨(mem_filter.mp hy).1, reachPosLe_mono_len hab (mem_filter.mp hy).2⟩)
    · exact card_le_card (fun y hy => by
        rcases mem_inter.mp hy with ⟨hyF, hyZ⟩
        exact mem_inter.mpr ⟨mem_filter.mpr
          ⟨(mem_filter.mp hyF).1, reachPosLe_mono_len hab (mem_filter.mp hyF).2⟩, hyZ⟩)
  have hZlo : ∀ h < g, min r (q - 1) ≤ Z h := by
    intro h hhg
    have ht1 : 1 ≤ s - 1 - h := by omega
    have hts : s - 1 - h < s := by omega
    have hcard_t := hsize (s - 1 - h) (mem_Icc.mpr ⟨ht1, by omega⟩)
    have hB := (hIH (s - 1 - h) ht1 hts).2.2.2
    have hsupp := suppBack_card_le_backArcCount E v (s - 1 - h)
    have hadd := zeroBack_card_add_suppBack E v (s - 1 - h)
    dsimp only [Z, Zset]
    omega
  have hZhi : ∀ h < g, Z h ≤ r := by
    intro h hhg
    have ht1 : 1 ≤ s - 1 - h := by omega
    have hcard_t := hsize (s - 1 - h) (mem_Icc.mpr ⟨ht1, by omega⟩)
    have hadd := zeroBack_card_add_suppBack E v (s - 1 - h)
    dsimp only [Z, Zset]
    omega
  -- Key 5-line Pascal recurrence: min (Z h) (c (h+1) (d-1) + c h (d-1)) ≤ c (h+1) d
  have hrec : ∀ h < g, ∀ d, 1 ≤ d → min (Z h) (c (h + 1) (d - 1) + c h (d - 1)) ≤ c (h + 1) d := by
    intro h hhg d hd1
    set t := s - 1 - h with ht_def
    have ht1 : 1 ≤ t := by omega
    have hts : t < s := by omega
    have ht_succ : t + 1 = s - h := by omega
    have ht_eq : s - (h + 1) = t := by omega
    have hch1 : c (h + 1) d = (F t d ∩ zeroBack E v t).card := by
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, ht_eq]
    have hch1_prev : c (h + 1) (d - 1) = (F t (d - 1) ∩ zeroBack E v t).card := by
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, ht_eq]
    rw [hch1, hch1_prev]
    let Bad := zeroBack E v t \ F t d
    by_cases hBad_empty : Bad = ∅
    · have hsubZ : zeroBack E v t ⊆ F t d ∩ zeroBack E v t := by
        intro y hy
        refine mem_inter.mpr ⟨?_, hy⟩
        by_contra hnot
        have : y ∈ Bad := mem_sdiff.mpr ⟨hy, hnot⟩
        rw [hBad_empty] at this
        exact notMem_empty y this
      have hge : Z h ≤ (F t d ∩ zeroBack E v t).card := by
        dsimp only [Z, Zset]; rw [← ht_def]; exact card_le_card hsubZ
      exact le_trans (min_le_left _ _) hge
    · have hBad_ne : Bad.Nonempty := nonempty_iff_ne_empty.mpr hBad_empty
      have hBad_sub : Bad ⊆ bfsLayer E v t := sdiff_subset.trans sdiff_subset
      have hacyc_t := hacyc t (mem_Icc.mpr ⟨ht1, by omega⟩)
      rcases exists_sink_of_acyclic hBad_sub hacyc_t hBad_ne with ⟨y0, hy0_Bad, hy0_sink⟩
      have hy0_Z : y0 ∈ zeroBack E v t := (mem_sdiff.mp hy0_Bad).1
      have hy0_notF : y0 ∉ F t d := (mem_sdiff.mp hy0_Bad).2
      have hy0_L : y0 ∈ bfsLayer E v t := (mem_sdiff.mp hy0_Z).1
      have hy0_b0 : backDeg E v t y0 = 0 := backDeg_eq_zero_of_mem_zeroBack hy0_Z
      -- Missed set M ⊆ L_{t+1} of size c h (d - 1)
      let M : Finset V :=
        if h = 0 then F s (d - 1) else F (s - h) (d - 1) ∩ zeroBack E v (s - h)
      have hM_card : M.card = c h (d - 1) := by dsimp only [M, c]; split_ifs <;> rfl
      have hM_sub : M ⊆ bfsLayer E v (t + 1) := by
        dsimp only [M]
        split_ifs with hh0
        · rw [ht_succ, hh0, Nat.sub_zero]; exact filter_subset _ _
        · rw [ht_succ]; exact inter_subset_left.trans (filter_subset _ _)
      have hM_miss : ∀ z ∈ M, ¬ E y0 z := by
        intro z hz hy0z
        have hzF : ReachPosLe E (d - 1) z u := by
          dsimp only [M] at hz
          split_ifs at hz
          · exact (mem_filter.mp hz).2
          · exact (mem_filter.mp (mem_inter.mp hz).1).2
        have hreach : ReachPosLe E d y0 u := by
          have := reachPosLe_prepend hy0z hzF
          rwa [Nat.sub_add_cancel hd1] at this
        exact hy0_notF (mem_filter.mpr ⟨hy0_L, hreach⟩)
      have hcard_next : (bfsLayer E v (t + 1)).card = r :=
        hsize (t + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hout_ge : c h (d - 1) ≤ ((bfsLayer E v t).filter (fun z => E y0 z)).card := by
        rw [← hM_card]
        exact outDeg_sameLayer_ge_missed hfree hmin v ht1 (by omega) hcard_next hy0_L hy0_b0 hM_sub hM_miss
      -- All out-neighbors of y0 in L_t lie in (F t d ∩ Z_t) \ (F t (d - 1) ∩ Z_t)!
      have hZ_outclosed : ∀ z ∈ bfsLayer E v t, E y0 z → z ∈ zeroBack E v t := by
        intro z hzL hy0z
        refine mem_sdiff.mpr ⟨hzL, ?_⟩
        intro hz_supp
        exact (hIH t ht1 hts).2.1 z hz_supp y0 hy0_L hy0z
      have hout_sub_diff :
          (bfsLayer E v t).filter (fun z => E y0 z) ⊆
            (F t d ∩ zeroBack E v t) \ (F t (d - 1) ∩ zeroBack E v t) := by
        intro z hz
        rcases mem_filter.mp hz with ⟨hzL, hy0z⟩
        have hzZ : z ∈ zeroBack E v t := hZ_outclosed z hzL hy0z
        have hzF : z ∈ F t d := by
          by_contra hnot
          exact hy0_sink z (mem_sdiff.mpr ⟨hzZ, hnot⟩) hy0z
        have hz_not_prev : z ∉ F t (d - 1) := by
          intro hprev
          have hreach := reachPosLe_prepend hy0z (mem_filter.mp hprev).2
          rw [Nat.sub_add_cancel hd1] at hreach
          exact hy0_notF (mem_filter.mpr ⟨hy0_L, hreach⟩)
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzF, hzZ⟩, fun hm => hz_not_prev (mem_inter.mp hm).1⟩
      have hprev_sub : F t (d - 1) ∩ zeroBack E v t ⊆ F t d ∩ zeroBack E v t := fun z hz => by
        rcases mem_inter.mp hz with ⟨hz1, hz2⟩
        exact mem_inter.mpr ⟨mem_filter.mpr
          ⟨(mem_filter.mp hz1).1, reachPosLe_mono_len (Nat.sub_le d 1) (mem_filter.mp hz1).2⟩, hz2⟩
      have hdiff_le := card_le_card hout_sub_diff
      rw [card_sdiff, inter_eq_left.mpr hprev_sub] at hdiff_le
      have hle_prev := card_le_card hprev_sub
      exact le_trans (min_le_right _ _) (by omega)
  -- Apply Master Symbolic Pascal Bound!
  have hmaster := pascal_master_sat hq hr1 hr2 hg2 hgb hc0 hmono hZlo hZhi hrec
  -- Split on Subcase D1 (u ∈ Z_j) vs Subcase D2 (u ∉ Z_j)
  have hj_idx : s - 1 - (g - 1) = j := by omega
  have hj_idx2 : s - g = j := by omega
  by_cases huZ : u ∈ zeroBack E v j
  · -- Subcase D1: u ∈ Z_j, yet u ∉ F_q^(j) by q-freeness ⇒ c g q ≤ |Z_j| - 1, contradicting Z (g - 1) ≤ c g q!
    have hsat := hmaster.1
    have hZeq : Z (g - 1) = (zeroBack E v j).card := by dsimp only [Z, Zset]; rw [hj_idx]
    have hceq : c g q = (F j q ∩ zeroBack E v j).card := by
      have hg0 : g ≠ 0 := by omega
      simp only [c, hg0, ↓reduceIte, hj_idx2]
    have hu_not_F : u ∉ F j q := by
      intro huF
      rcases (mem_filter.mp huF).2 with ⟨m, hm1, hmq, hreach⟩
      exact hfree m hm1 hmq u hreach
    have hsub_erase : F j q ∩ zeroBack E v j ⊆ (zeroBack E v j).erase u := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hzF, hzZ⟩
      refine mem_erase.mpr ⟨?_, hzZ⟩
      rintro rfl; exact hu_not_F hzF
    have hlt := card_le_card hsub_erase
    rw [card_erase_of_mem huZ] at hlt
    have hZpos : 1 ≤ (zeroBack E v j).card := card_pos.mpr ⟨u, huZ⟩
    rw [hZeq, hceq] at hsat
    omega
  · -- Subcase D2: u ∉ Z_j ⇒ u ∈ supp(B_j), forcing j ≥ 2 and g ≤ q / 2 - 2!
    have hu_supp : u ∈ suppBack E v j := by
      by_contra hnot
      exact huZ (mem_sdiff.mpr ⟨hu, hnot⟩)
    have hj2 : 2 ≤ j := by
      by_contra hjlt
      have hj_is1 : j = 1 := by omega
      rw [hj_is1, suppBack_one] at hu_supp
      exact notMem_empty u hu_supp
    have hgb2 : g ≤ q / 2 - 2 := by omega
    rcases hmaster.2 hgb2 with ⟨hZj_sat, hjp1_sat⟩
    have hZeq : Z (g - 1) = (zeroBack E v j).card := by dsimp only [Z, Zset]; rw [hj_idx]
    have hcg_eq : c g (q - 1) = (F j (q - 1) ∩ zeroBack E v j).card := by
      have hg0 : g ≠ 0 := by omega
      simp only [c, hg0, ↓reduceIte, hj_idx2]
    have hcgm1_eq : c (g - 1) (q - 1) = (F (j + 1) (q - 1) ∩ zeroBack E v (j + 1)).card := by
      have hgm1_ne0 : g - 1 ≠ 0 := by omega
      have hj1_idx : s - (g - 1) = j + 1 := by omega
      simp only [c, hgm1_ne0, ↓reduceIte, hj1_idx]
    rw [hZeq, hcg_eq] at hZj_sat
    rw [hcgm1_eq] at hjp1_sat
    -- Bound b(u) ≤ (r + 1 - q) + 1 - |supp(B_j)|
    have hB_cap := (hIH j hj1 (by omega)).2.2.2
    have hbu_le : backDeg E v j u + (suppBack E v j).card - 1 ≤ r + 1 - q := by
      have herase_sub : (suppBack E v j).erase u ⊆ bfsLayer E v j :=
        (erase_subset _ _).trans (filter_subset _ _)
      have hsum_er : ((suppBack E v j).erase u).card ≤
          ∑ y ∈ (suppBack E v j).erase u, backDeg E v j y := by
        calc ((suppBack E v j).erase u).card
            = ∑ _y ∈ (suppBack E v j).erase u, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ y ∈ (suppBack E v j).erase u, backDeg E v j y :=
              sum_le_sum (fun y hy => (mem_filter.mp (mem_of_mem_erase hy)).2)
      have hsum_supp : backDeg E v j u + ∑ y ∈ (suppBack E v j).erase u, backDeg E v j y =
          ∑ y ∈ suppBack E v j, backDeg E v j y :=
        add_sum_erase _ _ hu_supp
      have hsupp_le : ∑ y ∈ suppBack E v j, backDeg E v j y ≤ backArcCount E v j :=
        sum_le_sum_of_subset (filter_subset _ _)
      have hcard_er : ((suppBack E v j).erase u).card = (suppBack E v j).card - 1 :=
        card_erase_of_mem hu_supp
      omega
    -- u misses F_{q-1}^(j+1) ∩ Z_{j+1} in L_{j+1}, and misses (F_{q-1}^(j) ∩ Z_j) ∪ {u} in L_j!
    have hu_out := bfsLayer_out_sub hfree v hj1 (by omega) hu
    have hsplit : outN E u ⊆
        (earlierLayers E v j).filter (fun z => E u z) ∪
        ((bfsLayer E v j \ insert u (F j (q - 1) ∩ zeroBack E v j)) ∪
         (bfsLayer E v (j + 1) \ (F (j + 1) (q - 1) ∩ zeroBack E v (j + 1)))) := by
      intro z hz
      have huz : E u z := (mem_filter.mp hz).2
      rcases mem_biUnion.mp (hu_out hz) with ⟨t, ht, hzt⟩
      rcases mem_Icc.mp ht with ⟨ht1, htj⟩
      by_cases hlt : t ≤ j - 1
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht1, hlt⟩, hzt⟩, huz⟩)
      · have hcases : t = j ∨ t = j + 1 := by omega
        rcases hcases with rfl | rfl
        · apply mem_union_right
          apply mem_union_left
          refine mem_sdiff.mpr ⟨hzt, ?_⟩
          intro hbad
          rcases mem_insert.mp hbad with hzu | hF
          · subst hzu; exact hfree 1 (le_refl 1) (by omega) z (reachExact_one_iff.mpr huz)
          · exact shortFree_no_edge_of_reachPosLe hfree (t := q - 1) (by omega)
              (mem_filter.mp (mem_inter.mp hF).1).2 huz
        · apply mem_union_right
          apply mem_union_right
          refine mem_sdiff.mpr ⟨hzt, ?_⟩
          intro hF
          exact shortFree_no_edge_of_reachPosLe hfree (t := q - 1) (by omega)
            (mem_filter.mp (mem_inter.mp hF).1).2 huz
    have hcard_out := (hmin u).trans (card_le_card hsplit)
    have hle_union := hcard_out.trans (card_union_le _ _)
    have hle_union2 := card_union_le
      (bfsLayer E v j \ insert u (F j (q - 1) ∩ zeroBack E v j))
      (bfsLayer E v (j + 1) \ (F (j + 1) (q - 1) ∩ zeroBack E v (j + 1)))
    have hsub_j : insert u (F j (q - 1) ∩ zeroBack E v j) ⊆ bfsLayer E v j :=
      insert_subset hu (inter_subset_left.trans (filter_subset _ _))
    have hu_not_in_FjZ : u ∉ F j (q - 1) ∩ zeroBack E v j := fun hm => huZ (mem_inter.mp hm).2
    have hcard_j : (bfsLayer E v j \ insert u (F j (q - 1) ∩ zeroBack E v j)).card =
        r - (1 + (F j (q - 1) ∩ zeroBack E v j).card) := by
      rw [card_sdiff, inter_eq_left.mpr hsub_j, card_insert_of_notMem hu_not_in_FjZ,
        hsize j (mem_Icc.mpr ⟨hj1, by omega⟩)]
      omega
    have hsub_jp1 : F (j + 1) (q - 1) ∩ zeroBack E v (j + 1) ⊆ bfsLayer E v (j + 1) :=
      inter_subset_left.trans (filter_subset _ _)
    have hcard_jp1 : (bfsLayer E v (j + 1) \ (F (j + 1) (q - 1) ∩ zeroBack E v (j + 1))).card =
        r - (F (j + 1) (q - 1) ∩ zeroBack E v (j + 1)).card := by
      rw [card_sdiff, inter_eq_left.mpr hsub_jp1, hsize (j + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)]
    have hadd_j := zeroBack_card_add_suppBack E v j
    rw [hsize j (mem_Icc.mpr ⟨hj1, by omega⟩)] at hadd_j
    have hsupp_pos : 1 ≤ (suppBack E v j).card := card_pos.mpr ⟨u, hu_supp⟩
    have hcard_Fj_le : (F j (q - 1) ∩ zeroBack E v j).card ≤ (zeroBack E v j).card :=
      card_le_card inter_subset_right
    have hcard_Fjp1_le : (F (j + 1) (q - 1) ∩ zeroBack E v (j + 1)).card ≤ r := by
      rw [← hsize (j + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)]; exact card_le_card hsub_jp1
    have hbd_def : ((earlierLayers E v j).filter (fun z => E u z)).card = backDeg E v j u := rfl
    rw [hbd_def] at hle_union
    rw [hcard_j, hcard_jp1] at hle_union2
    omega

/-- **Step A (No 2-Step Back-Chains at Layer `s`):**
    Assuming `NADInv` for `1 ≤ t < s`, every `y ∈ supp(B_{s-1})` has `d⁻_{L_s}(y) = 0`. -/
lemma nad_stepA_no_2step {E : V → V → Prop} {q r s : ℕ}
    (hq : 6 ≤ q) (hr2 : r ≤ 2 * q - 4) (hs2 : 2 ≤ s) (hsb : s ≤ q / 2)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ t ∈ Icc 1 s, (bfsLayer E v t).card = r)
    (hacyc : ∀ t ∈ Icc 1 (s - 1), AcyclicOn E (bfsLayer E v t))
    (hIH : ∀ t, 1 ≤ t → t < s → NADInv E v q r t) :
    ∀ y ∈ suppBack E v (s - 1), ∀ w ∈ bfsLayer E v s, ¬ E w y := by
  intro y hy_supp w hw hwy
  by_cases hs_is2 : s = 2
  · rw [hs_is2, show 2 - 1 = 1 from rfl, suppBack_one] at hy_supp
    exact notMem_empty y hy_supp
  · have hs3 : 3 ≤ s := by omega
    have hyL : y ∈ bfsLayer E v (s - 1) := (mem_filter.mp hy_supp).1
    have hy_bpos : 1 ≤ backDeg E v (s - 1) y := (mem_filter.mp hy_supp).2
    rcases card_pos.mp hy_bpos with ⟨z, hz_mem⟩
    rcases mem_filter.mp hz_mem with ⟨hz_earl, hyz⟩
    rcases mem_biUnion.mp hz_earl with ⟨j, hjIcc, hzj⟩
    rcases mem_Icc.mp hjIcc with ⟨hj1, hjs2⟩
    have hj_eq : j = s - 2 := by
      by_contra hne
      have hj_le : j ≤ s - 1 - 2 := by omega
      exact (hIH (s - 1) (by omega) (by omega)).1 j (mem_Icc.mpr ⟨hj1, hj_le⟩) y hyL z hzj hyz
    subst hj_eq
    -- BFS parent y' ∈ L_{s-1} of w ∈ L_s, with y' ≠ y by 2-cycle freeness
    rcases bfsLayer_parent E v (by omega : 1 ≤ s) hw with ⟨y', hy'L, hy'w⟩
    have hy'_ne : y' ≠ y := by
      rintro rfl; exact shortFree_no_2cycle (by omega) hfree hy'w hwy
    -- Greedy ascending chain x_0 = z < x_1 < ... < x_{q-1} in L_{s-2}
    have hcard_sm2 : (bfsLayer E v (s - 2)).card = r := hsize (s - 2) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcard_sm1 : (bfsLayer E v (s - 1)).card = r := hsize (s - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rcases exists_asc_topo_order (bfsLayer E v (s - 2)) (hacyc (s - 2) (mem_Icc.mpr ⟨by omega, by omega⟩)) with
      ⟨e0, htopo0⟩
    let e : Fin r ≃ {x // x ∈ bfsLayer E v (s - 2)} := (finCongr hcard_sm2.symm).trans e0
    have htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → i.1 < j.1 := fun i j hij =>
      htopo0 (finCongr hcard_sm2.symm i) (finCongr hcard_sm2.symm j) hij
    let i₀ : Fin r := e.symm ⟨z, hzj⟩
    have hi₀_eq : (e i₀).1 = z := by simp [i₀]
    -- Property P t i: ReachExact E t z (e i) ∧ backDeg E v (s - 2) (e i) = 0
    let P : ℕ → Fin r → Prop := fun t i =>
      ReachExact E t z (e i).1 ∧ backDeg E v (s - 2) (e i).1 = 0
    let δ : ℕ → ℕ := fun t => if t ≤ q - 4 then 2 else 1
    have hinit : P 0 i₀ := by
      refine ⟨hi₀_eq.symm, ?_⟩
      rw [hi₀_eq]
      by_contra hne
      have hz_supp : z ∈ suppBack E v (s - 2) := mem_filter.mpr ⟨hzj, by omega⟩
      have hno2 := (hIH (s - 1) (by omega) (by omega)).2.2.1 (by omega) z
        (by rwa [show s - 1 - 1 = s - 2 by omega]) y hyL
      exact hno2 hyz
    have hstep : ∀ t < q - 1, ∀ i : Fin r, P t i →
        ∃ j : Fin r, E (e i).1 (e j).1 ∧ i.1 + δ t ≤ j.1 ∧ P (t + 1) j := by
      intro t ht i ⟨hreach, hb0⟩
      have hmiss_y : ¬ E (e i).1 y := by
        intro hiy
        have hy_to_i : ReachExact E (1 + t) y (e i).1 :=
          reachExact_trans (reachExact_one_iff.mpr hyz) hreach
        exact hfree (1 + t + 1) (by omega) (by omega) y ⟨(e i).1, hy_to_i, hiy⟩
      have hdeg_ge : δ t ≤ ((bfsLayer E v (s - 2)).filter (fun x => E (e i).1 x)).card := by
        have hsucc : s - 2 + 1 = s - 1 := by omega
        by_cases htq4 : t ≤ q - 4
        · simp only [δ, htq4, ↓reduceIte]
          have hmiss_y' : ¬ E (e i).1 y' := by
            intro hiy'
            have hy'_to_z : ReachExact E 3 y' z :=
              ⟨y, ⟨w, reachExact_one_iff.mpr hy'w, hwy⟩, hyz⟩
            have hy'_to_i : ReachExact E (3 + t) y' (e i).1 := reachExact_trans hy'_to_z hreach
            exact hfree (3 + t + 1) (by omega) (by omega) y' ⟨(e i).1, hy'_to_i, hiy'⟩
          let M : Finset V := {y, y'}
          have hM_card : M.card = 2 := card_pair hy'_ne.symm
          have hM_sub : M ⊆ bfsLayer E v (s - 2 + 1) := by
            rw [hsucc]; intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact hyL
            · rw [mem_singleton.mp hx']; exact hy'L
          have hM_miss : ∀ x ∈ M, ¬ E (e i).1 x := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact hmiss_y
            · rw [mem_singleton.mp hx']; exact hmiss_y'
          calc 2 = M.card := hM_card.symm
            _ ≤ ((bfsLayer E v (s - 2)).filter (fun x => E (e i).1 x)).card :=
                outDeg_sameLayer_ge_missed hfree hmin v (by omega) (by omega)
                  (by rw [hsucc]; exact hcard_sm1) (e i).2 hb0 hM_sub hM_miss
        · simp only [δ, htq4, ↓reduceIte]
          let M : Finset V := {y}
          have hM_card : M.card = 1 := card_singleton y
          have hM_sub : M ⊆ bfsLayer E v (s - 2 + 1) := by
            rw [hsucc]; exact singleton_subset_iff.mpr hyL
          have hM_miss : ∀ x ∈ M, ¬ E (e i).1 x := by
            intro x hx; rw [mem_singleton.mp hx]; exact hmiss_y
          calc 1 = M.card := hM_card.symm
            _ ≤ ((bfsLayer E v (s - 2)).filter (fun x => E (e i).1 x)).card :=
                outDeg_sameLayer_ge_missed hfree hmin v (by omega) (by omega)
                  (by rw [hsucc]; exact hcard_sm1) (e i).2 hb0 hM_sub hM_miss
      have hδ1 : 1 ≤ δ t := by dsimp only [δ]; split_ifs <;> omega
      rcases greedy_step_of_outDeg e htopo hδ1 hdeg_ge with ⟨j, hij, hle⟩
      refine ⟨j, hij, hle, ⟨(e i).1, hreach, hij⟩, ?_⟩
      by_contra hne
      have hj_supp : (e j).1 ∈ suppBack E v (s - 2) := mem_filter.mpr ⟨(e j).2, by omega⟩
      exact (hIH (s - 2) (by omega) (by omega)).2.1 (e j).1 hj_supp (e i).1 (e i).2 hij
    rcases greedy_chain_bound e P δ (q - 1) i₀ hinit hstep with ⟨iL, hbound, _⟩
    have hsum_δ : ∑ t ∈ range (q - 1), δ t = 2 * q - 4 := by
      have hsplit : range (q - 1) = range (q - 3) ∪ Ico (q - 3) (q - 1) := by
        ext t; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj : Disjoint (range (q - 3)) (Ico (q - 3) (q - 1)) := by
        rw [disjoint_left]; intro t h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
      rw [hsplit, sum_union hdisj]
      have hs1 : ∑ t ∈ range (q - 3), δ t = 2 * (q - 3) := by
        have hcongr : ∑ t ∈ range (q - 3), δ t = ∑ _t ∈ range (q - 3), 2 :=
          sum_congr rfl (fun t ht => by simp only [δ]; rw [ite_eq_left (by rw [mem_range] at ht; omega)])
        rw [hcongr, sum_const, card_range, smul_eq_mul, mul_comm]
      have hs2 : ∑ t ∈ Ico (q - 3) (q - 1), δ t = 2 := by
        have hcongr : ∑ t ∈ Ico (q - 3) (q - 1), δ t = ∑ _t ∈ Ico (q - 3) (q - 1), 1 :=
          sum_congr rfl (fun t ht => by simp only [δ]; rw [ite_eq_right (by rw [mem_Ico] at ht; omega)])
        rw [hcongr, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega
      rw [hs1, hs2]; omega
    have hiL_lt : iL.1 < r := iL.2
    omega

/-- **Step B (Sources Only at Layer `s`):**
    Assuming Step D (no skip-back from `L_s`), Step A (no 2-step back-chain at `s`), and IH(2) on
    `s - 1`, every back-arc sender `y ∈ supp(B_s)` has `d⁻_{L_s}(y) = 0`. -/
lemma nad_stepB_sources_only {E : V → V → Prop} {q r s : ℕ}
    (hq : 6 ≤ q) (hr2 : r ≤ 2 * q - 4) (hs2 : 2 ≤ s) (hsb : s ≤ q / 2)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ t ∈ Icc 1 s, (bfsLayer E v t).card = r)
    (hacyc : ∀ t ∈ Icc 1 (s - 1), AcyclicOn E (bfsLayer E v t))
    (hIH_sm1 : NADInv E v q r (s - 1))
    (hStepD : ∀ j ∈ Icc 1 (s - 2), ∀ w ∈ bfsLayer E v s, ∀ u ∈ bfsLayer E v j, ¬ E w u)
    (hStepA : ∀ y ∈ suppBack E v (s - 1), ∀ w ∈ bfsLayer E v s, ¬ E w y) :
    ∀ y ∈ suppBack E v s, ∀ y₁ ∈ bfsLayer E v s, ¬ E y₁ y := by
  intro y hy_supp y₁ hy₁L hy₁y
  have hyL : y ∈ bfsLayer E v s := (mem_filter.mp hy_supp).1
  have hy_bpos : 1 ≤ backDeg E v s y := (mem_filter.mp hy_supp).2
  rcases card_pos.mp hy_bpos with ⟨u, hu_mem⟩
  rcases mem_filter.mp hu_mem with ⟨hu_earl, hyu⟩
  rcases mem_biUnion.mp hu_earl with ⟨j, hjIcc, huj⟩
  rcases mem_Icc.mp hjIcc with ⟨hj1, hjs1⟩
  have hj_eq : j = s - 1 := by
    by_contra hne
    exact hStepD j (mem_Icc.mpr ⟨hj1, by omega⟩) y hyL u huj hyu
  subst hj_eq
  have hy₁_ne : y₁ ≠ y := by
    intro heq; subst heq; exact hfree 1 (le_refl 1) (by omega) y₁ (reachExact_one_iff.mpr hy₁y)
  -- Greedy ascending chain x_0 = u < ... < x_{q-1} in L_{s-1}
  have hcard_sm1 : (bfsLayer E v (s - 1)).card = r := hsize (s - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hcard_s : (bfsLayer E v s).card = r := hsize s (mem_Icc.mpr ⟨by omega, le_refl s⟩)
  rcases exists_asc_topo_order (bfsLayer E v (s - 1)) (hacyc (s - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)) with
    ⟨e0, htopo0⟩
  let e : Fin r ≃ {x // x ∈ bfsLayer E v (s - 1)} := (finCongr hcard_sm1.symm).trans e0
  have htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → i.1 < j.1 := fun i j hij =>
    htopo0 (finCongr hcard_sm1.symm i) (finCongr hcard_sm1.symm j) hij
  let i₀ : Fin r := e.symm ⟨u, huj⟩
  have hi₀_eq : (e i₀).1 = u := by simp [i₀]
  let P : ℕ → Fin r → Prop := fun t i =>
    ReachExact E t u (e i).1 ∧ backDeg E v (s - 1) (e i).1 = 0
  let δ : ℕ → ℕ := fun t => if t ≤ q - 3 then 2 else 1
  have hinit : P 0 i₀ := by
    refine ⟨hi₀_eq.symm, ?_⟩
    rw [hi₀_eq]
    by_contra hne
    exact hStepA u (mem_filter.mpr ⟨huj, by omega⟩) y hyL hyu
  have hstep : ∀ t < q - 1, ∀ i : Fin r, P t i →
      ∃ j : Fin r, E (e i).1 (e j).1 ∧ i.1 + δ t ≤ j.1 ∧ P (t + 1) j := by
    intro t ht i ⟨hreach, hb0⟩
    have hsucc : s - 1 + 1 = s := by omega
    have hmiss_y : ¬ E (e i).1 y := by
      intro hiy
      have hy_to_i : ReachExact E (1 + t) y (e i).1 :=
        reachExact_trans (reachExact_one_iff.mpr hyu) hreach
      exact hfree (1 + t + 1) (by omega) (by omega) y ⟨(e i).1, hy_to_i, hiy⟩
    have hdeg_ge : δ t ≤ ((bfsLayer E v (s - 1)).filter (fun x => E (e i).1 x)).card := by
      by_cases htq3 : t ≤ q - 3
      · simp only [δ, htq3, ↓reduceIte]
        have hmiss_y₁ : ¬ E (e i).1 y₁ := by
          intro hiy₁
          have hy₁_to_u : ReachExact E 2 y₁ u := ⟨y, reachExact_one_iff.mpr hy₁y, hyu⟩
          have hy₁_to_i : ReachExact E (2 + t) y₁ (e i).1 := reachExact_trans hy₁_to_u hreach
          exact hfree (2 + t + 1) (by omega) (by omega) y₁ ⟨(e i).1, hy₁_to_i, hiy₁⟩
        let M : Finset V := {y, y₁}
        have hM_card : M.card = 2 := card_pair hy₁_ne.symm
        have hM_sub : M ⊆ bfsLayer E v (s - 1 + 1) := by
          rw [hsucc]; intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact hyL
          · rw [mem_singleton.mp hx']; exact hy₁L
        have hM_miss : ∀ x ∈ M, ¬ E (e i).1 x := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact hmiss_y
          · rw [mem_singleton.mp hx']; exact hmiss_y₁
        calc 2 = M.card := hM_card.symm
          _ ≤ ((bfsLayer E v (s - 1)).filter (fun x => E (e i).1 x)).card :=
              outDeg_sameLayer_ge_missed hfree hmin v (by omega) (by omega)
                (by rw [hsucc]; exact hcard_s) (e i).2 hb0 hM_sub hM_miss
      · simp only [δ, htq3, ↓reduceIte]
        let M : Finset V := {y}
        have hM_card : M.card = 1 := card_singleton y
        have hM_sub : M ⊆ bfsLayer E v (s - 1 + 1) := by
          rw [hsucc]; exact singleton_subset_iff.mpr hyL
        have hM_miss : ∀ x ∈ M, ¬ E (e i).1 x := by
          intro x hx; rw [mem_singleton.mp hx]; exact hmiss_y
        calc 1 = M.card := hM_card.symm
          _ ≤ ((bfsLayer E v (s - 1)).filter (fun x => E (e i).1 x)).card :=
              outDeg_sameLayer_ge_missed hfree hmin v (by omega) (by omega)
                (by rw [hsucc]; exact hcard_s) (e i).2 hb0 hM_sub hM_miss
    have hδ1 : 1 ≤ δ t := by dsimp only [δ]; split_ifs <;> omega
    rcases greedy_step_of_outDeg e htopo hδ1 hdeg_ge with ⟨j, hij, hle⟩
    refine ⟨j, hij, hle, ⟨(e i).1, hreach, hij⟩, ?_⟩
    by_contra hne
    exact hIH_sm1.2.1 (e j).1 (mem_filter.mpr ⟨(e j).2, by omega⟩) (e i).1 (e i).2 hij
  rcases greedy_chain_bound e P δ (q - 1) i₀ hinit hstep with ⟨iL, hbound, _⟩
  have hsum_δ : ∑ t ∈ range (q - 1), δ t = 2 * q - 3 := by
    have hsplit : range (q - 1) = range (q - 2) ∪ Ico (q - 2) (q - 1) := by
      ext t; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range (q - 2)) (Ico (q - 2) (q - 1)) := by
      rw [disjoint_left]; intro t h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have hs1 : ∑ t ∈ range (q - 2), δ t = 2 * (q - 2) := by
      have hcongr : ∑ t ∈ range (q - 2), δ t = ∑ _t ∈ range (q - 2), 2 :=
        sum_congr rfl (fun t ht => by simp only [δ]; rw [ite_eq_left (by rw [mem_range] at ht; omega)])
      rw [hcongr, sum_const, card_range, smul_eq_mul, mul_comm]
    have hs2 : ∑ t ∈ Ico (q - 2) (q - 1), δ t = 1 := by
      have hcongr : ∑ t ∈ Ico (q - 2) (q - 1), δ t = ∑ _t ∈ Ico (q - 2) (q - 1), 1 :=
        sum_congr rfl (fun t ht => by simp only [δ]; rw [ite_eq_right (by rw [mem_Ico] at ht; omega)])
      rw [hcongr, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega
    rw [hs1, hs2]; omega
  have hiL_lt : iL.1 < r := iL.2
  omega

/-- **Step C (Constant Back-Arc Cap `B_s ≤ r + 1 − q`):**
    Assuming Step D, Step A, and IH(2) on `s - 1`, `backArcCount E v s ≤ r + 1 - q`. -/
lemma nad_stepC_backarc_cap {E : V → V → Prop} {q r s : ℕ}
    (hq : 6 ≤ q) (hr2 : r ≤ 2 * q - 4) (hs2 : 2 ≤ s) (hsb : s ≤ q / 2)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ t ∈ Icc 1 s, (bfsLayer E v t).card = r)
    (hacyc : ∀ t ∈ Icc 1 (s - 1), AcyclicOn E (bfsLayer E v t))
    (hIH_sm1 : NADInv E v q r (s - 1))
    (hStepD : ∀ j ∈ Icc 1 (s - 2), ∀ w ∈ bfsLayer E v s, ∀ u ∈ bfsLayer E v j, ¬ E w u)
    (hStepA : ∀ y ∈ suppBack E v (s - 1), ∀ w ∈ bfsLayer E v s, ¬ E w y) :
    backArcCount E v s ≤ r + 1 - q := by
  have hcard_sm1 : (bfsLayer E v (s - 1)).card = r := hsize (s - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hcard_s : (bfsLayer E v s).card = r := hsize s (mem_Icc.mpr ⟨by omega, le_refl s⟩)
  -- By Step D, backArcCount E v s = |E(L_s, L_{s-1})| = ∑_{u ∈ L_{s-1}} d⁻_{L_s}(u)
  have hback_eq_prev : ∀ y ∈ bfsLayer E v s,
      backDeg E v s y = ((bfsLayer E v (s - 1)).filter (fun u => E y u)).card := by
    intro y hy
    unfold backDeg
    congr 1
    ext u
    simp only [mem_filter, earlierLayers, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨⟨j, ⟨hj1, hjs1⟩, huj⟩, hyu⟩
      have hjeq : j = s - 1 := by
        by_contra hne
        exact hStepD j (mem_Icc.mpr ⟨hj1, by omega⟩) y hy u huj hyu
      subst hjeq
      exact ⟨huj, hyu⟩
    · rintro ⟨hu, hyu⟩
      exact ⟨⟨s - 1, ⟨by omega, le_refl _⟩, hu⟩, hyu⟩
  have hsum_flip : backArcCount E v s =
      ∑ u ∈ bfsLayer E v (s - 1), ((bfsLayer E v s).filter (fun y => E y u)).card := by
    unfold backArcCount
    rw [sum_congr rfl hback_eq_prev]
    simp only [card_filter]
    exact sum_comm
  rcases exists_asc_topo_order (bfsLayer E v (s - 1)) (hacyc (s - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)) with
    ⟨e0, htopo0⟩
  let e : Fin r ≃ {x // x ∈ bfsLayer E v (s - 1)} := (finCongr hcard_sm1.symm).trans e0
  have htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → i.1 < j.1 := fun i j hij =>
    htopo0 (finCongr hcard_sm1.symm i) (finCongr hcard_sm1.symm j) hij
  -- For every i : Fin r, let d := d⁻_{L_s}(e i). Show i.1 + (q - 1) * d ≤ r - 1 when d ≥ 1!
  have hdeg_bound : ∀ i : Fin r,
      let d := ((bfsLayer E v s).filter (fun y => E y (e i).1)).card
      d ≤ if i.1 + (q - 1) < r then 1 else 0 := by
    intro i
    set M := (bfsLayer E v s).filter (fun y => E y (e i).1)
    set d := M.card
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd1 : 1 ≤ d := by omega
      rcases card_pos.mp hd1 with ⟨y₀, hy₀M⟩
      have hy₀L : y₀ ∈ bfsLayer E v s := (mem_filter.mp hy₀M).1
      have hy₀i : E y₀ (e i).1 := (mem_filter.mp hy₀M).2
      let P : ℕ → Fin r → Prop := fun t x =>
        ReachExact E t (e i).1 (e x).1 ∧ backDeg E v (s - 1) (e x).1 = 0
      have hinit : P 0 i := by
        refine ⟨rfl, ?_⟩
        by_contra hne
        exact hStepA (e i).1 (mem_filter.mpr ⟨(e i).2, by omega⟩) y₀ hy₀L hy₀i
      have hstep : ∀ t < q - 1, ∀ x : Fin r, P t x →
          ∃ j : Fin r, E (e x).1 (e j).1 ∧ x.1 + d ≤ j.1 ∧ P (t + 1) j := by
        intro t ht x ⟨hreach, hb0⟩
        have hsucc : s - 1 + 1 = s := by omega
        have hM_sub : M ⊆ bfsLayer E v (s - 1 + 1) := by rw [hsucc]; exact filter_subset _ _
        have hM_miss : ∀ y ∈ M, ¬ E (e x).1 y := by
          intro y hyM hxy
          have hyi : E y (e i).1 := (mem_filter.mp hyM).2
          have hy_to_x : ReachExact E (1 + t) y (e x).1 :=
            reachExact_trans (reachExact_one_iff.mpr hyi) hreach
          exact hfree (1 + t + 1) (by omega) (by omega) y ⟨(e x).1, hy_to_x, hxy⟩
        have hdeg_ge := outDeg_sameLayer_ge_missed hfree hmin v (by omega) (by omega)
          (by rw [hsucc]; exact hcard_s) (e x).2 hb0 hM_sub hM_miss
        rcases greedy_step_of_outDeg e htopo hd1 hdeg_ge with ⟨j, hxj, hle⟩
        refine ⟨j, hxj, hle, ⟨(e x).1, hreach, hxj⟩, ?_⟩
        by_contra hne
        exact hIH_sm1.2.1 (e j).1 (mem_filter.mpr ⟨(e j).2, by omega⟩) (e x).1 (e x).2 hxj
      rcases greedy_chain_bound e P (fun _ => d) (q - 1) i hinit hstep with ⟨iL, hbound, _⟩
      rw [sum_const, card_range, smul_eq_mul] at hbound
      have hiL_lt : iL.1 < r := iL.2
      have hd_le1 : d ≤ 1 := by
        by_contra hge2
        have : 2 * (q - 1) ≤ (q - 1) * d := by nlinarith
        omega
      have hi_lt : i.1 + (q - 1) < r := by
        have : q - 1 ≤ (q - 1) * d := Nat.le_mul_of_pos_right _ hd1
        omega
      rw [ite_eq_left hi_lt]
      exact hd_le1
  -- Reindex hsum_flip over Fin r and sum the indicator!
  have hreidx : ∑ u ∈ bfsLayer E v (s - 1), ((bfsLayer E v s).filter (fun y => E y u)).card =
      ∑ i : Fin r, ((bfsLayer E v s).filter (fun y => E y (e i).1)).card := by
    symm
    refine sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2) ?_ ?_ (fun _ _ => rfl)
    · intro i₁ _ i₂ _ heq; exact e.injective (Subtype.ext heq)
    · intro u hu; exact ⟨e.symm ⟨u, hu⟩, mem_univ _, by simp⟩
  rw [hsum_flip, hreidx]
  calc ∑ i : Fin r, ((bfsLayer E v s).filter (fun y => E y (e i).1)).card
      ≤ ∑ i : Fin r, (if i.1 + (q - 1) < r then 1 else 0) :=
        sum_le_sum (fun i _ => hdeg_bound i)
    _ = (univ.filter (fun i : Fin r => i.1 + (q - 1) < r)).card := by
        rw [card_filter]
    _ ≤ r + 1 - q := by
        have hsub : (univ.filter (fun i : Fin r => i.1 + (q - 1) < r)).image Fin.val ⊆
            range (r + 1 - q) := by
          intro n hn
          rcases mem_image.mp hn with ⟨i, hi, rfl⟩
          have hlt := (mem_filter.mp hi).2
          rw [mem_range]; omega
        rw [← card_image_of_injective _ Fin.val_injective]
        exact (card_le_card hsub).trans_eq (card_range _)

/-- **All-Depth `NADInv` with Arbitrary (Possibly Cyclic) Top Layer `L_{k-1}`:**
    None of Steps D, A, B, or C uses acyclicity of the top layer `L_{k-1}`! Thus ALL four
    `NADInv` invariants (zero skip-back, sources only, no 2-step back-chains, and constant
    back-arc cap `B_s ≤ r + 1 − q`) hold up to and INCLUDING a possibly cyclic top layer `L_{k-1}`! -/
theorem nad_inv_arbitrary_top {E : V → V → Prop} {q r k : ℕ}
    (hq : 6 ≤ q) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q - 4)
    (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = r)
    (hacyc : ∀ s ∈ Icc 1 (k - 2), AcyclicOn E (bfsLayer E v s)) :
    ∀ s ∈ Icc 1 (k - 1), NADInv E v q r s := by
  have hInv : ∀ s, 1 ≤ s → s ≤ k - 1 → NADInv E v q r s := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs1 hsk
      by_cases hs_is1 : s = 1
      · subst hs_is1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j hj; simp at hj
        · intro y hy; rw [suppBack_one] at hy; exact (notMem_empty y hy).elim
        · intro h2; omega
        · rw [backArcCount_one]; exact Nat.zero_le _
      · have hs2 : 2 ≤ s := by omega
        have hsb : s ≤ q / 2 := by omega
        have hIH : ∀ t, 1 ≤ t → t < s → NADInv E v q r t :=
          fun t ht1 hts => ih t hts ht1 (by omega)
        have hsize_s : ∀ t ∈ Icc 1 s, (bfsLayer E v t).card = r :=
          fun t ht => hsize t (mem_Icc.mpr ⟨(mem_Icc.mp ht).1, by have := (mem_Icc.mp ht).2; omega⟩)
        have hacyc_s : ∀ t ∈ Icc 1 (s - 1), AcyclicOn E (bfsLayer E v t) :=
          fun t ht => hacyc t (mem_Icc.mpr ⟨(mem_Icc.mp ht).1, by have := (mem_Icc.mp ht).2; omega⟩)
        have hD := nad_stepD_no_skip hq hr1 hr2 hsb hfree hmin v hsize_s hacyc_s hIH
        have hA := nad_stepA_no_2step hq hr2 hs2 hsb hfree hmin v hsize_s hacyc_s hIH
        have hB := nad_stepB_sources_only hq hr2 hs2 hsb hfree hmin v hsize_s hacyc_s
          (hIH (s - 1) (by omega) (by omega)) hD hA
        have hC := nad_stepC_backarc_cap hq hr2 hs2 hsb hfree hmin v hsize_s hacyc_s
          (hIH (s - 1) (by omega) (by omega)) hD hA
        exact ⟨hD, hB, fun _ => hA, hC⟩
  exact fun s hs => hInv s (mem_Icc.mp hs).1 (mem_Icc.mp hs).2

/-- **Theorem 1 (`NAD-EXACT` — All `q ≥ 6`, All `1 ≤ r ≤ 2q − 4`, All `2 ≤ k ≤ ⌊q/2⌋ + 1`):**
    Simultaneously proves ALL 5 items of `NAD-EXACT`:
    - `(1)–(4)`: `NADInv E v q r s` for every `1 ≤ s ≤ k - 1` (zero skip-back, sources only,
      no 2-step back-chains, and constant back-arc cap `B_s ≤ r + 1 − q`), AND
    - `(5)`: **`r ≤ (bfsLayer E v k).card`** (All-Depth No-Acyclic-Drop!). -/
theorem nad_exact_all_depth {E : V → V → Prop} {q r k : ℕ}
    (hq : 6 ≤ q) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q - 4)
    (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = r)
    (hacyc : ∀ s ∈ Icc 1 (k - 1), AcyclicOn E (bfsLayer E v s)) :
    (∀ s ∈ Icc 1 (k - 1), NADInv E v q r s) ∧ r ≤ (bfsLayer E v k).card := by
  have hInvAll := nad_inv_arbitrary_top hq hr1 hr2 hk2 hkb hfree hmin v hsize
    (fun s hs => hacyc s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, by have := (mem_Icc.mp hs).2; omega⟩))
  have hInv : ∀ s, 1 ≤ s → s ≤ k - 1 → NADInv E v q r s :=
    fun s hs1 hsk => hInvAll s (mem_Icc.mpr ⟨hs1, hsk⟩)
  refine ⟨hInvAll, ?_⟩
  -- Step E (5-line proof of r ≤ |L_k|!)
  by_contra hlt
  push Not at hlt
  set s := k - 1 with hs_def
  have hs1 : 1 ≤ s := by omega
  have hs_succ : s + 1 = k := by omega
  have hInv_s := hInv s hs1 (le_refl s)
  have hcard_s : (bfsLayer E v s).card = r := hsize s (mem_Icc.mpr ⟨hs1, le_refl s⟩)
  have hacyc_s : AcyclicOn E (bfsLayer E v s) := hacyc s (mem_Icc.mpr ⟨hs1, le_refl s⟩)
  -- Every w ∈ L_s must send at least 1 arc into L_{<s} ∪ L_s (since |L_k| < r)
  have hdeg_in : ∀ w ∈ bfsLayer E v s,
      1 ≤ backDeg E v s w + ((bfsLayer E v s).filter (fun z => E w z)).card := by
    intro w hw
    have hout := bfsLayer_out_sub hfree v hs1 (by omega) hw
    have hsub : outN E w ⊆
        ((earlierLayers E v s).filter (fun z => E w z) ∪
          (bfsLayer E v s).filter (fun z => E w z)) ∪ bfsLayer E v k := by
      intro z hz
      have hwz : E w z := (mem_filter.mp hz).2
      rcases mem_biUnion.mp (hout hz) with ⟨t, ht, hzt⟩
      rcases mem_Icc.mp ht with ⟨ht1, hts1⟩
      by_cases ht_earl : t ≤ s - 1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht1, ht_earl⟩, hzt⟩, hwz⟩))
      · have hcases : t = s ∨ t = k := by omega
        rcases hcases with rfl | rfl
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hzt, hwz⟩))
        · exact mem_union_right _ hzt
    have hle := ((hmin w).trans (card_le_card hsub)).trans (card_union_le _ _)
    have hle2 := card_union_le ((earlierLayers E v s).filter (fun z => E w z))
      ((bfsLayer E v s).filter (fun z => E w z))
    have hbd : ((earlierLayers E v s).filter (fun z => E w z)).card = backDeg E v s w := rfl
    omega
  -- Ascending topological order on L_s: downward induction proves EVERY vertex of L_s is in suppBack!
  rcases exists_asc_topo_order (bfsLayer E v s) hacyc_s with ⟨e0, htopo0⟩
  let e : Fin r ≃ {x // x ∈ bfsLayer E v s} := (finCongr hcard_s.symm).trans e0
  have htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → i.1 < j.1 := fun i j hij =>
    htopo0 (finCongr hcard_s.symm i) (finCongr hcard_s.symm j) hij
  have hall_supp : ∀ d, ∀ i : Fin r, r - 1 - i.1 = d → (e i).1 ∈ suppBack E v s := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd
      have hno_out_Ls : ((bfsLayer E v s).filter (fun z => E (e i).1 z)).card = 0 := by
        rw [card_eq_zero]
        ext z
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hzL hiz
        let j := e.symm ⟨z, hzL⟩
        have hj_eq : (e j).1 = z := by simp [j]
        have hlt_ij : i.1 < j.1 := htopo i j (by simpa [hj_eq] using hiz)
        have hj_supp : (e j).1 ∈ suppBack E v s := ih (r - 1 - j.1) (by omega) j rfl
        rw [hj_eq] at hj_supp
        exact hInv_s.2.1 z hj_supp (e i).1 (e i).2 hiz
      have hbd_pos : 1 ≤ backDeg E v s (e i).1 := by
        have := hdeg_in (e i).1 (e i).2; omega
      exact mem_filter.mpr ⟨(e i).2, hbd_pos⟩
  have hsupp_eq : suppBack E v s = bfsLayer E v s := by
    ext x
    constructor
    · exact fun hx => (mem_filter.mp hx).1
    · intro hx
      let i := e.symm ⟨x, hx⟩
      have hi_eq : (e i).1 = x := by simp [i]
      rw [← hi_eq]
      exact hall_supp (r - 1 - i.1) i rfl
  have hcard_supp : (suppBack E v s).card = r := by rw [hsupp_eq, hcard_s]
  have hcap := (suppBack_card_le_backArcCount E v s).trans hInv_s.2.2.2
  omega

/-- Standalone No-Acyclic-Drop statement (`r ≤ |L_k(v)|`) for ALL `q ≥ 6, 1 ≤ r ≤ 2q − 4, 2 ≤ k ≤ ⌊q/2⌋ + 1`. -/
theorem nad_exact_no_drop {E : V → V → Prop} {q r k : ℕ}
    (hq : 6 ≤ q) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q - 4)
    (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = r)
    (hacyc : ∀ s ∈ Icc 1 (k - 1), AcyclicOn E (bfsLayer E v s)) :
    r ≤ (bfsLayer E v k).card :=
  (nad_exact_all_depth hq hr1 hr2 hk2 hkb hfree hmin v hsize hacyc).2

/-- **Corollary 1 (`r = q + 2`, ALL `q ≥ 6`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** No acyclic drop anywhere up to the half-ball. -/
theorem nad_exact_subdiag2 {E : V → V → Prop} {q k : ℕ}
    (hq : 6 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hmin : ∀ x : V, q + 2 ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = q + 2)
    (hacyc : ∀ s ∈ Icc 1 (k - 1), AcyclicOn E (bfsLayer E v s)) :
    q + 2 ≤ (bfsLayer E v k).card :=
  nad_exact_no_drop hq (by omega) (by omega) hk2 hkb hfree hmin v hsize hacyc

/-- **Corollary 2 (`r = q + 3`, ALL `q ≥ 7`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** No acyclic drop anywhere up to the half-ball. -/
theorem nad_exact_subdiag3 {E : V → V → Prop} {q k : ℕ}
    (hq : 7 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hmin : ∀ x : V, q + 3 ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = q + 3)
    (hacyc : ∀ s ∈ Icc 1 (k - 1), AcyclicOn E (bfsLayer E v s)) :
    q + 3 ≤ (bfsLayer E v k).card :=
  nad_exact_no_drop (by omega) (by omega) (by omega) hk2 hkb hfree hmin v hsize hacyc

/-- **Corollary 3 (`r = q + 4`, ALL `q ≥ 8`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** No acyclic drop anywhere up to the half-ball. -/
theorem nad_exact_subdiag4 {E : V → V → Prop} {q k : ℕ}
    (hq : 8 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hmin : ∀ x : V, q + 4 ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = q + 4)
    (hacyc : ∀ s ∈ Icc 1 (k - 1), AcyclicOn E (bfsLayer E v s)) :
    q + 4 ≤ (bfsLayer E v k).card :=
  nad_exact_no_drop (by omega) (by omega) (by omega) hk2 hkb hfree hmin v hsize hacyc

/-- **Corollary 4 (Linear Cone `r ≤ 1.25 q`, ALL `q ≥ 6`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** -/
theorem nad_exact_linear_cone_5_4 {E : V → V → Prop} {q r k : ℕ}
    (hq : 6 ≤ q) (hr1 : 1 ≤ r) (hslope : 4 * r ≤ 5 * q)
    (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = r)
    (hacyc : ∀ s ∈ Icc 1 (k - 1), AcyclicOn E (bfsLayer E v s)) :
    r ≤ (bfsLayer E v k).card :=
  nad_exact_no_drop hq hr1 (by omega) hk2 hkb hfree hmin v hsize hacyc

/-- **Corollary 5 (Linear Cone `r ≤ 1.5 q`, ALL `q ≥ 8`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** -/
theorem nad_exact_linear_cone_3_2 {E : V → V → Prop} {q r k : ℕ}
    (hq : 8 ≤ q) (hr1 : 1 ≤ r) (hslope : 2 * r ≤ 3 * q)
    (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = r)
    (hacyc : ∀ s ∈ Icc 1 (k - 1), AcyclicOn E (bfsLayer E v s)) :
    r ≤ (bfsLayer E v k).card :=
  nad_exact_no_drop (by omega) hr1 (by omega) hk2 hkb hfree hmin v hsize hacyc

/-- Induced subgraph `E[S]` is strongly connected. -/
def StronglyConnectedOn (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ m, ReachExact (SubE E S) m x y

/-- **Theorem 2 (`FirstDropIsMinFan` — All `q ≥ 6`, All `1 ≤ r ≤ 2q − 4`, All `2 ≤ k ≤ ⌊q/2⌋ + 1`):**
    If BFS layers `L₁(v), …, L_{k-2}(v)` are acyclic of size `r`, and `|L_{k-1}(v)| = r`
    (**NO acyclicity assumed on `L_{k-1}(v)`!**), then:
    1. ALL four `NADInv` invariants hold for every `s ∈ {1, …, k − 1}` (including possibly cyclic `L_{k-1}`), AND
    2. EITHER `r ≤ |L_k(v)|` (no drop), OR **`|L_k(v)| = r − 1` AND `L_{k-1}(v)` contains a strongly
       connected minimal fan `N' ⊆ L_{k-1}(v)` (`q + 1 ≤ |N'| ≤ r`, `outN(N') ⊆ N' ∪ L_k(v)`)**!
    This eliminates ALL non-fan first drops across `r ≤ 2q − 4` (`r = q + 2, q + 3, q + 4, …`)
    all the way down to `q = 6` (`q = 7` at `Δ = 3`, `q = 8` at `Δ = 4`) with ZERO `SuperRelV`! -/
theorem first_drop_is_minFan {E : V → V → Prop} {q r k : ℕ}
    (hq : 6 ≤ q) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q - 4)
    (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = r)
    (hacyc : ∀ s ∈ Icc 1 (k - 2), AcyclicOn E (bfsLayer E v s)) :
    (∀ s ∈ Icc 1 (k - 1), NADInv E v q r s) ∧
    (r ≤ (bfsLayer E v k).card ∨
      ((bfsLayer E v k).card = r - 1 ∧
        ∃ N' ⊆ bfsLayer E v (k - 1),
          q + 1 ≤ N'.card ∧ StronglyConnectedOn E N' ∧
          ∀ z ∈ N', outN E z ⊆ N' ∪ bfsLayer E v k)) := by
  have hInvAll := nad_inv_arbitrary_top hq hr1 hr2 hk2 hkb hfree hmin v hsize hacyc
  refine ⟨hInvAll, ?_⟩
  by_cases hge : r ≤ (bfsLayer E v k).card
  · exact Or.inl hge
  · right
    have hlt : (bfsLayer E v k).card < r := by omega
    set s := k - 1 with hs_def
    have hs1 : 1 ≤ s := by omega
    have hs_succ : s + 1 = k := by omega
    have hInv_s : NADInv E v q r s := hInvAll s (mem_Icc.mpr ⟨hs1, le_refl s⟩)
    -- `L_s` CANNOT be acyclic (otherwise `nad_exact_all_depth` gives `r ≤ |L_k|`)!
    have hnot_acyc : ¬ AcyclicOn E (bfsLayer E v s) := by
      intro hacyc_s
      have hacyc_all : ∀ t ∈ Icc 1 (k - 1), AcyclicOn E (bfsLayer E v t) := by
        intro t ht
        rcases mem_Icc.mp ht with ⟨ht1, htk⟩
        by_cases hts : t = s
        · rwa [hts]
        · exact hacyc t (mem_Icc.mpr ⟨ht1, by omega⟩)
      have := (nad_exact_all_depth hq hr1 hr2 hk2 hkb hfree hmin v hsize hacyc_all).2
      omega
    -- Extract a directed cycle witness `x ∈ L_s` with `ReachExact (SubE E L_s) m x x` (`m ≥ 1`)!
    unfold AcyclicOn at hnot_acyc
    push Not at hnot_acyc
    rcases hnot_acyc with ⟨m₀, hm₀1, x₀, hcyc⟩
    have hx₀_mem : x₀ ∈ bfsLayer E v s := by
      cases m₀ with
      | zero => omega
      | succ m' => rcases hcyc with ⟨_, _, _, hxL, _⟩; exact hxL
    -- Out-closure `K` of `x₀` inside `L_s` via nonempty walks: every `y ∈ K` has `d⁻_{L_s}(y) ≥ 1`!
    let K : Finset V := (bfsLayer E v s).filter
      (fun y => ∃ m, 1 ≤ m ∧ ReachExact (SubE E (bfsLayer E v s)) m x₀ y)
    have hK_sub : K ⊆ bfsLayer E v s := filter_subset _ _
    have hx₀_K : x₀ ∈ K := mem_filter.mpr ⟨hx₀_mem, m₀, hm₀1, hcyc⟩
    have hK_ne : K.Nonempty := ⟨x₀, hx₀_K⟩
    have hK_closed_Ls : ∀ y ∈ K, ∀ z ∈ bfsLayer E v s, E y z → z ∈ K := by
      intro y hy z hz hyz
      rcases mem_filter.mp hy with ⟨hyL, m, hm1, hreach⟩
      exact mem_filter.mpr ⟨hz, m + 1, by omega, ⟨y, hreach, hyL, hz, hyz⟩⟩
    -- Every `y ∈ K` has an in-neighbor in `L_s`, so by `NADInv.2.1` (sources only!), `backDeg E v s y = 0`!
    have hK_back0 : ∀ y ∈ K, backDeg E v s y = 0 := by
      intro y hy
      rcases mem_filter.mp hy with ⟨hyL, m, hm1, hreach⟩
      cases m with
      | zero => omega
      | succ m' =>
        rcases hreach with ⟨y₁, _, hy₁L, _, hy₁y⟩
        by_contra hne0
        have hy_supp : y ∈ suppBack E v s := mem_filter.mpr ⟨hyL, by omega⟩
        exact hInv_s.2.1 y hy_supp y₁ hy₁L hy₁y
    -- Therefore `outN E y ⊆ K ∪ bfsLayer E v k` for every `y ∈ K`!
    have hK_out : ∀ y ∈ K, outN E y ⊆ K ∪ bfsLayer E v k := by
      intro y hy z hz
      have hyL : y ∈ bfsLayer E v s := hK_sub hy
      have hyz : E y z := (mem_filter.mp hz).2
      have hout := bfsLayer_out_sub hfree v hs1 (by omega) hyL hz
      rcases mem_biUnion.mp hout with ⟨t, ht, hzt⟩
      rcases mem_Icc.mp ht with ⟨ht1, hts1⟩
      by_cases hlt_s : t ≤ s - 1
      · exfalso
        have hz_earl : z ∈ earlierLayers E v s :=
          mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht1, hlt_s⟩, hzt⟩
        have hpos : 0 < backDeg E v s y :=
          card_pos.mpr ⟨z, mem_filter.mpr ⟨hz_earl, hyz⟩⟩
        have hb0 := hK_back0 y hy
        omega
      · have hcases : t = s ∨ t = k := by omega
        rcases hcases with rfl | rfl
        · exact mem_union_left _ (hK_closed_Ls y hy z hzt hyz)
        · exact mem_union_right _ hzt
    -- Since `|L_k| < r`, every `y ∈ K` has `d⁺_K(y) ≥ 1` (`K` is sink-free)!
    have hK_sinkFree : ∀ y ∈ K, 1 ≤ (K.filter (fun z => E y z)).card := by
      intro y hy
      have hsub : outN E y ⊆ K.filter (fun z => E y z) ∪ bfsLayer E v k := by
        intro z hz
        rcases mem_union.mp (hK_out y hy hz) with hzK | hzLk
        · exact mem_union_left _ (mem_filter.mpr ⟨hzK, (mem_filter.mp hz).2⟩)
        · exact mem_union_right _ hzLk
      have hle := ((hmin y).trans (card_le_card hsub)).trans (card_union_le _ _)
      omega
    -- Pick a minimal nonempty `K`-out-closed subset (sink SCC) `N' ⊆ K`!
    let fam := K.powerset.filter (fun A => A.Nonempty ∧ ∀ z ∈ A, ∀ w ∈ K, E z w → w ∈ A)
    have hK_fam : K ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hK_ne, fun _ _ _ hw _ => hw⟩
    rcases exists_min_image fam Finset.card ⟨K, hK_fam⟩ with ⟨N', hN'_fam, hN'_min⟩
    rcases mem_filter.mp hN'_fam with ⟨hN'_pow, hN'_ne, hN'_cl⟩
    have hN'_K : N' ⊆ K := mem_powerset.mp hN'_pow
    have hN'_Ls : N' ⊆ bfsLayer E v s := hN'_K.trans hK_sub
    have hN'_out : ∀ z ∈ N', outN E z ⊆ N' ∪ bfsLayer E v k := by
      intro z hz w hw
      rcases mem_union.mp (hK_out z (hN'_K hz) hw) with hwK | hwLk
      · exact mem_union_left _ (hN'_cl z hz w hwK (mem_filter.mp hw).2)
      · exact mem_union_right _ hwLk
    have hN'_sinkFree : ∀ z ∈ N', 1 ≤ (N'.filter (fun w => E z w)).card := by
      intro z hz
      have hsub : K.filter (fun w => E z w) ⊆ N'.filter (fun w => E z w) := fun w hw =>
        mem_filter.mpr ⟨hN'_cl z hz w (mem_filter.mp hw).1 (mem_filter.mp hw).2, (mem_filter.mp hw).2⟩
      exact (hK_sinkFree z (hN'_K hz)).trans (card_le_card hsub)
    -- `q + 1 ≤ N'.card` via `hCH N' 1`
    have hN'_ge : q + 1 ≤ N'.card := by
      have h1 := hCH N' 1 (le_refl 1) (by omega) hN'_ne hN'_sinkFree
      omega
    -- `N'` is strongly connected by minimality in `fam`
    have hN'_sc : StronglyConnectedOn E N' := by
      intro a ha
      let R := N'.filter (fun b => ∃ m, ReachExact (SubE E N') m a b)
      have hR_sub : R ⊆ N' := filter_subset _ _
      have hR_ne : R.Nonempty := ⟨a, mem_filter.mpr ⟨ha, 0, rfl⟩⟩
      have hR_cl : ∀ z ∈ R, ∀ w ∈ K, E z w → w ∈ R := by
        intro z hz w hwK hzw
        rcases mem_filter.mp hz with ⟨hzN', m, hreach⟩
        have hwN' : w ∈ N' := hN'_cl z hzN' w hwK hzw
        exact mem_filter.mpr ⟨hwN', m + 1, ⟨z, hreach, hzN', hwN', hzw⟩⟩
      have hR_fam : R ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr (hR_sub.trans hN'_K), hR_ne, hR_cl⟩
      have hR_eq : R = N' := eq_of_subset_of_card_le hR_sub (hN'_min R hR_fam)
      intro b hb
      rw [← hR_eq] at hb
      exact (mem_filter.mp hb).2
    -- `|L_k| = r - 1` via `hCH N' 2` (since `|N'| ≤ r ≤ 2q − 4 < 2q`, some `z₀ ∈ N'` has `d⁺_{N'}(z₀) ≤ 1`)!
    have hLk_eq : (bfsLayer E v k).card = r - 1 := by
      have hex1 : ∃ z₀ ∈ N', (N'.filter (fun w => E z₀ w)).card ≤ 1 := by
        by_contra! hall
        have hbig := hCH N' 2 (by omega) (by omega) hN'_ne (fun z hz => hall z hz)
        have hle_r : N'.card ≤ r := by
          rw [← hsize s (mem_Icc.mpr ⟨hs1, le_refl s⟩)]; exact card_le_card hN'_Ls
        omega
      rcases hex1 with ⟨z₀, hz₀, hd1⟩
      have hsub : outN E z₀ ⊆ N'.filter (fun w => E z₀ w) ∪ bfsLayer E v k := by
        intro w hw
        rcases mem_union.mp (hN'_out z₀ hz₀ hw) with hwN' | hwLk
        · exact mem_union_left _ (mem_filter.mpr ⟨hwN', (mem_filter.mp hw).2⟩)
        · exact mem_union_right _ hwLk
      have hc := ((hmin z₀).trans (card_le_card hsub)).trans (card_union_le _ _)
      omega
    exact ⟨hLk_eq, N', hN'_Ls, hN'_ge, hN'_sc, hN'_out⟩

/-- **Corollary (`FirstDropIsMinFan` on `r = q + 2`, ALL `q ≥ 6`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** -/
theorem first_drop_is_minFan_subdiag2 {E : V → V → Prop} {q k : ℕ}
    (hq : 6 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 2 ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = q + 2)
    (hacyc : ∀ s ∈ Icc 1 (k - 2), AcyclicOn E (bfsLayer E v s)) :
    q + 2 ≤ (bfsLayer E v k).card ∨
      ((bfsLayer E v k).card = q + 1 ∧
        ∃ N' ⊆ bfsLayer E v (k - 1),
          q + 1 ≤ N'.card ∧ StronglyConnectedOn E N' ∧
          ∀ z ∈ N', outN E z ⊆ N' ∪ bfsLayer E v k) :=
  (first_drop_is_minFan hq (by omega) (by omega) hk2 hkb hfree hCH hmin v hsize hacyc).2

/-- **Corollary (`FirstDropIsMinFan` on `r = q + 3`, ALL `q ≥ 7`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** -/
theorem first_drop_is_minFan_subdiag3 {E : V → V → Prop} {q k : ℕ}
    (hq : 7 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 3 ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = q + 3)
    (hacyc : ∀ s ∈ Icc 1 (k - 2), AcyclicOn E (bfsLayer E v s)) :
    q + 3 ≤ (bfsLayer E v k).card ∨
      ((bfsLayer E v k).card = q + 2 ∧
        ∃ N' ⊆ bfsLayer E v (k - 1),
          q + 1 ≤ N'.card ∧ StronglyConnectedOn E N' ∧
          ∀ z ∈ N', outN E z ⊆ N' ∪ bfsLayer E v k) :=
  (first_drop_is_minFan (by omega) (by omega) (by omega) hk2 hkb hfree hCH hmin v hsize hacyc).2

/-- **Corollary (`FirstDropIsMinFan` on `r = q + 4`, ALL `q ≥ 8`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** -/
theorem first_drop_is_minFan_subdiag4 {E : V → V → Prop} {q k : ℕ}
    (hq : 8 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 4 ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = q + 4)
    (hacyc : ∀ s ∈ Icc 1 (k - 2), AcyclicOn E (bfsLayer E v s)) :
    q + 4 ≤ (bfsLayer E v k).card ∨
      ((bfsLayer E v k).card = q + 3 ∧
        ∃ N' ⊆ bfsLayer E v (k - 1),
          q + 1 ≤ N'.card ∧ StronglyConnectedOn E N' ∧
          ∀ z ∈ N', outN E z ⊆ N' ∪ bfsLayer E v k) :=
  (first_drop_is_minFan (by omega) (by omega) (by omega) hk2 hkb hfree hCH hmin v hsize hacyc).2

/-- **Corollary (`FirstDropIsMinFan` on Linear Cone `r ≤ 1.5 q`, ALL `q ≥ 8`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):** -/
theorem first_drop_is_minFan_linear_cone_3_2 {E : V → V → Prop} {q r k : ℕ}
    (hq : 8 ≤ q) (hr1 : 1 ≤ r) (hslope : 2 * r ≤ 3 * q)
    (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hsize : ∀ s ∈ Icc 1 (k - 1), (bfsLayer E v s).card = r)
    (hacyc : ∀ s ∈ Icc 1 (k - 2), AcyclicOn E (bfsLayer E v s)) :
    r ≤ (bfsLayer E v k).card ∨
      ((bfsLayer E v k).card = r - 1 ∧
        ∃ N' ⊆ bfsLayer E v (k - 1),
          q + 1 ≤ N'.card ∧ StronglyConnectedOn E N' ∧
          ∀ z ∈ N', outN E z ⊆ N' ∪ bfsLayer E v k) :=
  (first_drop_is_minFan (by omega) hr1 (by omega) hk2 hkb hfree hCH hmin v hsize hacyc).2

end NADExact

/-! ### 5. Theorem 3 (`NAD-DEPTH3-BLOAT`, ALL Bloat `E ≥ 0`) & Theorem 4 (`NAD-LARGE-BLOAT`) -/

section BloatTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Self-contained 3-line Triangular Index Lemma with bloat `e₂ ≥ 0` (used for `E = 1` below). -/
private def Fset2 (E : V → V → Prop) (S₁ S₂ : Finset V) (t : ℕ) (u : V) : Finset V :=
  S₂.filter (fun y => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)

omit [Fintype V] in
private lemma Fset2_mono {E : V → V → Prop} {S₁ S₂ : Finset V} {a b : ℕ} (hab : a ≤ b) (u : V) :
    Fset2 E S₁ S₂ a u ⊆ Fset2 E S₁ S₂ b u := fun _y hy =>
  mem_filter.mpr ⟨(mem_filter.mp hy).1, reachPosLe_mono_len hab (mem_filter.mp hy).2⟩

omit [Fintype V] in
private lemma Fset2_shift {E : V → V → Prop} {S₁ S₂ : Finset V} {t : ℕ} {u w : V}
    (hu : u ∈ S₁) (hw : w ∈ S₁) (huw : E u w) :
    Fset2 E S₁ S₂ t u ⊆ Fset2 E S₁ S₂ (t + 1) w := fun _y hy =>
  mem_filter.mpr ⟨(mem_filter.mp hy).1,
    reachPosLe_append (mem_filter.mp hy).2 ⟨mem_union_left S₂ hu, mem_union_left S₂ hw, huw⟩⟩

omit [Fintype V] in
private lemma outDeg_S1_ge_Fset2_sub {E : V → V → Prop} {q r e₂ : ℕ}
    {S₁ S₂ : Finset V} (hq : 2 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard2 : S₂.card = r + e₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    {u : V} (hu : u ∈ S₁) :
    (Fset2 E S₁ S₂ (q - 1) u).card - e₂ ≤ (S₁.filter (fun w => E u w)).card := by
  have hsplit : ((S₁ ∪ S₂).filter (fun w => E u w)).card =
      (S₁.filter (fun w => E u w)).card + (S₂.filter (fun w => E u w)).card := by
    rw [filter_union]; exact card_union_of_disjoint (disjoint_filter_filter hdisj)
  have hforb : Disjoint (S₂.filter (fun w => E u w)) (Fset2 E S₁ S₂ (q - 1) u) := by
    rw [disjoint_left]
    intro y hy1 hy2
    rcases (mem_filter.mp hy2).2 with ⟨m, hm1, hmq, hr⟩
    exact shortFree_no_edge_of_reachPosLe hfree (t := q - 1) (by omega)
      ⟨m, hm1, hmq, reachExact_mono (fun _ _ h => h.2.2) hr⟩ (mem_filter.mp hy1).2
  have hsum2 : (S₂.filter (fun w => E u w)).card + (Fset2 E S₁ S₂ (q - 1) u).card ≤ S₂.card := by
    rw [← card_union_of_disjoint hforb]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hd := hdeg1 u hu
  omega

omit [Fintype V] in
private lemma triangular_index_bloat_Icc {E : V → V → Prop} {q r e₂ : ℕ}
    {S₁ S₂ : Finset V} (hq : 2 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard2 : S₂.card = r + e₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    (e : Fin r ≃ {x // x ∈ S₁})
    (htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → j.1 < i.1) (i : Fin r) :
    ∑ t ∈ Icc 1 (q - 1), ((Fset2 E S₁ S₂ t (e i).1).card - e₂) ≤ i.1 := by
  have hmain : ∀ s ≤ q - 2, ∀ j : Fin r,
      ∑ t ∈ range (s + 1), ((Fset2 E S₁ S₂ (q - 1 - t) (e j).1).card - e₂) ≤ j.1 := by
    intro s
    induction s with
    | zero =>
      intro _ j
      rw [show (0 : ℕ) + 1 = 1 from rfl, range_one, sum_singleton, Nat.sub_zero]
      have hdeg := outDeg_S1_ge_Fset2_sub hq hfree hdisj hcard2 hdeg1 (e j).2
      let outIdx : Finset (Fin r) := univ.filter (fun a => E (e j).1 (e a).1)
      have hbij : (S₁.filter (fun w => E (e j).1 w)).card = outIdx.card := by
        refine card_bij (fun w hw => e.symm ⟨w, (mem_filter.mp hw).1⟩) ?_ ?_ ?_
        · intro w hw
          simp only [outIdx, mem_filter, mem_univ, true_and]
          have hval : (e (e.symm ⟨w, (mem_filter.mp hw).1⟩)).1 = w :=
            congrArg Subtype.val (e.apply_symm_apply _)
          rw [hval]; exact (mem_filter.mp hw).2
        · intro w₁ hw₁ w₂ hw₂ heq
          simpa using congrArg (fun k => (e k).1) heq
        · intro a ha; exact ⟨(e a).1, mem_filter.mpr ⟨(e a).2, (mem_filter.mp ha).2⟩, by simp⟩
      have hsub : outIdx.image Fin.val ⊆ range j.1 := by
        intro n hn; rcases mem_image.mp hn with ⟨a, ha, rfl⟩
        exact mem_range.mpr (htopo j a (mem_filter.mp ha).2)
      have hle : outIdx.card ≤ j.1 := by
        rw [← card_image_of_injective outIdx Fin.val_injective]
        exact (card_le_card hsub).trans_eq (card_range _)
      omega
    | succ s ih =>
      intro hs j
      let outIdx : Finset (Fin r) := univ.filter (fun a => E (e j).1 (e a).1)
      have hdeg := outDeg_S1_ge_Fset2_sub hq hfree hdisj hcard2 hdeg1 (e j).2
      have hbij : (S₁.filter (fun w => E (e j).1 w)).card = outIdx.card := by
        refine card_bij (fun w hw => e.symm ⟨w, (mem_filter.mp hw).1⟩) ?_ ?_ ?_
        · intro w hw
          simp only [outIdx, mem_filter, mem_univ, true_and]
          have hval : (e (e.symm ⟨w, (mem_filter.mp hw).1⟩)).1 = w :=
            congrArg Subtype.val (e.apply_symm_apply _)
          rw [hval]; exact (mem_filter.mp hw).2
        · intro w₁ hw₁ w₂ hw₂ heq
          simpa using congrArg (fun k => (e k).1) heq
        · intro a ha; exact ⟨(e a).1, mem_filter.mpr ⟨(e a).2, (mem_filter.mp ha).2⟩, by simp⟩
      by_cases hout_empty : outIdx = ∅
      · have hzero0 : (Fset2 E S₁ S₂ (q - 1) (e j).1).card - e₂ = 0 := by
          rw [hout_empty, card_empty] at hbij; omega
        have hsum0 : ∑ t ∈ range (s + 2), ((Fset2 E S₁ S₂ (q - 1 - t) (e j).1).card - e₂) = 0 :=
          sum_eq_zero (fun t _ => by
            have := card_le_card (Fset2_mono (E := E) (S₁ := S₁) (S₂ := S₂) (Nat.sub_le (q - 1) t) (e j).1)
            omega)
        rw [show s + 1 + 1 = s + 2 from rfl, hsum0]; exact Nat.zero_le _
      · let B := ∑ t ∈ range (s + 1), ((Fset2 E S₁ S₂ (q - 1 - (t + 1)) (e j).1).card - e₂)
        have ha_ge : ∀ a ∈ outIdx, B ≤ a.1 ∧ a.1 < j.1 := by
          intro a ha
          have hja : E (e j).1 (e a).1 := (mem_filter.mp ha).2
          refine ⟨?_, htopo j a hja⟩
          calc B ≤ ∑ t ∈ range (s + 1), ((Fset2 E S₁ S₂ (q - 1 - t) (e a).1).card - e₂) :=
                sum_le_sum (fun t ht => by
                  have ht' : t ≤ s := Nat.lt_succ_iff.mp (mem_range.mp ht)
                  have hsh := Fset2_shift (S₂ := S₂) (t := q - 1 - (t + 1)) (e j).2 (e a).2 hja
                  rw [show q - 1 - (t + 1) + 1 = q - 1 - t by omega] at hsh
                  exact Nat.sub_le_sub_right (card_le_card hsh) e₂)
            _ ≤ a.1 := ih (by omega) a
        have hsub : outIdx.image Fin.val ⊆ Ico B j.1 := by
          intro n hn; rcases mem_image.mp hn with ⟨a, ha, rfl⟩
          exact mem_Ico.mpr (ha_ge a ha)
        rcases nonempty_iff_ne_empty.mpr hout_empty with ⟨a0, ha0⟩
        have hBj : B < j.1 := lt_of_le_of_lt (ha_ge a0 ha0).1 (ha_ge a0 ha0).2
        have hband : outIdx.card ≤ j.1 - B := by
          rw [← card_image_of_injective outIdx Fin.val_injective]
          exact (card_le_card hsub).trans_eq (Nat.card_Ico B j.1)
        have hsplit : ∑ t ∈ range (s + 2), ((Fset2 E S₁ S₂ (q - 1 - t) (e j).1).card - e₂) =
            ((Fset2 E S₁ S₂ (q - 1) (e j).1).card - e₂) + B := by
          rw [sum_range_succ']; simp only [Nat.sub_zero, add_comm]; rfl
        rw [show s + 1 + 1 = s + 2 from rfl, hsplit]
        omega
  have hbij : ∑ t ∈ Icc 1 (q - 1), ((Fset2 E S₁ S₂ t (e i).1).card - e₂) =
      ∑ t ∈ range (q - 2 + 1), ((Fset2 E S₁ S₂ (q - 1 - t) (e i).1).card - e₂) := by
    refine sum_bij (fun t _ => q - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_Icc] at ht; rw [mem_range]; omega
    · intro t₁ ht₁ t₂ ht₂ heq; rw [mem_Icc] at ht₁ ht₂; omega
    · intro t ht; rw [mem_range] at ht
      exact ⟨q - 1 - t, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [mem_Icc] at ht; rw [show q - 1 - (q - 1 - t) = t by omega]
  rw [hbij]
  exact hmain (q - 2) (le_refl _) i

/-- A walk of length `m ≥ 1` starting in `S₂`, staying in `S₂` for `m` vertices, ending at `u ∈ S₁`. -/
private def ReachViaS2 (E : V → V → Prop) (S₁ S₂ : Finset V) : ℕ → V → V → Prop
  | 0, _, _ => False
  | 1, y, u => y ∈ S₂ ∧ u ∈ S₁ ∧ E y u
  | m + 2, y, u => y ∈ S₂ ∧ ∃ z ∈ S₂, E y z ∧ ReachViaS2 E S₁ S₂ (m + 1) z u

omit [Fintype V] [DecidableEq V] in
private lemma reachViaS2_target {E : V → V → Prop} {S₁ S₂ : Finset V} :
    ∀ {m : ℕ} {y u : V}, ReachViaS2 E S₁ S₂ m y u → u ∈ S₁ := by
  intro m; induction m with
  | zero => intro _ _ h; exact False.elim h
  | succ m ih =>
    cases m with
    | zero => rintro _ _ ⟨_, hu, _⟩; exact hu
    | succ m => rintro _ _ ⟨_, _, _, _, h⟩; exact ih h

omit [Fintype V] in
private lemma reachViaS2_collect {E : V → V → Prop} {S₁ S₂ : Finset V} (hacyc2 : AcyclicOn E S₂) :
    ∀ {m : ℕ} {y u : V}, ReachViaS2 E S₁ S₂ m y u →
      ∃ c : Fin m → V, Function.Injective c ∧
        (∀ j : Fin m, c j ∈ S₂) ∧
        (∀ j : Fin m, ReachExact (SubE E (S₁ ∪ S₂)) (j.1 + 1) (c j) u) ∧
        (∀ j : Fin m, ReachExact (SubE E S₂) (m - 1 - j.1) y (c j)) := by
  intro m; induction m with
  | zero => intro _ _ h; exact False.elim h
  | succ m ih =>
    cases m with
    | zero =>
      rintro y u ⟨hy, hu, hyu⟩
      refine ⟨fun _ => y, fun a b _ => Fin.ext (by omega), fun _ => hy, ?_, ?_⟩
      · intro j; rw [show j.1 = 0 by omega]
        exact ⟨y, rfl, ⟨mem_union_right S₁ hy, mem_union_left S₂ hu, hyu⟩⟩
      · intro j; rw [show j.1 = 0 by omega]; rfl
    | succ m =>
      rintro y u ⟨hy, z, hz, hyz, hrest⟩
      rcases ih hrest with ⟨c', hc'_inj, hc'_mem, hc'_toU, hc'_fromZ⟩
      let c : Fin (m + 2) → V := fun j => if h : j.1 < m + 1 then c' ⟨j.1, h⟩ else y
      have hy_not_in : ∀ j : Fin (m + 1), c' j ≠ y := by
        intro j heq
        have hstep : ReachExact (SubE E S₂) 1 y z := ⟨y, rfl, ⟨hy, hz, hyz⟩⟩
        have htot := reachExact_trans hstep (heq ▸ hc'_fromZ j)
        exact hacyc2 (1 + (m - j.1)) (by omega) y htot
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 < m + 1 <;> by_cases hb : b.1 < m + 1
        · simp only [c, ha, hb, ↓reduceDIte] at hab
          exact Fin.ext (by simpa using congrArg Fin.val (hc'_inj hab))
        · simp only [c, ha, hb, ↓reduceDIte] at hab; exact (hy_not_in ⟨a.1, ha⟩ hab).elim
        · simp only [c, ha, hb, ↓reduceDIte] at hab; exact (hy_not_in ⟨b.1, hb⟩ hab.symm).elim
        · exact Fin.ext (by omega)
      · intro j
        by_cases hj : j.1 < m + 1
        · simp only [c, hj, ↓reduceDIte]; exact hc'_mem ⟨j.1, hj⟩
        · simp only [c, hj, ↓reduceDIte]; exact hy
      · intro j; by_cases hj : j.1 < m + 1
        · simp only [c, hj, ↓reduceDIte]; exact hc'_toU ⟨j.1, hj⟩
        · simp only [c, hj, ↓reduceDIte]
          have hj' : j.1 = m + 1 := by omega
          rw [hj']
          have h1 : ReachExact (SubE E (S₁ ∪ S₂)) 1 y z :=
            ⟨y, rfl, ⟨mem_union_right S₁ hy, mem_union_right S₁ hz, hyz⟩⟩
          have h2 : ReachExact (SubE E (S₁ ∪ S₂)) (m + 1) z u := by
            have := hc'_toU ⟨m, Nat.lt_succ_self m⟩
            have h0 : z = c' ⟨m, Nat.lt_succ_self m⟩ := by
              have hz' := hc'_fromZ ⟨m, Nat.lt_succ_self m⟩
              rw [show m + 1 - 1 - m = 0 by omega] at hz'
              exact hz'
            rw [h0]; exact this
          have htot := reachExact_trans h1 h2
          rwa [Nat.add_comm] at htot
      · intro j; by_cases hj : j.1 < m + 1
        · simp only [c, hj, ↓reduceDIte]
          have h1 : ReachExact (SubE E S₂) 1 y z := ⟨y, rfl, ⟨hy, hz, hyz⟩⟩
          have htot := reachExact_trans h1 (hc'_fromZ ⟨j.1, hj⟩)
          rwa [show 1 + (m + 1 - 1 - j.1) = m + 2 - 1 - j.1 by omega] at htot
        · simp only [c, hj, ↓reduceDIte]
          rw [show m + 2 - 1 - j.1 = 0 by omega]; rfl

/-- **Theorem 3 (`E = 1` Slice — 100% Unconditional, ALL `q ≥ 5`, ALL `1 ≤ r ≤ 2q − 5`):**
    If `L₁(v)` (`|L₁| = r`) and `L₂(v)` (`|L₂| = r + 1`) are acyclic, then `3 * r ≤ |P(v, 3)|`
    (equivalently `r - 1 ≤ |L₃(v)|`). -/
theorem nad_depth3_bloat_E1 {E : V → V → Prop} {q r : ℕ}
    (hq : 5 ≤ q) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q - 5)
    (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hL1 : (bfsLayer E v 1).card = r) (hL2 : (bfsLayer E v 2).card = r + 1)
    (hacyc1 : AcyclicOn E (bfsLayer E v 1)) (hacyc2 : AcyclicOn E (bfsLayer E v 2)) :
    3 * r ≤ (puncture E v 3).card := by
  have hpunc : (puncture E v 3).card =
      (bfsLayer E v 1).card + (bfsLayer E v 2).card + (bfsLayer E v 3).card := by
    rw [puncture_card_eq_sum]
    have hIcc : Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    simp [add_assoc]
  by_contra hlt
  push Not at hlt
  have hL3 : (bfsLayer E v 3).card ≤ r - 2 := by omega
  set S₁ := bfsLayer E v 1
  set S₂ := bfsLayer E v 2
  have hdisj : Disjoint S₁ S₂ := bfsLayer_disj E v (by decide)
  have hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card := by
    intro u hu
    have hsub := bfsLayer_out_sub hfree v (s := 1) (le_refl 1) (by omega) hu
    have hIcc : (Icc 1 2).biUnion (bfsLayer E v) = S₁ ∪ S₂ := by
      have : Icc 1 2 = {1, 2} := by decide
      rw [this]; simp [S₁, S₂]
    rw [hIcc] at hsub
    exact (hmin u).trans (card_le_card (fun w hw => mem_filter.mpr ⟨hsub hw, (mem_filter.mp hw).2⟩))
  -- Every y ∈ S₂ has d⁺_{S₁ ∪ S₂}(y) ≥ 2 (since |L₃| ≤ r - 2)!
  have hdeg2 : ∀ y ∈ S₂, 2 ≤ ((S₁ ∪ S₂).filter (fun w => E y w)).card := by
    intro y hy
    have hsub := bfsLayer_out_sub hfree v (s := 2) (by omega) (by omega) hy
    have hIcc : (Icc 1 3).biUnion (bfsLayer E v) = (S₁ ∪ S₂) ∪ bfsLayer E v 3 := by
      have : Icc 1 3 = {1, 2, 3} := by decide
      rw [this]; simp [S₁, S₂, union_assoc]
    rw [hIcc] at hsub
    have hsplit : outN E y ⊆ (S₁ ∪ S₂).filter (fun w => E y w) ∪ bfsLayer E v 3 := by
      intro w hw
      rcases mem_union.mp (hsub hw) with h12 | h3
      · exact mem_union_left _ (mem_filter.mpr ⟨h12, (mem_filter.mp hw).2⟩)
      · exact mem_union_right _ h3
    have hle := ((hmin y).trans (card_le_card hsplit)).trans (card_union_le _ _)
    omega
  rcases exists_desc_topo_order S₁ hacyc1 with ⟨e0, htopo0⟩
  let e : Fin r ≃ {x // x ∈ S₁} := (finCongr hL1.symm).trans e0
  have htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → j.1 < i.1 := fun i j hij =>
    htopo0 (finCongr hL1.symm i) (finCongr hL1.symm j) hij
  -- Split on whether ANY S₂-walk into S₁ of length m ≥ 3 exists!
  by_cases hlong : ∃ m ≥ 3, ∃ y u, ReachViaS2 E S₁ S₂ m y u
  · rcases hlong with ⟨m, hm3, y, u, hwalk⟩
    have huS₁ : u ∈ S₁ := reachViaS2_target hwalk
    let i₀ := e.symm ⟨u, huS₁⟩
    have hi₀_eq : (e i₀).1 = u := by simp [i₀]
    have htri := triangular_index_bloat_Icc (e₂ := 1) (by omega) hfree hdisj hL2 hdeg1 e htopo i₀
    rw [hi₀_eq] at htri
    rcases reachViaS2_collect hacyc2 hwalk with ⟨c, hc_inj, hc_mem, hc_toU, _⟩
    have hF_ge : ∀ t, min t m ≤ (Fset2 E S₁ S₂ t u).card := by
      intro t
      let f : Fin (min t m) → V := fun j => c ⟨j.1, lt_of_lt_of_le j.2 (min_le_right t m)⟩
      have hfinj : Function.Injective f := fun a b hab =>
        Fin.ext (by simpa using congrArg Fin.val (hc_inj hab))
      have hsub : (univ : Finset (Fin (min t m))).image f ⊆ Fset2 E S₁ S₂ t u := by
        intro x hx; rcases mem_image.mp hx with ⟨j, _, rfl⟩
        let j' : Fin m := ⟨j.1, lt_of_lt_of_le j.2 (min_le_right t m)⟩
        refine mem_filter.mpr ⟨hc_mem j', ⟨j'.1 + 1, by omega, ?_, hc_toU j'⟩⟩
        have hlt_t : j.1 < t := lt_of_lt_of_le j.2 (min_le_left t m)
        have hj'_val : j'.1 = j.1 := rfl
        omega
      calc min t m = ((univ : Finset (Fin (min t m))).image f).card := by
              rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
        _ ≤ (Fset2 E S₁ S₂ t u).card := card_le_card hsub
    -- Since m ≥ 3, min t m - 1 ≥ min t 3 - 1 for all t ∈ Icc 1 (q - 1)!
    have hsum_ge : 2 * q - 5 ≤ ∑ t ∈ Icc 1 (q - 1), ((Fset2 E S₁ S₂ t u).card - 1) := by
      have hsplit : Icc 1 (q - 1) = {1, 2} ∪ Icc 3 (q - 1) := by
        ext t; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
      have hdisj_I : Disjoint ({1, 2} : Finset ℕ) (Icc 3 (q - 1)) := by
        rw [disjoint_left]; intro t h1 h2; simp only [mem_insert, mem_singleton, mem_Icc] at h1 h2; omega
      rw [hsplit, sum_union hdisj_I]
      have h2_ge : 1 ≤ (Fset2 E S₁ S₂ 2 u).card - 1 := by have := hF_ge 2; omega
      have h12 : 1 ≤ ∑ t ∈ ({1, 2} : Finset ℕ), ((Fset2 E S₁ S₂ t u).card - 1) := by
        have h2mem : (2 : ℕ) ∈ ({1, 2} : Finset ℕ) := by decide
        exact le_trans h2_ge
          (single_le_sum (f := fun t => (Fset2 E S₁ S₂ t u).card - 1) (fun _ _ => Nat.zero_le _) h2mem)
      have h3_ge : 2 * (q - 3) ≤ ∑ t ∈ Icc 3 (q - 1), ((Fset2 E S₁ S₂ t u).card - 1) := by
        calc 2 * (q - 3) = (Icc 3 (q - 1)).card * 2 := by rw [Nat.card_Icc]; omega
          _ = ∑ _t ∈ Icc 3 (q - 1), 2 := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ t ∈ Icc 3 (q - 1), ((Fset2 E S₁ S₂ t u).card - 1) :=
              sum_le_sum (fun t ht => by
                have ht3 := (mem_Icc.mp ht).1
                have := hF_ge t; omega)
      omega
    have hi₀_lt : i₀.1 < r := i₀.2
    omega
  · -- Case 2: NO S₂-walk of length ≥ 3 into S₁!
    -- Then every w ∈ S₂ reaches ≥ 2 distinct vertices of S₁ inside S₁ ∪ S₂ in ≤ 2 steps!
    push Not at hlong
    -- Every sink of S₂ sends ≥ 2 arcs directly to S₁
    have hsink_to_S1 : ∀ y ∈ S₂, (∀ z ∈ S₂, ¬ E y z) → 2 ≤ (S₁.filter (fun u => E y u)).card := by
      intro y hy hsink
      have hsub : (S₁ ∪ S₂).filter (fun w => E y w) ⊆ S₁.filter (fun u => E y u) := by
        intro w hw
        rcases mem_filter.mp hw with ⟨hw12, hyw⟩
        rcases mem_union.mp hw12 with hw1 | hw2
        · exact mem_filter.mpr ⟨hw1, hyw⟩
        · exact (hsink w hw2 hyw).elim
      exact (hdeg2 y hy).trans (card_le_card hsub)
    -- Every y ∈ S₂ reaches SOME vertex of S₁ via ReachViaS2 of length ≥ 1 (strong induction on S₂)
    have hreach_S1 : ∀ y ∈ S₂, ∃ m, 1 ≤ m ∧ ∃ u, ReachViaS2 E S₁ S₂ m y u := by
      rcases exists_desc_topo_order S₂ hacyc2 with ⟨e2, htopo2⟩
      have hby : ∀ n, ∀ hn : n < S₂.card,
          ∃ m, 1 ≤ m ∧ ∃ u, ReachViaS2 E S₁ S₂ m (e2 ⟨n, hn⟩).1 u := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro hn
          let y := (e2 ⟨n, hn⟩).1
          have hy : y ∈ S₂ := (e2 ⟨n, hn⟩).2
          rcases card_pos.mp (by have := hdeg2 y hy; omega : 0 < ((S₁ ∪ S₂).filter (fun w => E y w)).card) with
            ⟨w, hw⟩
          rcases mem_filter.mp hw with ⟨hw12, hyw⟩
          rcases mem_union.mp hw12 with hw1 | hw2
          · exact ⟨1, le_refl 1, w, ⟨hy, hw1, hyw⟩⟩
          · let j := e2.symm ⟨w, hw2⟩
            have hj_eq : (e2 j).1 = w := by simp [j]
            have hjlt : j.1 < n := htopo2 ⟨n, hn⟩ j (by simpa [y, hj_eq] using hyw)
            rcases ih j.1 hjlt j.2 with ⟨m, hm1, u, hr⟩
            rw [hj_eq] at hr
            cases m with
            | zero => omega
            | succ m' => exact ⟨m' + 2, by omega, u, ⟨hy, w, hw2, hyw, hr⟩⟩
      intro y hy
      let j := e2.symm ⟨y, hy⟩
      have hj_eq : (e2 j).1 = y := by simp [j]
      rw [← hj_eq]
      exact hby j.1 j.2
    -- Every y ∈ S₂ reaches ≥ 2 vertices of S₁ in ≤ 2 steps!
    have hy_reach2 : ∀ y ∈ S₂,
        2 ≤ (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) 2 y u)).card := by
      intro y hy
      by_cases hsink : ∀ z ∈ S₂, ¬ E y z
      · have hsub : S₁.filter (fun u => E y u) ⊆
            S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) 2 y u) := by
          intro u hu
          rcases mem_filter.mp hu with ⟨hu1, hyu⟩
          exact mem_filter.mpr ⟨hu1, ⟨1, le_refl 1, by omega,
            reachExact_one_iff.mpr ⟨mem_union_right S₁ hy, mem_union_left S₂ hu1, hyu⟩⟩⟩
        exact (hsink_to_S1 y hy hsink).trans (card_le_card hsub)
      · push Not at hsink
        rcases hsink with ⟨z, hzS₂, hyz⟩
        -- z MUST be a sink of S₂ (otherwise y → z → z' → ... → u gives a walk of length ≥ 3!)
        have hz_sink : ∀ w ∈ S₂, ¬ E z w := by
          intro w hwS₂ hzw
          rcases hreach_S1 w hwS₂ with ⟨m, hm1, u, hwu⟩
          cases m with
          | zero => omega
          | succ m' =>
            exact hlong (m' + 3) (by omega) y u ⟨hy, z, hzS₂, hyz, ⟨hzS₂, w, hwS₂, hzw, hwu⟩⟩
        have hsub : S₁.filter (fun u => E z u) ⊆
            S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) 2 y u) := by
          intro u hu
          rcases mem_filter.mp hu with ⟨hu1, hzu⟩
          exact mem_filter.mpr ⟨hu1, ⟨2, by omega, le_refl 2,
            ⟨z, reachExact_one_iff.mpr ⟨mem_union_right S₁ hy, mem_union_right S₁ hzS₂, hyz⟩,
              ⟨mem_union_right S₁ hzS₂, mem_union_left S₂ hu1, hzu⟩⟩⟩⟩
        exact (hsink_to_S1 z hzS₂ hz_sink).trans (card_le_card hsub)
    -- Pigeonhole: ∑_{u ∈ S₁} |F_2(u)| = ∑_{y ∈ S₂} |{u ∈ S₁ : dist ≤ 2}| ≥ 2 * (r + 1) > 2 * r!
    have hsum_F2 : 2 * (r + 1) ≤ ∑ u ∈ S₁, (Fset2 E S₁ S₂ 2 u).card := by
      have hflip : ∑ u ∈ S₁, (Fset2 E S₁ S₂ 2 u).card =
          ∑ y ∈ S₂, (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) 2 y u)).card := by
        simp only [Fset2, card_filter]
        exact sum_comm
      rw [hflip]
      calc 2 * (r + 1) = S₂.card * 2 := by rw [hL2, mul_comm]
        _ = ∑ _y ∈ S₂, 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ S₂, (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) 2 y u)).card :=
            sum_le_sum hy_reach2
    have hex_u : ∃ u ∈ S₁, 3 ≤ (Fset2 E S₁ S₂ 2 u).card := by
      by_contra hno
      push Not at hno
      have hle : ∑ u ∈ S₁, (Fset2 E S₁ S₂ 2 u).card ≤ 2 * r := by
        calc ∑ u ∈ S₁, (Fset2 E S₁ S₂ 2 u).card
            ≤ ∑ _u ∈ S₁, 2 := sum_le_sum (fun u hu => by have := hno u hu; omega)
          _ = S₁.card * 2 := by rw [sum_const, smul_eq_mul]
          _ = 2 * r := by rw [hL1, mul_comm]
      omega
    rcases hex_u with ⟨uStar, huStar, hF2_ge3⟩
    let iStar := e.symm ⟨uStar, huStar⟩
    have hiStar_eq : (e iStar).1 = uStar := by simp [iStar]
    have htri := triangular_index_bloat_Icc (e₂ := 1) (by omega) hfree hdisj hL2 hdeg1 e htopo iStar
    rw [hiStar_eq] at htri
    have hsum_ge : 2 * (q - 2) ≤ ∑ t ∈ Icc 1 (q - 1), ((Fset2 E S₁ S₂ t uStar).card - 1) := by
      calc 2 * (q - 2)
          = (Icc 2 (q - 1)).card * 2 := by rw [Nat.card_Icc]; omega
        _ = ∑ _t ∈ Icc 2 (q - 1), 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ Icc 2 (q - 1), ((Fset2 E S₁ S₂ t uStar).card - 1) :=
            sum_le_sum (fun t ht => by
              have hle := card_le_card (Fset2_mono (E := E) (S₁ := S₁) (S₂ := S₂) (mem_Icc.mp ht).1 uStar)
              omega)
        _ ≤ ∑ t ∈ Icc 1 (q - 1), ((Fset2 E S₁ S₂ t uStar).card - 1) :=
            sum_le_sum_of_subset (fun t ht => mem_Icc.mpr ⟨by have := (mem_Icc.mp ht).1; omega, (mem_Icc.mp ht).2⟩)
    have hiStar_lt : iStar.1 < r := iStar.2
    omega

/-- **Theorem 4 (`NAD-LARGE-BLOAT` — ALL `q ≥ 3`, ALL `2 ≤ k ≤ q`, General `(r, E)`):**
    In any `q`-free digraph satisfying `AboveDiagCH E q` (already proved unconditionally in
    `AboveDiagonalAll.lean`), if `|P(v, k - 1)| = (k - 1) * r + E` and `|P(v, k)| < k * r`
    (a net drop with cumulative bloat `E`), then `q * min q (1 + E) < (k - 1) * r + E`. -/
theorem nad_large_bloat {E : V → V → Prop} {q r k Bloat : ℕ}
    (hk2 : 2 ≤ k) (hkq : k ≤ q)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hprev : (puncture E v (k - 1)).card = (k - 1) * r + Bloat)
    (hdrop : (puncture E v k).card < k * r) :
    q * min q (1 + Bloat) < (k - 1) * r + Bloat := by
  have hP_split : (puncture E v k).card =
      (puncture E v (k - 1)).card + (bfsLayer E v k).card := by
    rw [puncture_card_eq_sum, puncture_card_eq_sum]
    have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext t; simp only [mem_Icc, mem_insert]; omega
    have hnot : k ∉ Icc 1 (k - 1) := by simp; omega
    rw [hIcc, sum_insert hnot, add_comm]
  have hmul_kr : (k - 1) * r + r = k * r := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hLk_le : (bfsLayer E v k).card + 1 + Bloat ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  set H := puncture E v (k - 1)
  have hH_ne : H.Nonempty := card_pos.mp (by
    rw [hprev]
    have hk1 : 1 ≤ k - 1 := by omega
    have : 1 ≤ (k - 1) * r := Nat.mul_pos hk1 hr1
    omega)
  have hH_deg : ∀ x ∈ H, min q (1 + Bloat) ≤ (H.filter (fun y => E x y)).card := by
    intro x hx
    have hout := puncture_out_sub hfree v hkq hx
    have hP_union : puncture E v k = H ∪ bfsLayer E v k := by
      dsimp only [H]
      rw [puncture_eq_biUnion, puncture_eq_biUnion]
      have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, biUnion_insert, union_comm]
    have hsub : outN E x ⊆ H.filter (fun y => E x y) ∪ bfsLayer E v k := by
      intro y hy
      rcases mem_union.mp (hP_union ▸ hout hy) with hH | hLk
      · exact mem_union_left _ (mem_filter.mpr ⟨hH, (mem_filter.mp hy).2⟩)
      · exact mem_union_right _ hLk
    have hle := ((hmin x).trans (card_le_card hsub)).trans (card_union_le _ _)
    omega
  have hres := hCH H (min q (1 + Bloat)) (by omega) (min_le_left _ _) hH_ne hH_deg
  rwa [hprev] at hres

/-- **Theorem 3 (`NAD-DEPTH3-BLOAT` — ALL Bloat `E ≥ 0`, ALL `q ≥ 6`, `2 * r ≤ 3 * q − 2` & `r ≤ 2 * q − 5`):**
    If `L₁(v)` (`|L₁| = r`) and `L₂(v)` (`|L₂| = r + E`) are acyclic, then `3 * r ≤ |P(v, 3)|`
    for EVERY bloat `E ≥ 0`! Covers `r = q + 2` (`q ≥ 7`), `r = q + 3` (`q ≥ 8`), `r = q + 4`
    (`q ≥ 10`), and the entire `r ≤ 1.25 q` cone (`q ≥ 8`)! -/
theorem nad_depth3_bloat_all {E : V → V → Prop} {q r Bloat : ℕ}
    (hq : 6 ≤ q) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ 3 * q - 2) (hr3 : r ≤ 2 * q - 5)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hL1 : (bfsLayer E v 1).card = r) (hL2 : (bfsLayer E v 2).card = r + Bloat)
    (hacyc1 : AcyclicOn E (bfsLayer E v 1)) (hacyc2 : AcyclicOn E (bfsLayer E v 2)) :
    3 * r ≤ (puncture E v 3).card := by
  have hpunc3 : (puncture E v 3).card =
      (bfsLayer E v 1).card + (bfsLayer E v 2).card + (bfsLayer E v 3).card := by
    rw [puncture_card_eq_sum]
    have hIcc : Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]; simp [add_assoc]
  have hpunc2 : (puncture E v 2).card = 2 * r + Bloat := by
    rw [puncture_card_eq_sum]
    have hIcc : Icc 1 2 = {1, 2} := by decide
    rw [hIcc]; simp; omega
  rcases Bloat with _ | _ | b
  · -- E = 0: immediate from Theorem 1 (`nad_exact_no_drop` at k = 3)!
    have hr_bound : r ≤ 2 * q - 4 := by omega
    have hL3 := nad_exact_no_drop hq hr1 hr_bound (k := 3) (by omega) (by omega) hfree hmin v
      (fun s hs => by
        have : s = 1 ∨ s = 2 := by rcases mem_Icc.mp hs with ⟨h1, h2⟩; omega
        rcases this with rfl | rfl <;> omega)
      (fun s hs => by
        have : s = 1 ∨ s = 2 := by rcases mem_Icc.mp hs with ⟨h1, h2⟩; omega
        rcases this with rfl | rfl <;> assumption)
    omega
  · -- E = 1: immediate from `nad_depth3_bloat_E1`!
    exact nad_depth3_bloat_E1 (by omega) hr1 hr3 hfree hmin v hL1 hL2 hacyc1 hacyc2
  · -- E = b + 2 ≥ 2: 1-line kill via `nad_large_bloat`!
    by_contra hlt
    push Not at hlt
    have hbig := nad_large_bloat (k := 3) (Bloat := b + 2) (by omega) (by omega) hfree hCH hmin v
      (by rw [show 3 - 1 = 2 from rfl]; exact hpunc2) hlt
    rw [show 3 - 1 = 2 from rfl] at hbig
    by_cases hle : 1 + (b + 2) ≤ q
    · rw [min_eq_right hle] at hbig
      have h2r : 2 * r + 2 ≤ 3 * q := by omega
      have hqb : b ≤ q * b := Nat.le_mul_of_pos_left b (by omega)
      nlinarith
    · rw [min_eq_left (by omega : q ≤ 1 + (b + 2))] at hbig
      have hb_le : 2 * r + (b + 2) < 3 * r := by omega
      have h3r : 6 * r ≤ 9 * q - 6 := by omega
      have hq6 : 9 * q ≤ 2 * (q * q) := by
        obtain ⟨t, rfl⟩ : ∃ t, q = t + 6 := ⟨q - 6, by omega⟩
        nlinarith
      omega

/-- **Corollary (`NAD-DEPTH3-BLOAT` on `r = q + 2`, ALL `q ≥ 7`, ALL Bloat `E ≥ 0`):** -/
theorem nad_depth3_bloat_subdiag2 {E : V → V → Prop} {q Bloat : ℕ}
    (hq : 7 ≤ q) (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 2 ≤ (outN E x).card) (v : V)
    (hL1 : (bfsLayer E v 1).card = q + 2) (hL2 : (bfsLayer E v 2).card = q + 2 + Bloat)
    (hacyc1 : AcyclicOn E (bfsLayer E v 1)) (hacyc2 : AcyclicOn E (bfsLayer E v 2)) :
    3 * (q + 2) ≤ (puncture E v 3).card :=
  nad_depth3_bloat_all (by omega) (by omega) (by omega) (by omega) hfree hCH hmin v hL1 hL2 hacyc1 hacyc2

/-- **Corollary (`NAD-DEPTH3-BLOAT` on `r = q + 3`, ALL `q ≥ 8`, ALL Bloat `E ≥ 0`):** -/
theorem nad_depth3_bloat_subdiag3 {E : V → V → Prop} {q Bloat : ℕ}
    (hq : 8 ≤ q) (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 3 ≤ (outN E x).card) (v : V)
    (hL1 : (bfsLayer E v 1).card = q + 3) (hL2 : (bfsLayer E v 2).card = q + 3 + Bloat)
    (hacyc1 : AcyclicOn E (bfsLayer E v 1)) (hacyc2 : AcyclicOn E (bfsLayer E v 2)) :
    3 * (q + 3) ≤ (puncture E v 3).card :=
  nad_depth3_bloat_all (by omega) (by omega) (by omega) (by omega) hfree hCH hmin v hL1 hL2 hacyc1 hacyc2

/-- **Corollary (`NAD-DEPTH3-BLOAT` on `r = q + 4`, ALL `q ≥ 10`, ALL Bloat `E ≥ 0`):** -/
theorem nad_depth3_bloat_subdiag4 {E : V → V → Prop} {q Bloat : ℕ}
    (hq : 10 ≤ q) (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 4 ≤ (outN E x).card) (v : V)
    (hL1 : (bfsLayer E v 1).card = q + 4) (hL2 : (bfsLayer E v 2).card = q + 4 + Bloat)
    (hacyc1 : AcyclicOn E (bfsLayer E v 1)) (hacyc2 : AcyclicOn E (bfsLayer E v 2)) :
    3 * (q + 4) ≤ (puncture E v 3).card :=
  nad_depth3_bloat_all (by omega) (by omega) (by omega) (by omega) hfree hCH hmin v hL1 hL2 hacyc1 hacyc2

/-- **Corollary (`NAD-LARGE-BLOAT` on `r = q + 2`, ALL `q ≥ 5`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):**
    Any net drop `|P(v, k)| < k * (q + 2)` forces cumulative bloat `E ≤ k − 1`. -/
theorem nad_large_bloat_subdiag2 {E : V → V → Prop} {q k Bloat : ℕ}
    (hq : 5 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 2 ≤ (outN E x).card) (v : V)
    (hprev : (puncture E v (k - 1)).card = (k - 1) * (q + 2) + Bloat)
    (hdrop : (puncture E v k).card < k * (q + 2)) :
    Bloat ≤ k - 1 := by
  by_contra hge
  push Not at hge
  have hbig := nad_large_bloat hk2 (by omega) hfree hCH hmin v hprev hdrop
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hprev hbig hge
  have hk'2 : 2 * k' ≤ q := by omega
  by_cases hle : 1 + Bloat ≤ q
  · rw [min_eq_right hle] at hbig
    have hB : k' + 1 ≤ Bloat := by omega
    nlinarith
  · rw [min_eq_left (by omega : q ≤ 1 + Bloat)] at hbig
    have hP_split : (puncture E v (k' + 1)).card =
        (puncture E v k').card + (bfsLayer E v (k' + 1)).card := by
      rw [puncture_card_eq_sum, puncture_card_eq_sum]
      have hIcc : Icc 1 (k' + 1) = insert (k' + 1) (Icc 1 k') := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      have hnot : k' + 1 ∉ Icc 1 k' := by simp
      rw [hIcc, sum_insert hnot, add_comm]
    have hlt_kr : k' * (q + 2) + Bloat < (k' + 1) * (q + 2) := by omega
    have h2 : 2 * ((k' + 1) * (q + 2)) ≤ 2 * (q * q) + 2 := by
      obtain ⟨t, rfl⟩ : ∃ t, q = t + 5 := ⟨q - 5, by omega⟩
      nlinarith
    omega

/-- **Corollary (`NAD-LARGE-BLOAT` on `r = q + 3`, ALL `q ≥ 5`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):**
    Any net drop `|P(v, k)| < k * (q + 3)` forces cumulative bloat `E ≤ k`. -/
theorem nad_large_bloat_subdiag3 {E : V → V → Prop} {q k Bloat : ℕ}
    (hq : 5 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 3 ≤ (outN E x).card) (v : V)
    (hprev : (puncture E v (k - 1)).card = (k - 1) * (q + 3) + Bloat)
    (hdrop : (puncture E v k).card < k * (q + 3)) :
    Bloat ≤ k := by
  by_contra hge
  push Not at hge
  have hbig := nad_large_bloat hk2 (by omega) hfree hCH hmin v hprev hdrop
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hprev hbig
  have hk'2 : 2 * k' ≤ q := by omega
  by_cases hle : 1 + Bloat ≤ q
  · rw [min_eq_right hle] at hbig
    have hB : k' + 2 ≤ Bloat := by omega
    nlinarith
  · rw [min_eq_left (by omega : q ≤ 1 + Bloat)] at hbig
    have hP_split : (puncture E v (k' + 1)).card =
        (puncture E v k').card + (bfsLayer E v (k' + 1)).card := by
      rw [puncture_card_eq_sum, puncture_card_eq_sum]
      have hIcc : Icc 1 (k' + 1) = insert (k' + 1) (Icc 1 k') := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      have hnot : k' + 1 ∉ Icc 1 k' := by simp
      rw [hIcc, sum_insert hnot, add_comm]
    have hlt_kr : k' * (q + 3) + Bloat < (k' + 1) * (q + 3) := by omega
    have h2 : 2 * ((k' + 1) * (q + 3)) ≤ 2 * (q * q) + 2 := by
      obtain ⟨t, rfl⟩ : ∃ t, q = t + 5 := ⟨q - 5, by omega⟩
      by_cases ht0 : t = 0
      · subst ht0; omega
      · have ht1 : 1 ≤ t := by omega
        nlinarith
    omega

/-- **Corollary (`NAD-LARGE-BLOAT` on `r = q + 4`, ALL `q ≥ 7`, ALL `2 ≤ k ≤ ⌊q/2⌋ + 1`):**
    Any net drop `|P(v, k)| < k * (q + 4)` forces cumulative bloat `E ≤ k`. -/
theorem nad_large_bloat_subdiag4 {E : V → V → Prop} {q k Bloat : ℕ}
    (hq : 7 ≤ q) (hk2 : 2 ≤ k) (hkb : k ≤ q / 2 + 1)
    (hfree : ShortFree E q) (hCH : AboveDiagCH E q)
    (hmin : ∀ x : V, q + 4 ≤ (outN E x).card) (v : V)
    (hprev : (puncture E v (k - 1)).card = (k - 1) * (q + 4) + Bloat)
    (hdrop : (puncture E v k).card < k * (q + 4)) :
    Bloat ≤ k := by
  by_contra hge
  push Not at hge
  have hbig := nad_large_bloat hk2 (by omega) hfree hCH hmin v hprev hdrop
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hprev hbig
  have hk'2 : 2 * k' ≤ q := by omega
  by_cases hle : 1 + Bloat ≤ q
  · rw [min_eq_right hle] at hbig
    have hB : k' + 2 ≤ Bloat := by omega
    nlinarith
  · rw [min_eq_left (by omega : q ≤ 1 + Bloat)] at hbig
    have hP_split : (puncture E v (k' + 1)).card =
        (puncture E v k').card + (bfsLayer E v (k' + 1)).card := by
      rw [puncture_card_eq_sum, puncture_card_eq_sum]
      have hIcc : Icc 1 (k' + 1) = insert (k' + 1) (Icc 1 k') := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      have hnot : k' + 1 ∉ Icc 1 k' := by simp
      rw [hIcc, sum_insert hnot, add_comm]
    have hlt_kr : k' * (q + 4) + Bloat < (k' + 1) * (q + 4) := by omega
    have h2 : 2 * ((k' + 1) * (q + 4)) ≤ 2 * (q * q) + 2 := by
      obtain ⟨t, rfl⟩ : ∃ t, q = t + 7 := ⟨q - 7, by omega⟩
      by_cases ht0 : t = 0
      · subst ht0; omega
      · have ht1 : 1 ≤ t := by omega
        nlinarith
    omega

end BloatTheorems

end

end Core

/-! ### 6. Axiom Guards -/

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_exact_all_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_exact_all_depth

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_exact_subdiag2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_exact_subdiag2

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_exact_subdiag3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_exact_subdiag3

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_exact_subdiag4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_exact_subdiag4

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_exact_linear_cone_5_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_exact_linear_cone_5_4

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_exact_linear_cone_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_exact_linear_cone_3_2

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_depth3_bloat_E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_depth3_bloat_E1

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_depth3_bloat_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_depth3_bloat_all

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_depth3_bloat_subdiag2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_depth3_bloat_subdiag2

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_depth3_bloat_subdiag3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_depth3_bloat_subdiag3

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_depth3_bloat_subdiag4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_depth3_bloat_subdiag4

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_large_bloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_large_bloat

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_large_bloat_subdiag2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_large_bloat_subdiag2

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_large_bloat_subdiag3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_large_bloat_subdiag3

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_large_bloat_subdiag4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_large_bloat_subdiag4

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.nad_inv_arbitrary_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_inv_arbitrary_top

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.first_drop_is_minFan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_drop_is_minFan

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.first_drop_is_minFan_subdiag2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_drop_is_minFan_subdiag2

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.first_drop_is_minFan_subdiag3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_drop_is_minFan_subdiag3

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.first_drop_is_minFan_subdiag4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_drop_is_minFan_subdiag4

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth.first_drop_is_minFan_linear_cone_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_drop_is_minFan_linear_cone_3_2

end LeanCH.Breakthroughs20261207.NoAcyclicDropAllDepth
