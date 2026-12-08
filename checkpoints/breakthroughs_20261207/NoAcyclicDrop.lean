import Mathlib.Tactic

/-!
# The No-Acyclic-Drop (NAD) Quadratic Wall at Depth 3

We formalize the elementary all-`q` quadratic lower bound preventing acyclic BFS layers
`(L₁(v), L₂(v))` of size `(r, r)` from dropping to `|L₃(v)| ≤ r - 1` in any `q`-free
digraph with minimum out-degree `≥ r` (`q ≥ 3`).

## Main Theorems

1. `triangular_index_bound`:
   In a `q`-free digraph `H = S₁ ⊔ S₂` with acyclic `S₁` (topologically ordered `x₀, …, x_{r-1}`),
   `|S₂| = r + e₂`, and `∀ u ∈ S₁, d⁺_H(u) ≥ r`, every `i < r` satisfies
     `∑ t ∈ Icc 1 (q - 1), (|F_t(x_i)| - e₂) ≤ i.1`
   where `F_t(u) = {y ∈ S₂ : dist_H(y, u) ≤ t}`. Works for arbitrary bloat `e₂ ≥ 0`.

2. `nad_bipartite_sharp_dichotomy` & `nad_bipartite_quadratic_bound`:
   For any `q`-free digraph on `S₁ ⊔ S₂` (`q ≥ 3`) with `|S₁| = |S₂| = r`, both `S₁` and `S₂`
   acyclic, `∀ u ∈ S₁, d⁺_H(u) ≥ r`, and `∀ y ∈ S₂, d⁺_H(y) ≥ 1`:
   - `q * (q - 2) ≤ 2 * (r - 1)` for all `q ≥ 3`;
   - exact sharp small-`q` walls: `q = 3 → 4 ≤ r`, `q = 4 → 7 ≤ r`, `q = 5 → 11 ≤ r`;
   - exact chain wall: if `S₂` contains a walk of length `≥ q - 1` into `S₁`, then
     `q * (q - 1) ≤ 2 * (r - 1)` for all `q ≥ 2`.

3. `no_acyclic_drop_depth3` & Capstone Corollaries:
   In any finite `q`-free digraph `(V, E)` (`q ≥ 3`) with `∀ x, r ≤ (outN E x).card`,
   if `v : V` has acyclic `L₁(v)` and `L₂(v)` with `|L₁(v)| = r` and `|L₂(v)| = r`, then
   `r ≤ |L₃(v)|` holds automatically whenever:
   - `2 * (r - 1) < q * (q - 2)` (all `q ≥ 3`),
   - `r = q + 2` for ALL `q ≥ 4` (`no_acyclic_drop_depth3_subdiag2`),
   - `r = q + 3` for ALL `q ≥ 5` (`no_acyclic_drop_depth3_subdiag3`),
   - `4 * r ≤ 5 * q` (`r ≤ 1.25 q`) for ALL `q ≥ 4` (`no_acyclic_drop_depth3_linear_wedge`),
   - `q = 3, r ≤ 3`; `q = 4, r ≤ 6`; `q = 5, r ≤ 10` (`no_acyclic_drop_depth3_exact_small`).
-/

namespace LeanCH.Breakthroughs20261207.NoAcyclicDrop

section Core

open scoped BigOperators
open Finset Classical

noncomputable section

/-! ### 1. Directed paths, `q`-freeness, acyclicity, and BFS layers -/

section BasicDefs

variable {V : Type*}

/-- Exact-length directed walk predicate (`k` arcs from `x` to `y`). -/
def ReachExact (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, ReachExact E k x z ∧ E z y

/-- Bounded-length positive directed walk predicate (`1 ≤ m ≤ k`). -/
def ReachPosLe (E : V → V → Prop) (k : ℕ) (x y : V) : Prop :=
  ∃ m, 1 ≤ m ∧ m ≤ k ∧ ReachExact E m x y

/-- Bounded-length (possibly zero) directed walk predicate (`m ≤ k`). -/
def ReachLe (E : V → V → Prop) (k : ℕ) (x y : V) : Prop :=
  ∃ m, m ≤ k ∧ ReachExact E m x y

/-- `E` has no directed closed walk of length `1 ≤ k ≤ q` (hence no directed cycle of length `≤ q`). -/
def ShortFree (E : V → V → Prop) (q : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ x, ¬ ReachExact E k x x

/-- Subgraph edge relation induced on a vertex subset `S`. -/
def SubE (E : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ E x y

/-- Induced subgraph `E[S]` has no directed closed walk of length `≥ 1`. -/
def AcyclicOn (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ k, 1 ≤ k → ∀ x, ¬ ReachExact (SubE E S) k x x

lemma reachExact_trans {E : V → V → Prop} {a b : ℕ} {x y z : V}
    (h1 : ReachExact E a x y) (h2 : ReachExact E b y z) :
    ReachExact E (a + b) x z := by
  induction b generalizing z with
  | zero =>
    simpa [ReachExact] using h2 ▸ h1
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
  have hcyc : ReachExact E (m + 1) x x := ⟨y, hreach, hyx⟩
  exact hfree (m + 1) (by omega) (by omega) x hcyc

lemma shortFree_no_2cycle {E : V → V → Prop} {q : ℕ} (hq : 2 ≤ q) (hfree : ShortFree E q)
    {x y : V} (hxy : E x y) : ¬ E y x :=
  shortFree_no_edge_of_reachPosLe hfree (t := 1) (by omega)
    ⟨1, le_refl 1, le_refl 1, reachExact_one_iff.mpr hxy⟩

lemma shortFree_no_3cycle {E : V → V → Prop} {q : ℕ} (hq : 3 ≤ q) (hfree : ShortFree E q)
    {x y z : V} (hxy : E x y) (hyz : E y z) : ¬ E z x :=
  shortFree_no_edge_of_reachPosLe hfree (t := 2) (by omega)
    ⟨2, by omega, le_refl 2, ⟨y, reachExact_one_iff.mpr hxy, hyz⟩⟩

lemma reachPosLe_mono_len {E : V → V → Prop} {a b : ℕ} (hab : a ≤ b) {x y : V}
    (h : ReachPosLe E a x y) : ReachPosLe E b x y := by
  rcases h with ⟨m, hm1, hma, hreach⟩
  exact ⟨m, hm1, le_trans hma hab, hreach⟩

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

/-! ### 2. Sinks and topological ordering of finite acyclic subgraphs -/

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
    rw [Fintype.card_coe, Fintype.card_fin]
    omega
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

/-- Every finite acyclic subgraph `S` admits a topological ordering `e : Fin S.card ≃ {x // x ∈ S}`
    with all internal arcs strictly index-decreasing (`E (e i) (e j) → j.1 < i.1`). -/
lemma exists_topo_order_of_acyclic {E : V → V → Prop} (S : Finset V)
    (hacyc : AcyclicOn E S) :
    ∃ e : Fin S.card ≃ {x // x ∈ S}, ∀ i j : Fin S.card, E (e i).1 (e j).1 → j.1 < i.1 := by
  classical
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp hcard
    subst hS
    refine ⟨⟨fun i => Fin.elim0 i, fun x => (Finset.notMem_empty x.1 x.2).elim,
      fun i => Fin.elim0 i, fun x => (Finset.notMem_empty x.1 x.2).elim⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    rcases exists_sink_of_acyclic (Subset.refl S) hacyc hne with ⟨x0, hx0S, hsink⟩
    let S' := S.erase x0
    have hS'_sub : S' ⊆ S := erase_subset x0 S
    have hcard' : S'.card = n := by
      rw [card_erase_of_mem hx0S, hcard]; omega
    rcases ih S' (acyclicOn_subset hS'_sub hacyc) hcard' with ⟨e', he'⟩
    let hcast : Fin (n + 1) ≃ Option (Fin n) :=
      { toFun := fun i => if h : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩
        invFun := fun o => match o with
          | none => ⟨0, by omega⟩
          | some k => ⟨k.1 + 1, by omega⟩
        left_inv := fun i => by
          by_cases h : i.1 = 0
          · simp [h, Fin.ext_iff]
          · simp [h, Fin.ext_iff]; omega
        right_inv := fun o => by
          cases o with
          | none => simp
          | some k => simp }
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
          · simp only [h, ↓reduceDIte]
            exact Subtype.ext h.symm
          · simp [h] }
    let e : Fin (n + 1) ≃ {x // x ∈ S} := hcast.trans e_opt
    refine ⟨e, fun i j hij => ?_⟩
    by_cases hi : i.1 = 0
    · have h0 : hcast i = none := by simp only [hcast, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      have hei : (e i).1 = x0 := by simp [e, e_opt, h0]
      rw [hei] at hij
      exact (hsink (e j).1 (e j).2 hij).elim
    · by_cases hj : j.1 = 0
      · omega
      · let i' : Fin n := ⟨i.1 - 1, by omega⟩
        let j' : Fin n := ⟨j.1 - 1, by omega⟩
        have hsi : hcast i = some i' := by simp only [hcast, Equiv.coe_fn_mk, hi, ↓reduceDIte, i']
        have hsj : hcast j = some j' := by simp only [hcast, Equiv.coe_fn_mk, hj, ↓reduceDIte, j']
        have hei : (e i).1 = (e' i').1 := by simp [e, e_opt, hsi]
        have hej : (e j).1 = (e' j').1 := by simp [e, e_opt, hsj]
        rw [hei, hej] at hij
        have hlt := he' i' j' hij
        change j.1 - 1 < i.1 - 1 at hlt
        omega

end AcyclicOrder

/-! ### 3. The 3-Line Triangular Index Lemma (All `q ≥ 2`, All Bloat `e₂ ≥ 0`) -/

section BipartiteEngine

variable {V : Type*} [DecidableEq V]

/-- Vertices of `S₂` that can reach `u` inside `H = S₁ ∪ S₂` in `1 ≤ m ≤ t` steps. -/
def Fset (E : V → V → Prop) (S₁ S₂ : Finset V) (t : ℕ) (u : V) : Finset V :=
  S₂.filter (fun y => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)

lemma Fset_mono {E : V → V → Prop} {S₁ S₂ : Finset V} {a b : ℕ} (hab : a ≤ b) (u : V) :
    Fset E S₁ S₂ a u ⊆ Fset E S₁ S₂ b u := by
  intro y hy
  simp only [Fset, mem_filter] at hy ⊢
  exact ⟨hy.1, reachPosLe_mono_len hab hy.2⟩

lemma Fset_shift {E : V → V → Prop} {S₁ S₂ : Finset V} {t : ℕ} {u w : V}
    (hu : u ∈ S₁) (hw : w ∈ S₁) (huw : E u w) :
    Fset E S₁ S₂ t u ⊆ Fset E S₁ S₂ (t + 1) w := by
  intro y hy
  simp only [Fset, mem_filter] at hy ⊢
  refine ⟨hy.1, reachPosLe_append hy.2 ?_⟩
  exact ⟨mem_union_left S₂ hu, mem_union_left S₂ hw, huw⟩

/-- Every `u ∈ S₁` is forbidden from pointing to any vertex in `F_{q-1}(u)`, forcing
    `d⁺_{S₁}(u) ≥ |F_{q-1}(u)| - e₂`. -/
lemma outDeg_S1_ge_Fset_sub {E : V → V → Prop} {q r e₂ : ℕ}
    {S₁ S₂ : Finset V} (hq : 2 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard2 : S₂.card = r + e₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    {u : V} (hu : u ∈ S₁) :
    (Fset E S₁ S₂ (q - 1) u).card - e₂ ≤ (S₁.filter (fun w => E u w)).card := by
  have hsplit : ((S₁ ∪ S₂).filter (fun w => E u w)).card =
      (S₁.filter (fun w => E u w)).card + (S₂.filter (fun w => E u w)).card := by
    rw [filter_union]
    exact card_union_of_disjoint (disjoint_filter_filter hdisj)
  have hforb : Disjoint (S₂.filter (fun w => E u w)) (Fset E S₁ S₂ (q - 1) u) := by
    rw [disjoint_left]
    intro y hy1 hy2
    simp only [mem_filter, Fset] at hy1 hy2
    have hreach : ReachPosLe E (q - 1) y u := by
      rcases hy2.2 with ⟨m, hm1, hmq, hr⟩
      exact ⟨m, hm1, hmq, reachExact_mono (fun _ _ h => h.2.2) hr⟩
    exact shortFree_no_edge_of_reachPosLe hfree (t := q - 1) (by omega) hreach hy1.2
  have hsum2 : (S₂.filter (fun w => E u w)).card + (Fset E S₁ S₂ (q - 1) u).card ≤ S₂.card := by
    rw [← card_union_of_disjoint hforb]
    apply card_le_card
    intro y hy
    rcases mem_union.mp hy with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have hd := hdeg1 u hu
  omega

/-- **Triangular Index Lemma (All `q ≥ 2`, All Bloat `e₂ ≥ 0`, Acyclic `S₁`):**
    If `e : Fin r ≃ {x // x ∈ S₁}` is a topological ordering of `S₁` (`E (e i) (e j) → j < i`),
    then for every `s ≤ q - 2` and every `i : Fin r`:
      `∑ t ∈ range (s + 1), ((Fset E S₁ S₂ (q - 1 - t) (e i)).card - e₂) ≤ i.1`. -/
theorem triangular_index_bound {E : V → V → Prop} {q r e₂ : ℕ}
    {S₁ S₂ : Finset V} (hq : 2 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard2 : S₂.card = r + e₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    (e : Fin r ≃ {x // x ∈ S₁})
    (htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → j.1 < i.1) :
    ∀ s ≤ q - 2, ∀ i : Fin r,
      ∑ t ∈ range (s + 1), ((Fset E S₁ S₂ (q - 1 - t) (e i).1).card - e₂) ≤ i.1 := by
  intro s
  induction s with
  | zero =>
    intro _ i
    rw [show (0 : ℕ) + 1 = 1 from rfl, range_one, sum_singleton, Nat.sub_zero]
    have hdeg := outDeg_S1_ge_Fset_sub hq hfree hdisj hcard2 hdeg1 (e i).2
    let outIdx : Finset (Fin r) := univ.filter (fun j => E (e i).1 (e j).1)
    have hbij : (S₁.filter (fun w => E (e i).1 w)).card = outIdx.card := by
      refine card_bij (fun w hw => e.symm ⟨w, (mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        simp only [outIdx, mem_filter, mem_univ, true_and]
        simpa using (mem_filter.mp hw).2
      · intro w₁ hw₁ w₂ hw₂ heq
        have := congrArg (fun k => (e k).1) heq
        simpa using this
      · intro j hj
        refine ⟨(e j).1, ?_, by simp⟩
        exact mem_filter.mpr ⟨(e j).2, (mem_filter.mp hj).2⟩
    have hsub : outIdx ⊆ univ.filter (fun j : Fin r => j.1 < i.1) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ j, htopo i j (mem_filter.mp hj).2⟩
    have hlt_card : (univ.filter (fun j : Fin r => j.1 < i.1)).card = i.1 := by
      let f : Fin i.1 → Fin r := fun k => ⟨k.1, lt_trans k.2 i.2⟩
      have hfinj : Function.Injective f := fun a b hab =>
        Fin.ext (by simpa [f] using congrArg (fun x : Fin r => x.1) hab)
      have heq : univ.filter (fun j : Fin r => j.1 < i.1) = (univ : Finset (Fin i.1)).image f := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, f]
        constructor
        · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
        · rintro ⟨k, rfl⟩; exact k.2
      rw [heq, card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
    have hcard_le : outIdx.card ≤ i.1 := by
      rw [← hlt_card]; exact card_le_card hsub
    omega
  | succ s ih =>
    intro hs i
    let outIdx : Finset (Fin r) := univ.filter (fun j => E (e i).1 (e j).1)
    have hdeg := outDeg_S1_ge_Fset_sub hq hfree hdisj hcard2 hdeg1 (e i).2
    have hbij : (S₁.filter (fun w => E (e i).1 w)).card = outIdx.card := by
      refine card_bij (fun w hw => e.symm ⟨w, (mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        simp only [outIdx, mem_filter, mem_univ, true_and]
        simpa using (mem_filter.mp hw).2
      · intro w₁ hw₁ w₂ hw₂ heq
        have := congrArg (fun k => (e k).1) heq
        simpa using this
      · intro j hj
        refine ⟨(e j).1, ?_, by simp⟩
        exact mem_filter.mpr ⟨(e j).2, (mem_filter.mp hj).2⟩
    have hout_ge : (Fset E S₁ S₂ (q - 1) (e i).1).card - e₂ ≤ outIdx.card := by
      omega
    by_cases hout_empty : outIdx = ∅
    · have hzero0 : (Fset E S₁ S₂ (q - 1) (e i).1).card - e₂ = 0 := by
        rw [hout_empty, card_empty] at hout_ge; omega
      have hsum0 : ∑ t ∈ range (s + 2), ((Fset E S₁ S₂ (q - 1 - t) (e i).1).card - e₂) = 0 := by
        apply sum_eq_zero
        intro t _
        have hle : (Fset E S₁ S₂ (q - 1 - t) (e i).1).card ≤
            (Fset E S₁ S₂ (q - 1) (e i).1).card :=
          card_le_card (Fset_mono (Nat.sub_le _ _) _)
        omega
      rw [show s + 1 + 1 = s + 2 from rfl, hsum0]
      exact Nat.zero_le _
    · let B := ∑ t ∈ range (s + 1), ((Fset E S₁ S₂ (q - 1 - (t + 1)) (e i).1).card - e₂)
      have hj_ge : ∀ j ∈ outIdx, B ≤ j.1 ∧ j.1 < i.1 := by
        intro j hj
        have hij : E (e i).1 (e j).1 := (mem_filter.mp hj).2
        refine ⟨?_, htopo i j hij⟩
        have hih := ih (by omega) j
        calc B
            = ∑ t ∈ range (s + 1), ((Fset E S₁ S₂ (q - 1 - (t + 1)) (e i).1).card - e₂) := rfl
          _ ≤ ∑ t ∈ range (s + 1), ((Fset E S₁ S₂ (q - 1 - t) (e j).1).card - e₂) := by
              apply sum_le_sum
              intro t ht
              have ht' : t ≤ s := Nat.lt_succ_iff.mp (mem_range.mp ht)
              have hshift := Fset_shift (S₂ := S₂) (t := q - 1 - (t + 1)) (e i).2 (e j).2 hij
              have heq_t : q - 1 - (t + 1) + 1 = q - 1 - t := by omega
              rw [heq_t] at hshift
              exact Nat.sub_le_sub_right (card_le_card hshift) e₂
          _ ≤ j.1 := hih
      have hsub_band : outIdx ⊆ univ.filter (fun j : Fin r => B ≤ j.1 ∧ j.1 < i.1) := by
        intro j hj; exact mem_filter.mpr ⟨mem_univ j, hj_ge j hj⟩
      have hne_out : outIdx.Nonempty := nonempty_iff_ne_empty.mpr hout_empty
      rcases hne_out with ⟨j0, hj0⟩
      have hBi : B < i.1 := lt_of_le_of_lt (hj_ge j0 hj0).1 (hj_ge j0 hj0).2
      have hband_card : (univ.filter (fun j : Fin r => B ≤ j.1 ∧ j.1 < i.1)).card = i.1 - B := by
        let f : Fin (i.1 - B) → Fin r := fun k => ⟨B + k.1, by omega⟩
        have hfinj : Function.Injective f := fun a b hab => by
          have := congrArg Fin.val hab; simp [f] at this; exact Fin.ext this
        have heq : univ.filter (fun j : Fin r => B ≤ j.1 ∧ j.1 < i.1) =
            (univ : Finset (Fin (i.1 - B))).image f := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_image, f]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨⟨j.1 - B, by omega⟩, Fin.ext ?_⟩
            dsimp only
            omega
          · rintro ⟨k, rfl⟩
            dsimp only
            exact ⟨Nat.le_add_right B k.1, by have := k.2; omega⟩
        rw [heq, card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
      have hcard_band : outIdx.card ≤ i.1 - B := by
        rw [← hband_card]; exact card_le_card hsub_band
      have hsum_split : ∑ t ∈ range (s + 2), ((Fset E S₁ S₂ (q - 1 - t) (e i).1).card - e₂) =
          ((Fset E S₁ S₂ (q - 1) (e i).1).card - e₂) + B := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, add_comm]
        rfl
      rw [show s + 1 + 1 = s + 2 from rfl, hsum_split]
      omega

/-- Equivalent `Icc 1 (q - 1)` form of `triangular_index_bound`. -/
lemma triangular_index_bound_Icc {E : V → V → Prop} {q r e₂ : ℕ}
    {S₁ S₂ : Finset V} (hq : 2 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard2 : S₂.card = r + e₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    (e : Fin r ≃ {x // x ∈ S₁})
    (htopo : ∀ i j : Fin r, E (e i).1 (e j).1 → j.1 < i.1) (i : Fin r) :
    ∑ t ∈ Icc 1 (q - 1), ((Fset E S₁ S₂ t (e i).1).card - e₂) ≤ i.1 := by
  have hmain := triangular_index_bound hq hfree hdisj hcard2 hdeg1 e htopo (q - 2) (le_refl _) i
  have hbij : ∑ t ∈ Icc 1 (q - 1), ((Fset E S₁ S₂ t (e i).1).card - e₂) =
      ∑ t ∈ range (q - 2 + 1), ((Fset E S₁ S₂ (q - 1 - t) (e i).1).card - e₂) := by
    refine sum_bij (fun t _ => q - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_Icc] at ht; rw [mem_range]; omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [mem_Icc] at ht₁ ht₂; omega
    · intro t ht
      rw [mem_range] at ht
      refine ⟨q - 1 - t, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [mem_Icc] at ht
      have : q - 1 - (q - 1 - t) = t := by omega
      rw [this]
  rw [hbij]
  exact hmain

/-! ### 4. Directed walks from `S₂` into `S₁`, Bound 1, and Bound 2 -/

/-- A directed walk of length `k ≥ 1` starting at `y ∈ S₂`, staying inside `S₂` for its first `k`
    vertices, and terminating at `u ∈ S₁`. -/
def ReachViaS2 (E : V → V → Prop) (S₁ S₂ : Finset V) : ℕ → V → V → Prop
  | 0, _, _ => False
  | 1, y, u => y ∈ S₂ ∧ u ∈ S₁ ∧ E y u
  | k + 2, y, u => y ∈ S₂ ∧ ∃ z ∈ S₂, E y z ∧ ReachViaS2 E S₁ S₂ (k + 1) z u

omit [DecidableEq V] in
lemma reachViaS2_target_mem {E : V → V → Prop} {S₁ S₂ : Finset V} :
    ∀ {k : ℕ} {y u : V}, ReachViaS2 E S₁ S₂ k y u → u ∈ S₁ := by
  intro k
  induction k with
  | zero => intro _ _ h; exact False.elim h
  | succ k ih =>
    cases k with
    | zero => rintro _ _ ⟨_, hu, _⟩; exact hu
    | succ k => rintro _ _ ⟨_, _, _, _, hrest⟩; exact ih hrest

lemma reachViaS2_to_reachExact {E : V → V → Prop} {S₁ S₂ : Finset V} :
    ∀ {k : ℕ} {y u : V}, ReachViaS2 E S₁ S₂ k y u →
      ReachExact (SubE E (S₁ ∪ S₂)) k y u := by
  intro k
  induction k with
  | zero => intro _ _ h; exact False.elim h
  | succ k ih =>
    cases k with
    | zero =>
      rintro y u ⟨hy, hu, hyu⟩
      exact ⟨y, rfl, ⟨mem_union_right S₁ hy, mem_union_left S₂ hu, hyu⟩⟩
    | succ k =>
      rintro y u ⟨hy, z, hz, hyz, hrest⟩
      have h1 : ReachExact (SubE E (S₁ ∪ S₂)) 1 y z :=
        ⟨y, rfl, ⟨mem_union_right S₁ hy, mem_union_right S₁ hz, hyz⟩⟩
      have h2 := ih hrest
      have htot := reachExact_trans h1 h2
      simpa [Nat.add_comm] using htot

/-- Any `k`-step `S₂`-walk `y → … → u ∈ S₁` in acyclic `S₂` collects `k` distinct vertices
    of `S₂` at distances `1, …, k` to `u` inside `S₁ ∪ S₂`. -/
lemma reachViaS2_collect_chain {E : V → V → Prop} {S₁ S₂ : Finset V}
    (hacyc2 : AcyclicOn E S₂) :
    ∀ {k : ℕ} {y u : V}, ReachViaS2 E S₁ S₂ k y u →
      ∃ c : Fin k → V, Function.Injective c ∧
        (∀ j : Fin k, c j ∈ S₂) ∧
        (∀ j : Fin k, ReachExact (SubE E (S₁ ∪ S₂)) (j.1 + 1) (c j) u) ∧
        (∀ j : Fin k, ReachExact (SubE E S₂) (k - 1 - j.1) y (c j)) := by
  intro k
  induction k with
  | zero => intro _ _ h; exact False.elim h
  | succ k ih =>
    cases k with
    | zero =>
      rintro y u ⟨hy, hu, hyu⟩
      refine ⟨fun _ => y, fun a b _ => Fin.ext (by omega), fun _ => hy, ?_, ?_⟩
      · intro j
        have hj : j.1 = 0 := by omega
        rw [hj]
        exact ⟨y, rfl, ⟨mem_union_right S₁ hy, mem_union_left S₂ hu, hyu⟩⟩
      · intro j
        have hj : j.1 = 0 := by omega
        rw [hj]; rfl
    | succ k =>
      rintro y u ⟨hy, z, hz, hyz, hrest⟩
      rcases ih hrest with ⟨c', hc'_inj, hc'_mem, hc'_toU, hc'_fromZ⟩
      let c : Fin (k + 2) → V := fun j =>
        if h : j.1 < k + 1 then c' ⟨j.1, h⟩ else y
      have hy_not_in : ∀ j : Fin (k + 1), c' j ≠ y := by
        intro j heq
        have hz_to_y : ReachExact (SubE E S₂) (k - j.1) z y := by
          rw [← heq]; exact hc'_fromZ j
        have hstep : ReachExact (SubE E S₂) 1 y z := ⟨y, rfl, ⟨hy, hz, hyz⟩⟩
        have hcyc := reachExact_trans hstep hz_to_y
        exact hacyc2 (1 + (k - j.1)) (by omega) y hcyc
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 < k + 1 <;> by_cases hb : b.1 < k + 1
        · simp only [c, ha, hb, ↓reduceDIte] at hab
          have hfin : (⟨a.1, ha⟩ : Fin (k + 1)) = ⟨b.1, hb⟩ := hc'_inj hab
          exact Fin.ext (by simpa using congrArg (fun x : Fin (k + 1) => x.1) hfin)
        · simp only [c, ha, hb, ↓reduceDIte] at hab
          exact (hy_not_in ⟨a.1, ha⟩ hab).elim
        · simp only [c, ha, hb, ↓reduceDIte] at hab
          exact (hy_not_in ⟨b.1, hb⟩ hab.symm).elim
        · exact Fin.ext (by omega)
      · intro j
        by_cases hj : j.1 < k + 1
        · simp only [c, hj, ↓reduceDIte]
          exact hc'_mem ⟨j.1, hj⟩
        · simp only [c, hj, ↓reduceDIte]
          exact hy
      · intro j
        by_cases hj : j.1 < k + 1
        · simp only [c, hj, ↓reduceDIte]
          exact hc'_toU ⟨j.1, hj⟩
        · have hj' : j.1 = k + 1 := by omega
          simp only [c, hj, ↓reduceDIte]
          rw [hj']
          exact reachViaS2_to_reachExact ⟨hy, z, hz, hyz, hrest⟩
      · intro j
        by_cases hj : j.1 < k + 1
        · simp only [c, hj, ↓reduceDIte]
          have h1 : ReachExact (SubE E S₂) 1 y z := ⟨y, rfl, ⟨hy, hz, hyz⟩⟩
          have h2 := hc'_fromZ ⟨j.1, hj⟩
          have htot := reachExact_trans h1 h2
          have hidx : 1 + (k + 1 - 1 - j.1) = k + 2 - 1 - j.1 := by omega
          rwa [hidx] at htot
        · have hj' : j.1 = k + 1 := by omega
          simp only [c, hj, ↓reduceDIte]
          have h0 : k + 2 - 1 - j.1 = 0 := by omega
          rw [h0]; rfl

/-- If `S₂` is acyclic and every `y ∈ S₂` has an out-neighbor in `S₁ ∪ S₂`, then every `y ∈ S₂`
    reaches `S₁` via `ReachViaS2` (strong induction on topological index of `S₂`). -/
lemma exists_reachViaS2_of_acyclic {E : V → V → Prop} {S₁ S₂ : Finset V}
    (hacyc2 : AcyclicOn E S₂)
    (hdeg2 : ∀ y ∈ S₂, ∃ w ∈ S₁ ∪ S₂, E y w) :
    ∀ y ∈ S₂, ∃ k, 1 ≤ k ∧ ∃ u, ReachViaS2 E S₁ S₂ k y u := by
  rcases exists_topo_order_of_acyclic S₂ hacyc2 with ⟨e₂, htopo₂⟩
  have hby_idx : ∀ n, ∀ hn : n < S₂.card,
      ∃ k, 1 ≤ k ∧ ∃ u, ReachViaS2 E S₁ S₂ k (e₂ ⟨n, hn⟩).1 u := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      let y := (e₂ ⟨n, hn⟩).1
      have hy : y ∈ S₂ := (e₂ ⟨n, hn⟩).2
      rcases hdeg2 y hy with ⟨w, hw, hyw⟩
      rcases mem_union.mp hw with hw1 | hw2
      · exact ⟨1, le_refl 1, w, ⟨hy, hw1, hyw⟩⟩
      · let j := e₂.symm ⟨w, hw2⟩
        have hw_eq : (e₂ j).1 = w := by simp [j]
        have hjlt : j.1 < n := by
          have := htopo₂ ⟨n, hn⟩ j (by simpa [y, hw_eq] using hyw)
          exact this
        rcases ih j.1 hjlt j.2 with ⟨k, hk1, u, hreach⟩
        rw [hw_eq] at hreach
        cases k with
        | zero => omega
        | succ k' =>
          exact ⟨k' + 2, by omega, u, ⟨hy, w, hw2, hyw, hreach⟩⟩
  intro y hy
  let i := e₂.symm ⟨y, hy⟩
  have hy_eq : (e₂ i).1 = y := by simp [i]
  rw [← hy_eq]
  exact hby_idx i.1 i.2

/-- **Arithmetic identity:** `2 * ∑ i : Fin r, i.1 = r * (r - 1)`. -/
lemma two_mul_sum_fin (r : ℕ) : 2 * ∑ i : Fin r, i.1 = r * (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mul_add]
    rw [ih]
    cases r with
    | zero => simp
    | succ r' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Arithmetic identity:** `2 * ∑ t ∈ Icc 1 n, t = n * (n + 1)`. -/
lemma two_mul_sum_Icc_id (n : ℕ) : 2 * ∑ t ∈ Icc 1 n, t = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    rw [hsplit, sum_insert hnot, mul_add, ih]
    ring

/-- **Arithmetic identity:** `2 * ∑ j ∈ range d, (1 + j * k) = 2 * d + k * d * (d - 1)`. -/
lemma two_mul_sum_linear (d k : ℕ) :
    2 * ∑ j ∈ range d, (1 + j * k) = 2 * d + k * d * (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih]
    cases d with
    | zero => simp
    | succ d' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Bound 1 (Exact Chain Wall):** If there is an `m`-step `S₂`-walk into `S₁`, then
    `∑ t ∈ Icc 1 (q - 1), min t m ≤ r - 1` (yielding exact `q * (q - 1) ≤ 2 * (r - 1)`
    whenever `q - 1 ≤ m`). -/
lemma nad_bound1_of_chain {E : V → V → Prop} {q r m : ℕ}
    {S₁ S₂ : Finset V} (hq : 2 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard1 : S₁.card = r) (hcard2 : S₂.card = r)
    (hacyc1 : AcyclicOn E S₁) (hacyc2 : AcyclicOn E S₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    {y u₀ : V} (hwalk : ReachViaS2 E S₁ S₂ m y u₀) :
    ∑ t ∈ Icc 1 (q - 1), min t m ≤ r - 1 := by
  rcases exists_topo_order_of_acyclic S₁ hacyc1 with ⟨e₁, htopo₁⟩
  let e₁' : Fin r ≃ {x // x ∈ S₁} := (finCongr hcard1.symm).trans e₁
  have htopo₁' : ∀ i j : Fin r, E (e₁' i).1 (e₁' j).1 → j.1 < i.1 := fun i j hij =>
    htopo₁ (finCongr hcard1.symm i) (finCongr hcard1.symm j) hij
  have hu₀ : u₀ ∈ S₁ := reachViaS2_target_mem hwalk
  let i₀ : Fin r := e₁'.symm ⟨u₀, hu₀⟩
  have hi₀_eq : (e₁' i₀).1 = u₀ := by simp [i₀]
  have htri := triangular_index_bound_Icc (e₂ := 0) hq hfree hdisj (by omega) hdeg1 e₁' htopo₁' i₀
  rw [hi₀_eq] at htri
  rcases reachViaS2_collect_chain hacyc2 hwalk with ⟨c, hc_inj, hc_mem, hc_toU, _⟩
  have hle_sum : ∑ t ∈ Icc 1 (q - 1), min t m ≤
      ∑ t ∈ Icc 1 (q - 1), ((Fset E S₁ S₂ t u₀).card - 0) := by
    apply sum_le_sum
    intro t _
    rw [Nat.sub_zero]
    let f : Fin (min t m) → V := fun j => c ⟨j.1, lt_of_lt_of_le j.2 (min_le_right t m)⟩
    have hfinj : Function.Injective f := fun a b hab => by
      have hfin : (⟨a.1, lt_of_lt_of_le a.2 (min_le_right t m)⟩ : Fin m) =
          ⟨b.1, lt_of_lt_of_le b.2 (min_le_right t m)⟩ := hc_inj hab
      exact Fin.ext (by simpa using congrArg (fun x : Fin m => x.1) hfin)
    have hsub : (univ : Finset (Fin (min t m))).image f ⊆ Fset E S₁ S₂ t u₀ := by
      intro x hx
      rcases mem_image.mp hx with ⟨j, _, rfl⟩
      simp only [Fset, mem_filter, f]
      let j' : Fin m := ⟨j.1, lt_of_lt_of_le j.2 (min_le_right t m)⟩
      refine ⟨hc_mem j', ⟨j'.1 + 1, by omega, ?_, hc_toU j'⟩⟩
      have := lt_of_lt_of_le j.2 (min_le_left t m)
      change j.1 + 1 ≤ t
      omega
    calc min t m = ((univ : Finset (Fin (min t m))).image f).card := by
            rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
      _ ≤ (Fset E S₁ S₂ t u₀).card := card_le_card hsub
  have hi₀_lt : i₀.1 ≤ r - 1 := by omega
  omega

/-- **Bound 2 (Per-Vertex `S₂` Forward-Ball Growth inside `S₁`):**
    For any `y ∈ S₂` with an `S₂`-walk of length `1 ≤ k ≤ q - 2` into `S₁`,
    `2 * (q - k) + k * (q - k) * (q - k - 1) ≤ 2 * ∑ t ∈ Icc 1 (q - 1), |{u ∈ S₁ : dist_H(y, u) ≤ t}|`. -/
lemma nad_bound2_per_vertex {E : V → V → Prop} {q r k : ℕ}
    {S₁ S₂ : Finset V} (hq : 3 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard2 : S₂.card = r)
    (hacyc1 : AcyclicOn E S₁) (hacyc2 : AcyclicOn E S₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    (hk1 : 1 ≤ k) (_hkq : k ≤ q - 2)
    {y u₀ : V} (hwalk : ReachViaS2 E S₁ S₂ k y u₀) :
    2 * (q - k) + k * (q - k) * (q - k - 1) ≤
      2 * ∑ t ∈ Icc 1 (q - 1),
        (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)).card := by
  have hu₀ : u₀ ∈ S₁ := reachViaS2_target_mem hwalk
  rcases reachViaS2_collect_chain hacyc2 hwalk with ⟨c, hc_inj, hc_mem, hc_toU, _⟩
  have hy_to_u₀ : ReachExact (SubE E (S₁ ∪ S₂)) k y u₀ := reachViaS2_to_reachExact hwalk
  let B : ℕ → Finset V := fun j => S₁.filter (fun u => ReachLe (SubE E S₁) j u₀ u)
  have hB_grow : ∀ j ≤ q - 1 - k, 1 + j * k ≤ (B j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [zero_mul, add_zero]
      have hu₀_in : u₀ ∈ B 0 := mem_filter.mpr ⟨hu₀, ⟨0, le_refl 0, rfl⟩⟩
      exact one_le_card.mpr ⟨u₀, hu₀_in⟩
    | succ j ih =>
      intro hj
      have hne : (B j).Nonempty := ⟨u₀, mem_filter.mpr ⟨hu₀, ⟨0, Nat.zero_le j, rfl⟩⟩⟩
      have hB_sub : B j ⊆ S₁ := filter_subset _ S₁
      rcases exists_sink_of_acyclic hB_sub hacyc1 hne with ⟨x, hxBj, hxsink⟩
      have hxS₁ : x ∈ S₁ := (mem_filter.mp hxBj).1
      rcases (mem_filter.mp hxBj).2 with ⟨s, hsj, hu₀_x⟩
      have hu₀_x_H : ReachExact (SubE E (S₁ ∪ S₂)) s u₀ x :=
        reachExact_mono (fun a b ⟨ha, hb, hab⟩ => ⟨mem_union_left S₂ ha, mem_union_left S₂ hb, hab⟩) hu₀_x
      have hF_ge : k ≤ (Fset E S₁ S₂ (q - 1) x).card := by
        have hsub : (univ : Finset (Fin k)).image c ⊆ Fset E S₁ S₂ (q - 1) x := by
          intro z hz
          rcases mem_image.mp hz with ⟨a, _, rfl⟩
          simp only [Fset, mem_filter]
          refine ⟨hc_mem a, ⟨(a.1 + 1) + s, by omega, by omega,
            reachExact_trans (hc_toU a) hu₀_x_H⟩⟩
        calc k = ((univ : Finset (Fin k)).image c).card := by
                rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
          _ ≤ (Fset E S₁ S₂ (q - 1) x).card := card_le_card hsub
      have hdeg_x : k ≤ (S₁.filter (fun w => E x w)).card := by
        have hd := outDeg_S1_ge_Fset_sub (e₂ := 0) (by omega) hfree hdisj (by omega) hdeg1 hxS₁
        omega
      have hdisj_step : Disjoint (B j) (S₁.filter (fun w => E x w)) := by
        rw [disjoint_left]
        intro w hw1 hw2
        exact hxsink w hw1 (mem_filter.mp hw2).2
      have hunion_sub : B j ∪ S₁.filter (fun w => E x w) ⊆ B (j + 1) := by
        intro w hw
        rcases mem_union.mp hw with hw1 | hw2
        · rcases mem_filter.mp hw1 with ⟨hwS₁, ⟨m, hmj, hmreach⟩⟩
          exact mem_filter.mpr ⟨hwS₁, ⟨m, by omega, hmreach⟩⟩
        · rcases mem_filter.mp hw2 with ⟨hwS₁, hxw⟩
          exact mem_filter.mpr ⟨hwS₁, ⟨s + 1, by omega, ⟨x, hu₀_x, ⟨hxS₁, hwS₁, hxw⟩⟩⟩⟩
      have hstep_card : (B j).card + (S₁.filter (fun w => E x w)).card ≤ (B (j + 1)).card := by
        rw [← card_union_of_disjoint hdisj_step]
        exact card_le_card hunion_sub
      have hprev := ih (by omega)
      have hmul : 1 + (j + 1) * k = (1 + j * k) + k := by ring
      omega
  have hB_in_pos : ∀ j ≤ q - 1 - k,
      B j ⊆ S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) (k + j) y u) := by
    intro j hj u hu
    rcases mem_filter.mp hu with ⟨huS₁, ⟨s, hsj, hu₀_u⟩⟩
    have hu₀_u_H : ReachExact (SubE E (S₁ ∪ S₂)) s u₀ u :=
      reachExact_mono (fun a b ⟨ha, hb, hab⟩ => ⟨mem_union_left S₂ ha, mem_union_left S₂ hb, hab⟩) hu₀_u
    exact mem_filter.mpr ⟨huS₁, ⟨k + s, by omega, by omega, reachExact_trans hy_to_u₀ hu₀_u_H⟩⟩
  have hsum_le : ∑ j ∈ range (q - k), (1 + j * k) ≤
      ∑ t ∈ Icc 1 (q - 1),
        (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)).card := by
    let g : ℕ → ℕ := fun t => (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)).card
    calc ∑ j ∈ range (q - k), (1 + j * k)
        ≤ ∑ j ∈ range (q - k), g (k + j) := by
          apply sum_le_sum
          intro j hj
          have hj' : j ≤ q - 1 - k := by rw [mem_range] at hj; omega
          exact le_trans (hB_grow j hj') (card_le_card (hB_in_pos j hj'))
      _ = ∑ t ∈ (range (q - k)).image (fun j => k + j), g t := by
          rw [sum_image]
          intro a _ b _ hab
          dsimp only at hab
          omega
      _ ≤ ∑ t ∈ Icc 1 (q - 1), g t := by
          apply sum_le_sum_of_subset
          intro t ht
          rcases mem_image.mp ht with ⟨j, hj, rfl⟩
          rw [mem_range] at hj
          rw [mem_Icc]
          omega
  rw [← two_mul_sum_linear (q - k) k]
  exact Nat.mul_le_mul_left 2 hsum_le

/-! ### 5. Master Bipartite NAD Wall (`nad_bipartite_sharp_dichotomy` & Quadratic Bound) -/

/-- **Master Sharp Dichotomy (All `q ≥ 3`, Arbitrary Acyclic `S₁, S₂` of Size `r`):**
    Either `q * (q - 1) ≤ 2 * (r - 1)` (the exact quadratic wall), OR there exists `m` with
    `1 ≤ m ≤ q - 2` (and `c := q - 1 - m`) such that BOTH:
    1. `q * (q - 1) ≤ 2 * (r - 1) + (q - 1 - m) * (q - m)` (from `Bound 1`), AND
    2. `∃ k, 1 ≤ k ∧ k ≤ m ∧ 2 * (q - k) + k * (q - k) * (q - k - 1) ≤ r - 1` (from `Bound 2`). -/
theorem nad_bipartite_sharp_dichotomy {E : V → V → Prop} {q r : ℕ}
    {S₁ S₂ : Finset V} (hq : 3 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard1 : S₁.card = r) (hcard2 : S₂.card = r)
    (hr : 1 ≤ r) (hacyc1 : AcyclicOn E S₁) (hacyc2 : AcyclicOn E S₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    (hdeg2 : ∀ y ∈ S₂, ∃ w ∈ S₁ ∪ S₂, E y w) :
    q * (q - 1) ≤ 2 * (r - 1) ∨
      ∃ m, 1 ≤ m ∧ m ≤ q - 2 ∧
        q * (q - 1) ≤ 2 * (r - 1) + (q - 1 - m) * (q - m) ∧
        ∃ k, 1 ≤ k ∧ k ≤ m ∧ 2 * (q - k) + k * (q - k) * (q - k - 1) ≤ r - 1 := by
  have hex := exists_reachViaS2_of_acyclic hacyc2 hdeg2
  let kfun : V → ℕ := fun y =>
    if hy : y ∈ S₂ then Nat.find (hex y hy) else 0
  have hk_spec : ∀ y ∈ S₂, 1 ≤ kfun y ∧ ∃ u, ReachViaS2 E S₁ S₂ (kfun y) y u := by
    intro y hy
    simp only [kfun, hy, ↓reduceDIte]
    exact Nat.find_spec (hex y hy)
  have hS₂_ne : S₂.Nonempty := card_pos.mp (by omega)
  rcases exists_max_image S₂ kfun hS₂_ne with ⟨y_max, hy_max, hmax⟩
  set m := kfun y_max with hm_def
  have hm1 : 1 ≤ m := (hk_spec y_max hy_max).1
  rcases (hk_spec y_max hy_max).2 with ⟨u_max, hwalk_max⟩
  have hb1_raw := nad_bound1_of_chain (by omega) hfree hdisj hcard1 hcard2 hacyc1 hacyc2 hdeg1 hwalk_max
  by_cases hm_big : q - 1 ≤ m
  · left
    have hsum_eq : ∑ t ∈ Icc 1 (q - 1), min t m = ∑ t ∈ Icc 1 (q - 1), t := by
      apply sum_congr rfl
      intro t ht
      rw [mem_Icc] at ht
      exact min_eq_left (le_trans ht.2 hm_big)
    rw [hsum_eq] at hb1_raw
    have hid := two_mul_sum_Icc_id (q - 1)
    have hqeq : (q - 1) + 1 = q := by omega
    rw [hqeq] at hid
    have : (q - 1) * q = q * (q - 1) := mul_comm _ _
    omega
  · right
    have hm_le : m ≤ q - 2 := by omega
    refine ⟨m, hm1, hm_le, ?_, ?_⟩
    · have hpart : Icc 1 (q - 1) = Icc 1 m ∪ Icc (m + 1) (q - 1) := by
        ext t; simp only [mem_Icc, mem_union]; omega
      have hdisj_Icc : Disjoint (Icc 1 m) (Icc (m + 1) (q - 1)) := by
        rw [disjoint_left]; intro t h1 h2; simp only [mem_Icc] at h1 h2; omega
      have hsum_eval : 2 * ∑ t ∈ Icc 1 (q - 1), min t m =
          m * (m + 1) + 2 * ((q - 1 - m) * m) := by
        rw [hpart, sum_union hdisj_Icc, mul_add]
        have hs1 : ∑ t ∈ Icc 1 m, min t m = ∑ t ∈ Icc 1 m, t := by
          apply sum_congr rfl; intro t ht; exact min_eq_left (mem_Icc.mp ht).2
        have hs2 : ∑ t ∈ Icc (m + 1) (q - 1), min t m = (q - 1 - m) * m := by
          have hcongr : ∑ t ∈ Icc (m + 1) (q - 1), min t m = ∑ _t ∈ Icc (m + 1) (q - 1), m := by
            apply sum_congr rfl; intro t ht; exact min_eq_right (by have := (mem_Icc.mp ht).1; omega)
          rw [hcongr, sum_const, Nat.card_Icc]
          have : q - 1 + 1 - (m + 1) = q - 1 - m := by omega
          rw [this, smul_eq_mul]
        rw [hs1, hs2, two_mul_sum_Icc_id m]
      have halg : m * (m + 1) + 2 * ((q - 1 - m) * m) + (q - 1 - m) * (q - m) = q * (q - 1) := by
        set c := q - 1 - m
        have hq1 : q - 1 = m + c := by omega
        have hqm : q - m = c + 1 := by omega
        have hq0 : q = m + c + 1 := by omega
        rw [hqm, hq1, hq0]; ring
      have hb1_2 := Nat.mul_le_mul_left 2 hb1_raw
      rw [hsum_eval] at hb1_2
      omega
    · rcases exists_topo_order_of_acyclic S₁ hacyc1 with ⟨e₁, htopo₁⟩
      let e₁' : Fin r ≃ {x // x ∈ S₁} := (finCongr hcard1.symm).trans e₁
      have htopo₁' : ∀ i j : Fin r, E (e₁' i).1 (e₁' j).1 → j.1 < i.1 := fun i j hij =>
        htopo₁ (finCongr hcard1.symm i) (finCongr hcard1.symm j) hij
      have hsum_tri : ∑ i : Fin r, ∑ t ∈ Icc 1 (q - 1), (Fset E S₁ S₂ t (e₁' i).1).card ≤
          ∑ i : Fin r, i.1 := by
        apply sum_le_sum
        intro i _
        have h := triangular_index_bound_Icc (e₂ := 0) (by omega) hfree hdisj (by omega) hdeg1 e₁' htopo₁' i
        simpa only [Nat.sub_zero] using h
      have hreidx : ∑ i : Fin r, ∑ t ∈ Icc 1 (q - 1), (Fset E S₁ S₂ t (e₁' i).1).card =
          ∑ u ∈ S₁, ∑ t ∈ Icc 1 (q - 1), (Fset E S₁ S₂ t u).card := by
        refine sum_bij (fun i _ => (e₁' i).1) (fun i _ => (e₁' i).2) ?_ ?_ (fun _ _ => rfl)
        · intro i₁ _ i₂ _ heq
          exact e₁'.injective (Subtype.ext heq)
        · intro u hu
          exact ⟨e₁'.symm ⟨u, hu⟩, mem_univ _, by simp⟩
      have hflip : ∑ u ∈ S₁, ∑ t ∈ Icc 1 (q - 1), (Fset E S₁ S₂ t u).card =
          ∑ y ∈ S₂, ∑ t ∈ Icc 1 (q - 1),
            (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)).card := by
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro t _
        simp only [Fset, card_filter]
        exact sum_comm
      let G : V → ℕ := fun y =>
        2 * (q - kfun y) + kfun y * (q - kfun y) * (q - kfun y - 1)
      have hG_le : ∀ y ∈ S₂, G y ≤
          2 * ∑ t ∈ Icc 1 (q - 1),
            (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)).card := by
        intro y hy
        have hky1 : 1 ≤ kfun y := (hk_spec y hy).1
        have hky_le_m : kfun y ≤ m := hmax y hy
        rcases (hk_spec y hy).2 with ⟨u_y, hwalk_y⟩
        exact nad_bound2_per_vertex hq hfree hdisj hcard2 hacyc1 hacyc2 hdeg1
          hky1 (le_trans hky_le_m hm_le) hwalk_y
      rcases exists_min_image S₂ G hS₂_ne with ⟨y_min, hy_min, hmin⟩
      have hsum_G : r * G y_min ≤ r * (r - 1) := by
        calc r * G y_min
            = S₂.card * G y_min := by rw [hcard2]
          _ = ∑ _y ∈ S₂, G y_min := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ S₂, G y := sum_le_sum (fun y hy => hmin y hy)
          _ ≤ ∑ y ∈ S₂, 2 * ∑ t ∈ Icc 1 (q - 1),
                (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)).card :=
              sum_le_sum hG_le
          _ = 2 * ∑ y ∈ S₂, ∑ t ∈ Icc 1 (q - 1),
                (S₁.filter (fun u => ReachPosLe (SubE E (S₁ ∪ S₂)) t y u)).card := by
              rw [mul_sum]
          _ = 2 * ∑ i : Fin r, ∑ t ∈ Icc 1 (q - 1), (Fset E S₁ S₂ t (e₁' i).1).card := by
              rw [hreidx, hflip]
          _ ≤ 2 * ∑ i : Fin r, i.1 := Nat.mul_le_mul_left 2 hsum_tri
          _ = r * (r - 1) := two_mul_sum_fin r
      have hG_bound : G y_min ≤ r - 1 := Nat.le_of_mul_le_mul_left hsum_G (by omega)
      exact ⟨kfun y_min, (hk_spec y_min hy_min).1, hmax y_min hy_min, hG_bound⟩

/-- **Pure-Arithmetic 3-Line Quadratic Wall:** From the sharp dichotomy, `q * (q - 2) ≤ 2 * (r - 1)`
    holds unconditionally for EVERY `q ≥ 3`! -/
theorem nad_bipartite_quadratic_bound {E : V → V → Prop} {q r : ℕ}
    {S₁ S₂ : Finset V} (hq : 3 ≤ q) (hfree : ShortFree E q)
    (hdisj : Disjoint S₁ S₂) (hcard1 : S₁.card = r) (hcard2 : S₂.card = r)
    (hr : 1 ≤ r) (hacyc1 : AcyclicOn E S₁) (hacyc2 : AcyclicOn E S₂)
    (hdeg1 : ∀ u ∈ S₁, r ≤ ((S₁ ∪ S₂).filter (fun w => E u w)).card)
    (hdeg2 : ∀ y ∈ S₂, ∃ w ∈ S₁ ∪ S₂, E y w) :
    q * (q - 2) ≤ 2 * (r - 1) := by
  rcases nad_bipartite_sharp_dichotomy hq hfree hdisj hcard1 hcard2 hr hacyc1 hacyc2 hdeg1 hdeg2 with
    hfull | ⟨m, hm1, hmle, hb1, k, hk1, hkm, hb2⟩
  · have : q * (q - 2) ≤ q * (q - 1) := Nat.mul_le_mul_left q (by omega)
    omega
  · set c := q - 1 - m
    by_cases hc : c * (c + 1) ≤ q
    · have hqm : q - m = c + 1 := by omega
      rw [hqm] at hb1
      have hdiff : q * (q - 2) + q = q * (q - 1) := by
        obtain ⟨q'', rfl⟩ : ∃ q'', q = q'' + 2 := ⟨q - 2, by omega⟩
        have h1 : q'' + 2 - 1 = q'' + 1 := by omega
        have h2 : q'' + 2 - 2 = q'' := by omega
        rw [h1, h2]; ring
      omega
    · set d := q - k
      have hd_ge : c + 1 ≤ d := by omega
      have hdd : q + 1 ≤ d * (d - 1) := by
        have h1 : c * (c + 1) ≤ (d - 1) * d := Nat.mul_le_mul (by omega) hd_ge
        have h2 : (d - 1) * d = d * (d - 1) := mul_comm _ _
        omega
      have h2r : 4 * d + 2 * k * (d * (d - 1)) ≤ 2 * (r - 1) := by
        have h2 := Nat.mul_le_mul_left 2 hb2
        have hmul : 2 * (2 * d + k * d * (d - 1)) = 4 * d + 2 * k * (d * (d - 1)) := by ring
        omega
      by_cases hk_eq1 : k = 1
      · have hdq : d = q - 1 := by omega
        have hprod : 4 * d + 2 * k * (d * (d - 1)) = 2 * q * (q - 1) := by
          rw [hk_eq1, hdq]
          obtain ⟨q'', rfl⟩ : ∃ q'', q = q'' + 2 := ⟨q - 2, by omega⟩
          have h1 : q'' + 2 - 1 = q'' + 1 := by omega
          have h2 : q'' + 1 - 1 = q'' := by omega
          rw [h1, h2]; ring
        have hqle : q * (q - 2) ≤ 2 * q * (q - 1) := by
          have h1 : q * (q - 2) ≤ q * (q - 1) := Nat.mul_le_mul_left q (by omega)
          have h2 : q * (q - 1) ≤ 2 * q * (q - 1) := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
          exact le_trans h1 h2
        omega
      · by_cases h2d : 2 * d ≤ q
        · have h2k : q ≤ 2 * k := by omega
          have hmul : q * (q + 1) ≤ (2 * k) * (d * (d - 1)) := Nat.mul_le_mul h2k hdd
          have hqle : q * (q - 2) ≤ q * (q + 1) := Nat.mul_le_mul_left q (by omega)
          omega
        · have h2d_ge : q + 1 ≤ 2 * d := by omega
          have hk2 : 2 ≤ k := by omega
          have h4 : 4 * (d * (d - 1)) ≤ 2 * k * (d * (d - 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          have hsq : q * (q - 2) ≤ 4 * (d * (d - 1)) := by
            have h1 : (q + 1) * (q - 1) ≤ (2 * d) * (2 * d - 2) :=
              Nat.mul_le_mul h2d_ge (by omega)
            have h2 : (2 * d) * (2 * d - 2) = 4 * (d * (d - 1)) := by
              obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
              rw [hd']
              have h2a : 2 * (d' + 1) - 2 = 2 * d' := by omega
              rw [h2a, Nat.add_sub_cancel]; ring
            have h3 : q * (q - 2) ≤ (q + 1) * (q - 1) := by
              obtain ⟨q'', rfl⟩ : ∃ q'', q = q'' + 2 := ⟨q - 2, by omega⟩
              have h3a : q'' + 2 - 1 = q'' + 1 := by omega
              have h3b : q'' + 2 - 2 = q'' := by omega
              rw [h3a, h3b]; nlinarith
            omega
          omega

end BipartiteEngine

/-! ### 6. Connecting BFS Layers `(L1, L2, L3)` to the Bipartite NAD Engine -/

section CapstoneNAD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Out-neighborhood of `x` under `E`. -/
def outN (E : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun y => E x y)

/-- BFS Layer 1 from `v`. -/
def L1 (E : V → V → Prop) (v : V) : Finset V :=
  outN E v

/-- BFS Layer 2 from `v`: out-neighbors of `L1` outside `{v} ∪ L1`. -/
def L2 (E : V → V → Prop) (v : V) : Finset V :=
  univ.filter (fun y => y ≠ v ∧ y ∉ L1 E v ∧ ∃ u ∈ L1 E v, E u y)

/-- BFS Layer 3 from `v`: out-neighbors of `L2` outside `{v} ∪ L1 ∪ L2`. -/
def L3 (E : V → V → Prop) (v : V) : Finset V :=
  univ.filter (fun z => z ≠ v ∧ z ∉ L1 E v ∧ z ∉ L2 E v ∧ ∃ y ∈ L2 E v, E y z)

lemma L1_L2_disjoint (E : V → V → Prop) (v : V) : Disjoint (L1 E v) (L2 E v) := by
  rw [disjoint_left]
  intro x hx1 hx2
  exact (mem_filter.mp hx2).2.2.1 hx1

lemma L1_out_subset_union {E : V → V → Prop} {q : ℕ} (hq : 2 ≤ q) (hfree : ShortFree E q)
    (v : V) {u : V} (hu : u ∈ L1 E v) :
    outN E u ⊆ (L1 E v ∪ L2 E v).filter (fun w => E u w) := by
  intro w hw
  have huw : E u w := (mem_filter.mp hw).2
  have hvu : E v u := (mem_filter.mp hu).2
  have hw_ne_v : w ≠ v := by
    intro rfl; exact shortFree_no_2cycle hq hfree hvu huw
  refine mem_filter.mpr ⟨?_, huw⟩
  by_cases hw1 : w ∈ L1 E v
  · exact mem_union_left _ hw1
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ w, hw_ne_v, hw1, ⟨u, hu, huw⟩⟩)

lemma L2_has_backarc_of_L3_lt {E : V → V → Prop} {q r : ℕ} (hq : 3 ≤ q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, r ≤ (outN E x).card) (v : V)
    (hL3 : (L3 E v).card < r) :
    ∀ y ∈ L2 E v, ∃ w ∈ L1 E v ∪ L2 E v, E y w := by
  intro y hy
  have hy_out : outN E y ⊆ (L1 E v ∪ L2 E v) ∪ L3 E v := by
    intro z hz
    have hyz : E y z := (mem_filter.mp hz).2
    rcases (mem_filter.mp hy).2.2.2 with ⟨u, hu, huy⟩
    have hvu : E v u := (mem_filter.mp hu).2
    have hz_ne_v : z ≠ v := by
      intro rfl; exact shortFree_no_3cycle hq hfree hvu huy hyz
    by_cases hz1 : z ∈ L1 E v
    · exact mem_union_left _ (mem_union_left _ hz1)
    · by_cases hz2 : z ∈ L2 E v
      · exact mem_union_left _ (mem_union_right _ hz2)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ z, hz_ne_v, hz1, hz2, ⟨y, hy, hyz⟩⟩)
  by_contra hno
  push Not at hno
  have hsub3 : outN E y ⊆ L3 E v := by
    intro z hz
    rcases mem_union.mp (hy_out hz) with h12 | h3
    · exact (hno z h12 (mem_filter.mp hz).2).elim
    · exact h3
  have hcard_le : (outN E y).card ≤ (L3 E v).card := card_le_card hsub3
  have hdeg := hmin y
  omega

/-! ### 7. Main Capstone Theorems: Depth-3 No-Acyclic-Drop Wall -/

/-- **Main Theorem (Depth-3 No-Acyclic-Drop Quadratic Wall — All `q ≥ 3`):**
    In any finite `q`-free digraph with minimum out-degree `≥ r`, if a vertex `v` has acyclic
    BFS layers `L₁(v)` and `L₂(v)` of size `r`, and `2 * (r - 1) < q * (q - 2)`, then
    `|L₃(v)| ≥ r` (an acyclic depth-3 drop is impossible). -/
theorem no_acyclic_drop_depth3 {E : V → V → Prop} {q r : ℕ}
    (hq : 3 ≤ q) (hfree : ShortFree E q) (hmin : ∀ x : V, r ≤ (outN E x).card)
    (v : V) (hL1 : (L1 E v).card = r) (hL2 : (L2 E v).card = r)
    (hacyc1 : AcyclicOn E (L1 E v)) (hacyc2 : AcyclicOn E (L2 E v))
    (hwall : 2 * (r - 1) < q * (q - 2)) :
    r ≤ (L3 E v).card := by
  by_contra hlt
  push Not at hlt
  have hr : 1 ≤ r := by omega
  have hdeg1 : ∀ u ∈ L1 E v, r ≤ ((L1 E v ∪ L2 E v).filter (fun w => E u w)).card := fun u hu =>
    le_trans (hmin u) (card_le_card (L1_out_subset_union (by omega) hfree v hu))
  have hdeg2 := L2_has_backarc_of_L3_lt hq hfree hmin v hlt
  have hbound := nad_bipartite_quadratic_bound hq hfree (L1_L2_disjoint E v) hL1 hL2 hr
    hacyc1 hacyc2 hdeg1 hdeg2
  omega

/-- **Exact Sharp Small-`q` Walls (`q = 3 → r ≤ 3`, `q = 4 → r ≤ 6`, `q = 5 → r ≤ 10`):**
    Matches the exact CP-SAT wall `r ≤ q * (q - 1) / 2` with zero gap for `q = 3, 4, 5`. -/
theorem no_acyclic_drop_depth3_exact_small {E : V → V → Prop} {q r : ℕ}
    (hq3 : 3 ≤ q) (hq5 : q ≤ 5) (hfree : ShortFree E q)
    (hmin : ∀ x : V, r ≤ (outN E x).card)
    (v : V) (hL1 : (L1 E v).card = r) (hL2 : (L2 E v).card = r)
    (hacyc1 : AcyclicOn E (L1 E v)) (hacyc2 : AcyclicOn E (L2 E v))
    (hwall : 2 * r ≤ q * (q - 1)) :
    r ≤ (L3 E v).card := by
  by_contra hlt
  push Not at hlt
  have hr : 1 ≤ r := by omega
  have hdeg1 : ∀ u ∈ L1 E v, r ≤ ((L1 E v ∪ L2 E v).filter (fun w => E u w)).card := fun u hu =>
    le_trans (hmin u) (card_le_card (L1_out_subset_union (by omega) hfree v hu))
  have hdeg2 := L2_has_backarc_of_L3_lt hq3 hfree hmin v hlt
  rcases nad_bipartite_sharp_dichotomy hq3 hfree (L1_L2_disjoint E v) hL1 hL2 hr
      hacyc1 hacyc2 hdeg1 hdeg2 with
    hfull | ⟨m, hm1, hmle, hb1, k, hk1, hkm, hb2⟩
  · omega
  · interval_cases q <;> interval_cases m <;> interval_cases k <;> omega

/-- **Capstone Corollary 1 — Entire Second Subdiagonal `r = q + 2` (ALL `q ≥ 4`):**
    No acyclic `(L₁, L₂)` of size `(q + 2, q + 2)` can ever drop to `|L₃| ≤ q + 1`. -/
theorem no_acyclic_drop_depth3_subdiag2 {E : V → V → Prop} {q : ℕ}
    (hq : 4 ≤ q) (hfree : ShortFree E q) (hmin : ∀ x : V, q + 2 ≤ (outN E x).card)
    (v : V) (hL1 : (L1 E v).card = q + 2) (hL2 : (L2 E v).card = q + 2)
    (hacyc1 : AcyclicOn E (L1 E v)) (hacyc2 : AcyclicOn E (L2 E v)) :
    q + 2 ≤ (L3 E v).card := by
  by_cases hq5 : q ≤ 5
  · exact no_acyclic_drop_depth3_exact_small (by omega) hq5 hfree hmin v hL1 hL2 hacyc1 hacyc2
      (by interval_cases q <;> omega)
  · refine no_acyclic_drop_depth3 (by omega) hfree hmin v hL1 hL2 hacyc1 hacyc2 ?_
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 6 := ⟨q - 6, by omega⟩
    have h1 : t + 6 - 2 = t + 4 := by omega
    have h2 : t + 6 + 2 - 1 = t + 7 := by omega
    rw [h1, h2]; nlinarith

/-- **Capstone Corollary 2 — Entire Third Subdiagonal `r = q + 3` (ALL `q ≥ 5`):**
    No acyclic `(L₁, L₂)` of size `(q + 3, q + 3)` can ever drop to `|L₃| ≤ q + 2`. -/
theorem no_acyclic_drop_depth3_subdiag3 {E : V → V → Prop} {q : ℕ}
    (hq : 5 ≤ q) (hfree : ShortFree E q) (hmin : ∀ x : V, q + 3 ≤ (outN E x).card)
    (v : V) (hL1 : (L1 E v).card = q + 3) (hL2 : (L2 E v).card = q + 3)
    (hacyc1 : AcyclicOn E (L1 E v)) (hacyc2 : AcyclicOn E (L2 E v)) :
    q + 3 ≤ (L3 E v).card := by
  by_cases hq5 : q = 5
  · subst hq5
    exact no_acyclic_drop_depth3_exact_small (by omega) (by omega) hfree hmin v hL1 hL2
      hacyc1 hacyc2 (by omega)
  · refine no_acyclic_drop_depth3 (by omega) hfree hmin v hL1 hL2 hacyc1 hacyc2 ?_
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 6 := ⟨q - 6, by omega⟩
    have h1 : t + 6 - 2 = t + 4 := by omega
    have h2 : t + 6 + 3 - 1 = t + 8 := by omega
    rw [h1, h2]; nlinarith

/-- **Capstone Corollary 3 — Entire 2D Linear Wedge `r ≤ 1.25 q` (`4 * r ≤ 5 * q`, ALL `q ≥ 4`):**
    No acyclic `(L₁, L₂)` of size `(r, r)` can ever drop to `|L₃| ≤ r - 1` anywhere in the
    linear wedge `r ≤ 1.25 q` (`q ≥ 4`). -/
theorem no_acyclic_drop_depth3_linear_wedge {E : V → V → Prop} {q r : ℕ}
    (hq : 4 ≤ q) (hslope : 4 * r ≤ 5 * q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, r ≤ (outN E x).card)
    (v : V) (hL1 : (L1 E v).card = r) (hL2 : (L2 E v).card = r)
    (hacyc1 : AcyclicOn E (L1 E v)) (hacyc2 : AcyclicOn E (L2 E v)) :
    r ≤ (L3 E v).card := by
  by_cases hq5 : q ≤ 5
  · exact no_acyclic_drop_depth3_exact_small (by omega) hq5 hfree hmin v hL1 hL2 hacyc1 hacyc2
      (by interval_cases q <;> omega)
  · refine no_acyclic_drop_depth3 (by omega) hfree hmin v hL1 hL2 hacyc1 hacyc2 ?_
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 6 := ⟨q - 6, by omega⟩
    have h1 : t + 6 - 2 = t + 4 := by omega
    rw [h1]
    have hr1 : 2 * (r - 1) ≤ 2 * r := by omega
    nlinarith

end CapstoneNAD

end

end Core

/-! ### 8. Axiom Guards -/

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDrop.triangular_index_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangular_index_bound

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDrop.nad_bipartite_quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nad_bipartite_quadratic_bound

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDrop.no_acyclic_drop_depth3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_acyclic_drop_depth3

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDrop.no_acyclic_drop_depth3_exact_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_acyclic_drop_depth3_exact_small

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDrop.no_acyclic_drop_depth3_subdiag2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_acyclic_drop_depth3_subdiag2

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDrop.no_acyclic_drop_depth3_subdiag3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_acyclic_drop_depth3_subdiag3

/-- info: 'LeanCH.Breakthroughs20261207.NoAcyclicDrop.no_acyclic_drop_depth3_linear_wedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_acyclic_drop_depth3_linear_wedge

end LeanCH.Breakthroughs20261207.NoAcyclicDrop
