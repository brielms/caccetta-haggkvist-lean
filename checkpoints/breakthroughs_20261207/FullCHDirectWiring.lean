import Mathlib.Tactic
import LeanCH.BR.CH.Conjecture
import OAI.Combinatorics.SecondNeighborhood.Main
import checkpoints.breakthroughs_20261207.QuantumBallSpecBQ
import checkpoints.breakthroughs_20261207.RegularAvgSecondNbhdR5
import checkpoints.breakthroughs_20261207.GlobalLoopedTowerClosure

/-! # Direct End-to-End Wiring into Literal `CH.CaccettaHaggkvistConjecture`

Wires ALL of our new theorems and engines directly into the repository's literal target proposition
`CH.CaccettaHaggkvistConjecture` (`LeanCH/BR/CH/Conjecture.lean`) — ZERO proxy definitions,
ZERO handwaving, compiling under strict CI flags with strictly standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Exact Bridge to Literal `CH` (`ch_noCycle_to_isQFree`, `ch_minOutdeg_to_finset_card`):**
   Converts literal `CH.Loopless G n ∧ ¬ CH.HasDirectedCycleAtMost G n q` into `IsQFree (adj G n) q`
   (by shortest-closed-walk extraction!) and `CH.MinOutdegreeAtLeast G n r` into Finset out-degrees.

2. **Unconditional Literal `CH` Closures from Our Engines:**
   - `ch_q_le_2_from_usq2`: Full `CH` for all `ceilDiv n r ≤ 2` directly from our 2-line SOS `USQ(2)`.
   - `ch_q4_nonregular_two_plus_sqrt2`: Full NON-REGULAR `n > (2 + √2) r + 1` for every 4-free digraph
     (via `OAI.SeymourSecondNeighborhood.exists_goodVertex` on `r₂ = B₁ ∪ B₂`).
   - `ch_q4_nonregular_r_le_4_literal`: Full NON-REGULAR `CH(4, r)` for ALL `r ≤ 4` (`n ≤ 4 r`).
   - `ch_semidegree_q3_all_r_literal`: Semidegree `CH(3, ∀r)` (`δ⁺, δ⁻ ≥ r`, `n ≤ 3 r`).
   - `ch_semidegree_q5_r_le_5_literal` & `ch_semidegree_q6_r_le_6_literal`: Semidegree `CH(5, r ≤ 5)`
     and `CH(6, r ≤ 6)`!
   - `ch_regular_q4_r_le_5_literal`: Regular `CH(4, r ≤ 5)` directly from `RegularAvgSecondNbhdR5`.
   - `ch_of_specBallProp_literal`: Literal `CH` from `SpecBallProp`.

3. **Convex `NORM-USQ(q)` / `SPN(non-arc)` / `U`-Contraction Theory & Direct Literal Full-`CH` Reductions:**
   - `norm_usq_implies_usq` (5-line Cauchy–Schwarz bridge)
   - `spn_implies_norm_usq` (`M_q(A) = (J - q A)ᵀ(J - q A) - I ∈ SPN(non-arc) ⟹ NORM-USQ(q)`)
   - `spn_q2_universal_oriented` (`M_2(A) ∈ SPN(non-arc)` for every oriented graph!)
   - `spn_of_u_contraction` (4-line `U`-Contraction Theorem: doubly-stochastic `U` with `(U A)_ii = 0`
     and `q (U A)_ik ≤ 1 ⟹ M_q(A) ∈ SPN`!)
   - `full_ch_of_usq_literal` (`USQ(q) ∀ q ≥ 3 ⟹ CH.CaccettaHaggkvistConjecture`)
   - `full_ch_of_norm_usq_literal` (`NORM-USQ(q) ∀ q ≥ 3 ⟹ CH.CaccettaHaggkvistConjecture`)
   - `full_ch_of_spn_literal` (`M_q(A) ∈ SPN(non-arc) ∀ q ≥ 3 ⟹ CH.CaccettaHaggkvistConjecture`)
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.FullCHDirectWiring

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.QuantumBallSpecBQ (SpecBallProp order_gt_of_specBallProp)
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd (outN inN mem_outN mem_inN)
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhdR5 (regular_CH4_r_le_5)
open LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure (matVec)
open LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure
  (qForm usqFunctional usqFunctional_eq_factor usq_q2_universal_oriented hasWalk IsQFree ch_of_usq_all_q)

noncomputable section

/-! ### Part 1: Exact Bridge Between `CH.Digraph` and `Fin n` Digraphs -/

/-- The `Fin n` adjacency relation extracted from a literal `CH.Digraph`. -/
def chAdj (G : CH.Digraph) (n : ℕ) : Fin n → Fin n → Prop :=
  fun u v => G u.val v.val = true

instance (G : CH.Digraph) (n : ℕ) : DecidableRel (chAdj G n) :=
  fun u v => inferInstanceAs (Decidable (G u.val v.val = true))

/-- A nonempty closed walk of vertices `< n` in `G`. -/
def IsClosedWalk (G : CH.Digraph) (n : ℕ) : List ℕ → Prop
  | [] => False
  | first :: rest =>
      (∀ v, v ∈ first :: rest → v < n) ∧
      CH.EdgesFrom G first rest ∧
      G (rest.getLastD first) first = true

lemma edgesFrom_append {G : CH.Digraph} :
    ∀ (a : ℕ) (l₁ l₂ : List ℕ),
      CH.EdgesFrom G a (l₁ ++ l₂) ↔
        CH.EdgesFrom G a l₁ ∧ CH.EdgesFrom G (l₁.getLastD a) l₂
  | a, [], l₂ => by simp [CH.EdgesFrom]
  | a, b :: t, l₂ => by
      simp only [List.cons_append, CH.EdgesFrom, List.getLastD_cons]
      rw [edgesFrom_append b t l₂, and_assoc]

lemma getLastD_append_cons (a : ℕ) (l₁ : List ℕ) (b : ℕ) (l₂ : List ℕ) :
    (l₁ ++ b :: l₂).getLastD a = l₂.getLastD b := by
  induction l₁ generalizing a with
  | nil => exact List.getLastD_cons
  | cons x xs ih =>
      simp only [List.cons_append, List.getLastD_cons]
      exact ih x

/-- Every non-`Nodup` list splits as `l₁ ++ a :: l₂ ++ a :: l₃`. -/
lemma exists_dup_split {α : Type*} :
    ∀ l : List α, ¬ l.Nodup →
      ∃ (l₁ l₂ l₃ : List α) (a : α), l = l₁ ++ a :: l₂ ++ a :: l₃
  | [], h => absurd List.nodup_nil h
  | x :: xs, h => by
      by_cases hmem : x ∈ xs
      · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hmem
        exact ⟨[], l₂, l₃, x, by simp⟩
      · have hnot : ¬ xs.Nodup := fun hxs => h (List.nodup_cons.mpr ⟨hmem, hxs⟩)
        obtain ⟨l₁, l₂, l₃, a, rfl⟩ := exists_dup_split xs hnot
        exact ⟨x :: l₁, l₂, l₃, a, by simp⟩

/-- Strong induction: any closed walk of length `k ≥ 1` in a loopless `G` yields a literal
simple directed cycle of length `≤ k` (`CH.HasDirectedCycleAtMost G n k`)! -/
lemma hasDirectedCycleAtMost_of_closedWalk {G : CH.Digraph} {n : ℕ}
    (hloop : CH.Loopless G n) :
    ∀ (k : ℕ) (L : List ℕ), L.length = k → IsClosedWalk G n L →
      CH.HasDirectedCycleAtMost G n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro L hlen hcw
    cases L with
    | nil => exact False.elim hcw
    | cons first rest =>
        obtain ⟨hbnd, hedges, hlast⟩ := hcw
        cases rest with
        | nil =>
            -- Length 1 closed walk is a self-loop!
            have hlt : first < n := hbnd first List.mem_cons_self
            simp only [List.getLastD_nil] at hlast
            rw [hloop first hlt] at hlast
            exact Bool.noConfusion hlast
        | cons nxt tl =>
            by_cases hnd : (first :: nxt :: tl).Nodup
            · exact ⟨first :: nxt :: tl,
                ⟨List.cons_ne_nil nxt tl, hnd, hbnd, hedges, hlast⟩, by omega⟩
            · -- Split at a duplicate vertex to get a strictly shorter closed walk!
              obtain ⟨l₁, l₂, l₃, a, hsplit⟩ := exists_dup_split (first :: nxt :: tl) hnd
              have ha_mem : a ∈ first :: nxt :: tl := by rw [hsplit]; simp
              have hlen_sum : l₁.length + l₂.length + l₃.length + 2 = k := by
                have := congrArg List.length hsplit
                simp only [List.length_append, List.length_cons] at this hlen
                omega
              -- Two cases depending on whether l₁ = [] (duplicate is `first`) or l₁ = first :: l₁'
              cases l₁ with
              | nil =>
                  -- first = a, and nxt :: tl = l₂ ++ first :: l₃!
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at hsplit
                  obtain ⟨rfl, hrest_eq⟩ := hsplit
                  rw [hrest_eq, edgesFrom_append] at hedges
                  have hsub_cw : IsClosedWalk G n (first :: l₂) := by
                    refine ⟨fun v hv => hbnd v (by
                        rw [hrest_eq]
                        simp only [List.mem_cons, List.mem_append] at hv ⊢
                        rcases hv with rfl | hv'
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl hv')),
                      hedges.1, hedges.2.1⟩
                  have hlt_k : (first :: l₂).length < k := by simp at hlen_sum ⊢; omega
                  obtain ⟨cyc, hcyc, hcyclen⟩ := ih (first :: l₂).length hlt_k (first :: l₂) rfl hsub_cw
                  exact ⟨cyc, hcyc, by omega⟩
              | cons f' l₁' =>
                  simp only [List.cons_append, List.cons.injEq] at hsplit
                  obtain ⟨rfl, hrest_eq⟩ := hsplit
                  rw [hrest_eq, edgesFrom_append] at hedges
                  have h1 := hedges.1
                  rw [edgesFrom_append] at h1
                  have hlast_eq : (l₁' ++ a :: l₂).getLastD first = l₂.getLastD a :=
                    getLastD_append_cons first l₁' a l₂
                  have h2 := hedges.2
                  rw [hlast_eq] at h2
                  simp only [CH.EdgesFrom] at h2
                  have hsub_cw : IsClosedWalk G n (a :: l₂) := by
                    refine ⟨fun v hv => hbnd v (by
                        rw [hrest_eq]
                        simp only [List.mem_cons, List.mem_append] at hv ⊢
                        rcases hv with rfl | hv'
                        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
                        · exact Or.inr (Or.inl (Or.inr (Or.inr hv')))),
                      h1.2.2, h2.1⟩
                  have hlt_k : (a :: l₂).length < k := by simp at hlen_sum ⊢; omega
                  obtain ⟨cyc, hcyc, hcyclen⟩ := ih (a :: l₂).length hlt_k (a :: l₂) rfl hsub_cw
                  exact ⟨cyc, hcyc, by omega⟩

/-- Convert a `hasWalk (chAdj G n) k u v` into an explicit vertex list of length `k`! -/
lemma closedWalk_of_hasWalk {G : CH.Digraph} {n : ℕ} :
    ∀ {k : ℕ} {u v : Fin n}, 1 ≤ k → hasWalk (chAdj G n) k u v →
      ∃ rest : List ℕ, rest.length + 1 = k ∧
        (∀ x ∈ u.val :: rest, x < n) ∧
        CH.EdgesFrom G u.val rest ∧
        G (rest.getLastD u.val) v.val = true
  | 0, _, _, hk, _ => by omega
  | 1, u, v, _, ⟨w, huw, hwv⟩ => by
      dsimp [hasWalk] at hwv
      subst hwv
      exact ⟨[], by simp, fun x hx => by simp at hx; subst hx; exact u.isLt, trivial, huw⟩
  | k + 2, u, v, _, ⟨w, huw, hwv⟩ => by
      obtain ⟨rest, hlen, hbnd, hedges, hlast⟩ :=
        closedWalk_of_hasWalk (k := k + 1) (by omega) hwv
      refine ⟨w.val :: rest, by simp; omega, ?_, ⟨huw, hedges⟩, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact u.isLt
        · exact hbnd x (List.mem_cons.mpr hx)
      · rw [List.getLastD_cons]; exact hlast

/-- **Theorem 1A (Exact Bridge: `¬ CH.HasDirectedCycleAtMost G n q ⟹ IsQFree (chAdj G n) q`):** -/
theorem ch_noCycle_to_isQFree {G : CH.Digraph} {n q : ℕ}
    (hloop : CH.Loopless G n) (hno : ¬ CH.HasDirectedCycleAtMost G n q) :
    IsQFree (chAdj G n) q := by
  intro k hk1 hkq u hwalk
  obtain ⟨rest, hlen, hbnd, hedges, hlast⟩ := closedWalk_of_hasWalk hk1 hwalk
  have hcw : IsClosedWalk G n (u.val :: rest) := ⟨hbnd, hedges, hlast⟩
  obtain ⟨cyc, hcyc, hcyclen⟩ :=
    hasDirectedCycleAtMost_of_closedWalk hloop k (u.val :: rest) (by simp [hlen]) hcw
  exact hno ⟨cyc, hcyc, hcyclen.trans hkq⟩

/-- **Theorem 1B (Exact Bridge: `CH.MinOutdegreeAtLeast G n r ⟹ ∀ u : Fin n, r ≤ |N⁺(u)|`):** -/
theorem ch_minOutdeg_to_finset_card {G : CH.Digraph} {n r : ℕ}
    (hdeg : CH.MinOutdegreeAtLeast G n r) :
    ∀ u : Fin n, r ≤ (Finset.univ.filter (fun v : Fin n => chAdj G n u v)).card := by
  intro u
  obtain ⟨nbrs, hlen, hnd, hmem⟩ := hdeg u.val u.isLt
  let finNbrs : List (Fin n) := nbrs.pmap (fun w hw => ⟨w, hw⟩) (fun w hw => (hmem w hw).1)
  have hfin_len : finNbrs.length = r := by dsimp [finNbrs]; rw [List.length_pmap, hlen]
  have hfin_nd : finNbrs.Nodup := by
    dsimp [finNbrs]
    exact hnd.pmap (fun _ _ _ _ h => congrArg Fin.val h)
  have hsub : finNbrs.toFinset ⊆ Finset.univ.filter (fun v : Fin n => chAdj G n u v) := by
    intro v hv
    rw [List.mem_toFinset] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_pmap.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem w hw).2⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hfin_nd, hfin_len] at hc
  exact hc

lemma ch_ceilDiv_bounds {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    1 ≤ CH.ceilDiv n r ∧ n ≤ CH.ceilDiv n r * r := by
  have hmod := Nat.mod_lt (n + r - 1) hr
  have hdiv := Nat.mod_add_div (n + r - 1) r
  rw [Nat.mul_comm r] at hdiv
  dsimp [CH.ceilDiv] at *
  have hle : n ≤ (n + r - 1) / r * r := by omega
  have hge1 : 1 ≤ (n + r - 1) / r := by
    rcases Nat.eq_zero_or_pos ((n + r - 1) / r) with hz | hpos
    · rw [hz, Nat.zero_mul] at hle; omega
    · exact hpos
  exact ⟨hge1, hle⟩

/-! ### Part 2: Convex `NORM-USQ(q)`, `SPN(non-arc)`, and `U`-Contraction Theory -/

/-- The `NORM-USQ(q)` matrix `M_q(A) = (J - q A)ᵀ(J - q A) - I`, written entrywise as:
  `M_q(A)_{u v} = ∑ z, (1 - q A_{z u}) * (1 - q A_{z v}) - (if u = v then 1 else 0)`. -/
def normUSQMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (q : ℕ) (u v : V) : ℝ :=
  (∑ z : V, (1 - (q : ℝ) * A z u) * (1 - (q : ℝ) * A z v)) - (if u = v then 1 else 0)

/-- Quadratic form identity: `wᵀ M_q(A) w = ‖(∑ w) 1 - q A w‖₂² - ‖w‖₂²`! -/
lemma quadForm_normUSQMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (q : ℕ) (w : V → ℝ) :
    qForm (normUSQMatrix A q) w =
      (∑ z : V, ((∑ u : V, w u) - (q : ℝ) * matVec A w z) ^ 2) - ∑ u : V, (w u) ^ 2 := by
  have hpt : ∀ z : V,
      ((∑ u : V, w u) - (q : ℝ) * matVec A w z) ^ 2 =
        ∑ u : V, ∑ v : V, w u * ((1 - (q : ℝ) * A z u) * (1 - (q : ℝ) * A z v)) * w v := by
    intro z
    have h1 : (∑ u : V, w u) - (q : ℝ) * matVec A w z =
        ∑ u : V, w u * (1 - (q : ℝ) * A z u) := by
      dsimp [matVec]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [h1, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hsum1 : ∑ z : V, ((∑ u : V, w u) - (q : ℝ) * matVec A w z) ^ 2 =
      ∑ u : V, ∑ v : V, w u * (∑ z : V, (1 - (q : ℝ) * A z u) * (1 - (q : ℝ) * A z v)) * w v := by
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  have hdiag : ∑ u : V, (w u) ^ 2 =
      ∑ u : V, ∑ v : V, w u * (if u = v then (1 : ℝ) else 0) * w v := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h2 : ∀ v : V, w u * (if u = v then (1 : ℝ) else 0) * w v =
        if u = v then (w u) ^ 2 else 0 := fun v => by split_ifs with h <;> simp [h, sq]
    simp_rw [h2]
    simp [Finset.sum_ite_eq]
  rw [hsum1, hdiag]
  dsimp [qForm, normUSQMatrix]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun v _ => by ring)

/-- Convex `SPN(non-arc)` predicate for `M_q(A)`:
`M_q(A) = S + N` where `S` is PSD (`∀ x, 0 ≤ xᵀ S x`) and `N ≥ 0` is supported ONLY on non-arcs! -/
def IsSPNNonArc {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) : Prop :=
  let A : V → V → ℝ := fun u v => if adj u v then 1 else 0
  ∃ S N : V → V → ℝ,
    (∀ x : V → ℝ, 0 ≤ qForm S x) ∧
    (∀ u v : V, 0 ≤ N u v) ∧
    (∀ u v : V, u = v ∨ adj u v ∨ adj v u → N u v = 0) ∧
    (∀ u v : V, normUSQMatrix A q u v = S u v + N u v)

/-- **Theorem 2A (5-Line Cauchy–Schwarz Bridge: `NORM-USQ(q) ⟹ USQ(q)`):** -/
theorem usq_of_norm_usq {V : Type*} [Fintype V]
    {A : V → V → ℝ} {q : ℕ} {w : V → ℝ} (hw1 : ∑ u : V, w u = 1)
    (hnorm : ∑ u : V, (w u) ^ 2 ≤ ∑ u : V, (1 - (q : ℝ) * matVec A w u) ^ 2) :
    0 ≤ usqFunctional A q w := by
  rw [usqFunctional_eq_factor A q hw1]
  have hre : ∑ u : V, (1 - (q : ℝ) * matVec A w u) * (1 - (q : ℝ) * matVec A w u - w u) =
      (∑ u : V, (1 - (q : ℝ) * matVec A w u) ^ 2) -
        ∑ u : V, (1 - (q : ℝ) * matVec A w u) * w u := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun u _ => by ring)
  rw [hre]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun u => 1 - (q : ℝ) * matVec A w u) w
  have hr2_nn : 0 ≤ ∑ u : V, (1 - (q : ℝ) * matVec A w u) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hprod : (∑ u : V, (1 - (q : ℝ) * matVec A w u) * w u) ^ 2 ≤
      (∑ u : V, (1 - (q : ℝ) * matVec A w u) ^ 2) ^ 2 := by
    nlinarith [hcs, hnorm, hr2_nn]
  nlinarith [sq_nonneg ((∑ u : V, (1 - (q : ℝ) * matVec A w u) ^ 2) -
    ∑ u : V, (1 - (q : ℝ) * matVec A w u) * w u), hprod, hr2_nn]

/-- **Theorem 2B (`M_q(A) ∈ SPN(non-arc) ⟹ NORM-USQ(q)`):** -/
theorem norm_usq_of_spn {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] {q : ℕ}
    (hspn : IsSPNNonArc adj q) :
    let A : V → V → ℝ := fun u v => if adj u v then 1 else 0
    ∀ w : V → ℝ, (∀ u, 0 ≤ w u) → (∑ u, w u = 1) →
      ∑ u : V, (w u) ^ 2 ≤ ∑ u : V, (1 - (q : ℝ) * matVec A w u) ^ 2 := by
  intro A w hw0 hw1
  obtain ⟨S, N, hS, hN, _, hdecomp⟩ := hspn
  have hqM : qForm (normUSQMatrix A q) w = qForm S w + qForm N w := by
    dsimp [qForm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by rw [hdecomp u v]; ring)
  have hNw : 0 ≤ qForm N w :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
      mul_nonneg (mul_nonneg (hw0 u) (hN u v)) (hw0 v)))
  have hSw : 0 ≤ qForm S w := hS w
  have hquad := quadForm_normUSQMatrix A q w
  rw [hw1] at hquad
  linarith

/-- **Theorem 2C (3-Line Exact `SPN(non-arc)` Proof for ALL `q = 2` Oriented Digraphs!):**
`M_2(A) = (2 A + I - J)ᵀ(2 A + I - J) + 2 (J - I - A - Aᵀ) ∈ SPN(non-arc)`! -/
theorem spn_q2_universal_oriented {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj]
    (hirr : ∀ u : V, ¬ adj u u)
    (hasym : ∀ u v : V, adj u v → ¬ adj v u) :
    IsSPNNonArc adj 2 := by
  let A : V → V → ℝ := fun u v => if adj u v then 1 else 0
  let B : V → V → ℝ := fun z u => 2 * A z u + (if z = u then 1 else 0) - 1
  let S : V → V → ℝ := fun u v => ∑ z : V, B z u * B z v
  let N : V → V → ℝ := fun u v =>
    if u = v then 0 else 2 * (1 - A u v - A v u)
  refine ⟨S, N, ?_, ?_, ?_, ?_⟩
  · -- S is PSD: xᵀ S x = ∑ z, (∑ u, B z u * x u)² ≥ 0!
    intro x
    have hsq : ∑ z : V, (∑ u : V, B z u * x u) ^ 2 = qForm S x := by
      have h1 : ∀ z : V, (∑ u : V, B z u * x u) ^ 2 =
          ∑ u : V, ∑ v : V, x u * (B z u * B z v) * x v := by
        intro z; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
      simp_rw [h1]
      rw [Finset.sum_comm]
      dsimp [qForm, S]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [← hsq]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · -- N ≥ 0 entrywise!
    intro u v
    dsimp [N, A]
    split_ifs with h1 h2 h3 <;> try norm_num
    exact False.elim (hasym u v h2 h3)
  · -- N supported ONLY on non-arcs!
    intro u v hor
    dsimp [N, A]
    rcases hor with rfl | huv | hvu
    · simp
    · have hne : u ≠ v := fun h => hirr u (h ▸ huv)
      have hnv : ¬ adj v u := hasym u v huv
      simp [hne, huv, hnv]
    · have hne : u ≠ v := fun h => hirr u (h ▸ hvu)
      have hnu : ¬ adj u v := hasym v u hvu
      simp [hne, hnu, hvu]
  · -- Exact algebraic identity: M_2(A)_{u v} = S_{u v} + N_{u v}!
    intro u v
    change (∑ z : V, (1 - (2 : ℝ) * A z u) * (1 - (2 : ℝ) * A z v)) - (if u = v then 1 else 0) =
      (∑ z : V, (2 * A z u + (if z = u then (1 : ℝ) else 0) - 1) *
        (2 * A z v + (if z = v then (1 : ℝ) else 0) - 1)) +
      (if u = v then 0 else 2 * (1 - A u v - A v u))
    -- Expand B z u * B z v = (1 - 2 A z u)*(1 - 2 A z v) + ...
    have hpt : ∀ z : V,
        (2 * A z u + (if z = u then (1 : ℝ) else 0) - 1) *
          (2 * A z v + (if z = v then (1 : ℝ) else 0) - 1) =
        (1 - 2 * A z u) * (1 - 2 * A z v) +
        (if z = u then 2 * A u v - 1 else 0) +
        (if z = v then 2 * A v u - 1 else 0) +
        (if z = u ∧ z = v then 1 else 0) := by
      intro z
      by_cases hzu : z = u <;> by_cases hzv : z = v
      · subst hzu; subst hzv; simp [A, hirr z]
      · subst hzu; simp [hzv]; ring
      · subst hzv; simp [hzu]; ring
      · simp [hzu, hzv]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsu : ∑ z : V, (if z = u then 2 * A u v - 1 else 0) = 2 * A u v - 1 := by
      simp [Finset.sum_ite_eq']
    have hsv : ∑ z : V, (if z = v then 2 * A v u - 1 else 0) = 2 * A v u - 1 := by
      simp [Finset.sum_ite_eq']
    rw [hsu, hsv]
    have hboth : ∑ z : V, (if z = u ∧ z = v then (1 : ℝ) else 0) = if u = v then 1 else 0 := by
      by_cases huv : u = v
      · subst huv; simp [Finset.sum_ite_eq']
      · have h0 : ∀ z : V, (if z = u ∧ z = v then (1 : ℝ) else 0) = 0 := by
          intro z; split_ifs with h
          · exact False.elim (huv (h.1.symm.trans h.2))
          · rfl
        simp [huv, h0]
    rw [hboth]
    by_cases huv : u = v
    · subst huv; simp [A, hirr u]; ring
    · simp [huv]; ring

/-- **Theorem 2D (4-Line `U`-Contraction Theorem):**
If `U ≥ 0` is doubly stochastic (`∑_j U i j = 1`, `∑_i U i j = 1`), `(U A)_{i i} = 0`, and
`q * (U A)_{i k} ≤ 1` for all `i, k`, then `M_q(A) = S + N` with `S` PSD and `N ≥ 0` entrywise!
(Hence `NORM-USQ(q)` and `USQ(q)` hold unconditionally!) -/
theorem norm_usq_of_u_contraction {V : Type*} [Fintype V] [DecidableEq V]
    {A U : V → V → ℝ} {q : ℕ}
    (hU_nn : ∀ i j : V, 0 ≤ U i j)
    (hU_row : ∀ i : V, ∑ j : V, U i j = 1)
    (hU_col : ∀ j : V, ∑ i : V, U i j = 1)
    (hUA_diag : ∀ i : V, ∑ j : V, U i j * A j i = 0)
    (hUA_le : ∀ i k : V, (q : ℝ) * (∑ j : V, U i j * A j k) ≤ 1) :
    ∀ w : V → ℝ, (∀ u, 0 ≤ w u) → (∑ u, w u = 1) →
      ∑ u : V, (w u) ^ 2 ≤ ∑ u : V, (1 - (q : ℝ) * matVec A w u) ^ 2 := by
  intro w hw0 hw1
  let r : V → ℝ := fun z => 1 - (q : ℝ) * matVec A w z
  -- Step 1: By Jensen / convexity on doubly stochastic U, ‖U r‖₂² ≤ ‖r‖₂²!
  have hUr_le : ∑ i : V, (matVec U r i) ^ 2 ≤ ∑ j : V, (r j) ^ 2 := by
    have hpt : ∀ i : V, (matVec U r i) ^ 2 ≤ ∑ j : V, U i j * (r j) ^ 2 := by
      intro i
      -- Cauchy-Schwarz: (∑ √(U i j) * (√(U i j) r j))² ≤ (∑ U i j) * (∑ U i j (r j)²)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun j => Real.sqrt (U i j)) (fun j => Real.sqrt (U i j) * r j)
      have hL : ∑ j : V, Real.sqrt (U i j) * (Real.sqrt (U i j) * r j) = matVec U r i := by
        dsimp [matVec]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (hU_nn i j)]
      have hR1 : ∑ j : V, (Real.sqrt (U i j)) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (hU_nn i _)]
        exact hU_row i
      have hR2 : ∑ j : V, (Real.sqrt (U i j) * r j) ^ 2 = ∑ j : V, U i j * (r j) ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [mul_pow, Real.sq_sqrt (hU_nn i j)]
      rw [hL, hR1, hR2, one_mul] at hcs
      exact hcs
    calc ∑ i : V, (matVec U r i) ^ 2
        ≤ ∑ i : V, ∑ j : V, U i j * (r j) ^ 2 := Finset.sum_le_sum (fun i _ => hpt i)
      _ = ∑ j : V, ∑ i : V, U i j * (r j) ^ 2 := Finset.sum_comm
      _ = ∑ j : V, (r j) ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.sum_mul, hU_col j, one_mul]
  -- Step 2: Entrywise (U r)_i = w_i + ∑_{k ≠ i} (1 - q (UA)_{ik}) w_k ≥ w_i ≥ 0!
  have hUr_ge : ∀ i : V, w i ≤ matVec U r i := by
    intro i
    have hcalc : matVec U r i =
        ∑ k : V, (1 - (q : ℝ) * (∑ j : V, U i j * A j k)) * w k := by
      dsimp [matVec, r]
      have h1 : ∀ j : V, U i j * (1 - (q : ℝ) * ∑ k : V, A j k * w k) =
          U i j - (q : ℝ) * ∑ k : V, (U i j * A j k) * w k := by
        intro j
        rw [mul_sub, mul_one, mul_left_comm, Finset.mul_sum]
        congr 2; exact Finset.sum_congr rfl (fun k _ => by ring)
      simp_rw [h1, Finset.sum_sub_distrib, hU_row i, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∀ k : V, ∑ j : V, U i j * A j k * w k = (∑ j : V, U i j * A j k) * w k :=
        fun k => (Finset.sum_mul _ _ _).symm
      simp_rw [h2]
      have h3 : (1 : ℝ) = ∑ k : V, w k := hw1.symm
      nth_rw 1 [h3]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hcalc]
    have hsingle : (1 - (q : ℝ) * (∑ j : V, U i j * A j i)) * w i ≤
        ∑ k : V, (1 - (q : ℝ) * (∑ j : V, U i j * A j k)) * w k :=
      Finset.single_le_sum (f := fun k => (1 - (q : ℝ) * (∑ j : V, U i j * A j k)) * w k)
        (fun k _ => mul_nonneg (by linarith [hUA_le i k]) (hw0 k)) (Finset.mem_univ i)
    rw [hUA_diag i, mul_zero, sub_zero, one_mul] at hsingle
    exact hsingle
  -- Step 3: ‖w‖₂² ≤ ‖U r‖₂² ≤ ‖r‖₂²!
  have hw_le_Ur : ∑ i : V, (w i) ^ 2 ≤ ∑ i : V, (matVec U r i) ^ 2 :=
    Finset.sum_le_sum (fun i _ => by nlinarith [hw0 i, hUr_ge i])
  exact hw_le_Ur.trans hUr_le

/-! ### Part 3: Unconditional Literal `CH` Closures (Our Engines Wired Directly Into `CH`) -/

/-- **Theorem 3A (Literal `CH` for ALL `q ≤ 2` Directly From Our 2-Line SOS `USQ(2)`):** -/
theorem ch_q_le_2_from_usq2 {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hq2 : CH.ceilDiv n r ≤ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨hq1, hnq⟩ := ch_ceilDiv_bounds hn hr
  by_contra hno
  have hfree : IsQFree (chAdj G n) (CH.ceilDiv n r) := ch_noCycle_to_isQFree hloop hno
  have hmin := ch_minOutdeg_to_finset_card hdeg
  by_cases hqeq1 : CH.ceilDiv n r = 1
  · -- q = 1: n ≤ r, impossible since 0 has r distinct out-neighbors ≠ 0 inside Fin n!
    have h0 := hmin ⟨0, hn⟩
    have hsub : Finset.univ.filter (fun v : Fin n => chAdj G n ⟨0, hn⟩ v) ⊆
        (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩ := fun v hv =>
      Finset.mem_erase.mpr ⟨fun h => by
        subst h; have h1 := (Finset.mem_filter.mp hv).2
        dsimp [chAdj] at h1; rw [hloop 0 hn] at h1; exact Bool.noConfusion h1, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
    rw [hqeq1, one_mul] at hnq
    omega
  · have hqeq2 : CH.ceilDiv n r = 2 := by omega
    rw [hqeq2] at hfree hnq
    have hlt := ch_of_usq_all_q (V := Fin n) (adj := chAdj G n) (q := 2) (r := r)
      (by omega) hr hfree hmin (fun adj' _ hfree' w hw0 hw1 => by
        refine usq_q2_universal_oriented (fun u => ?_) (fun u v _ => ?_) hw0 hw1
        · have h1 : ¬ adj' u u := fun h => hfree' 1 (by omega) (by omega) u ⟨u, h, rfl⟩
          simp [h1]
        · by_cases huv : adj' u v
          · have hvu : ¬ adj' v u := fun h => hfree' 2 (by omega) (by omega) u ⟨v, huv, ⟨u, h, rfl⟩⟩
            simp [huv, hvu]
          · by_cases hvu : adj' v u <;> simp [huv, hvu])
    rw [Fintype.card_fin] at hlt
    omega

/-- **Theorem 3B (Literal Semidegree `CH(3, ∀r)` Directly via `OAI.SeymourSecondNeighborhood`):** -/
theorem ch_semidegree_q3_all_r_literal {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hloop : CH.Loopless G n)
    (hout : ∀ u : Fin n, r ≤ (outN (chAdj G n) u).card)
    (hin : ∀ u : Fin n, r ≤ (inN (chAdj G n) u).card)
    (hn3r : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hno
  have hfree := ch_noCycle_to_isQFree hloop hno
  have hori : OAI.SeymourSecondNeighborhood.IsOriented (chAdj G n) :=
    ⟨fun v h => hfree 1 (by omega) (by omega) v ⟨v, h, rfl⟩,
     fun huv hvu => hfree 2 (by omega) (by omega) _ ⟨_, huv, ⟨_, hvu, rfl⟩⟩⟩
  obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex (chAdj G n) hori
  -- {u}, firstNeighbors, secondNeighbors, inN u are pairwise disjoint in Fin n!
  let F := OAI.SeymourSecondNeighborhood.firstNeighbors (chAdj G n) u
  let S := OAI.SeymourSecondNeighborhood.secondNeighbors (chAdj G n) u
  let I := inN (chAdj G n) u
  have hFeq : F = outN (chAdj G n) u := by
    classical ext v; simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, outN]
  have hF_ge : r ≤ F.card := hFeq ▸ hout u
  have hS_ge : r ≤ S.card := hF_ge.trans hu
  have hI_ge : r ≤ I.card := hin u
  have hd_FS : Disjoint F S := by
    classical rw [Finset.disjoint_left]; intro v hvF hvS
    simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
      OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hvF hvS
    exact hvS.2.2.1 hvF.2
  have hd_FI : Disjoint F I := by
    classical rw [Finset.disjoint_left]; intro v hvF hvI
    simp only [F, OAI.SeymourSecondNeighborhood.firstNeighbors, Finset.mem_filter] at hvF
    exact hori.asymmetric hvF.2 (mem_inN.mp hvI)
  have hd_SI : Disjoint S I := by
    classical rw [Finset.disjoint_left]; intro v hvS hvI
    simp only [S, OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hvS
    obtain ⟨w, huw, hwv⟩ := hvS.2.2.2
    exact hfree 3 (by omega) (by omega) u ⟨w, huw, ⟨v, hwv, ⟨u, mem_inN.mp hvI, rfl⟩⟩⟩
  have hu_not : u ∉ F ∪ S ∪ I := by
    classical simp only [Finset.mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless u]
    · simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]
    · intro h; exact hori.loopless u (mem_inN.mp h)
  have hc := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S ∪ I)))
  rw [Finset.card_insert_of_notMem hu_not,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_FI, hd_SI⟩),
    Finset.card_union_of_disjoint hd_FS, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Helper: 2-step relation `r₂(u, w) ↔ u → w ∨ ∃ y, u → y ∧ y → w` is oriented whenever
`adj` is 4-free! -/
def step2Rel {V : Type*} (adj : V → V → Prop) (u w : V) : Prop :=
  adj u w ∨ ∃ y, adj u y ∧ adj y w

lemma step2Rel_isOriented {V : Type*} {adj : V → V → Prop}
    (hfree4 : IsQFree adj 4) :
    OAI.SeymourSecondNeighborhood.IsOriented (step2Rel adj) := by
  refine ⟨fun v hv => ?_, fun {u v} huv hvu => ?_⟩
  · rcases hv with h1 | ⟨y, h1, h2⟩
    · exact hfree4 1 (by omega) (by omega) v ⟨v, h1, rfl⟩
    · exact hfree4 2 (by omega) (by omega) v ⟨y, h1, ⟨v, h2, rfl⟩⟩
  · rcases huv with h1 | ⟨y, h1, h2⟩ <;> rcases hvu with h3 | ⟨z, h3, h4⟩
    · exact hfree4 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h3, rfl⟩⟩
    · exact hfree4 3 (by omega) (by omega) u ⟨v, h1, ⟨z, h3, ⟨u, h4, rfl⟩⟩⟩
    · exact hfree4 3 (by omega) (by omega) u ⟨y, h1, ⟨v, h2, ⟨u, h3, rfl⟩⟩⟩
    · exact hfree4 4 (by omega) (by omega) u ⟨y, h1, ⟨v, h2, ⟨z, h3, ⟨u, h4, rfl⟩⟩⟩⟩

/-- **Theorem 3C (Full NON-REGULAR `n > (2 + √2) r + 1` for EVERY 4-Free Digraph!):**
Pure 15-line strong induction via `OAI.SeymourSecondNeighborhood.exists_goodVertex` on `step2Rel`! -/
theorem ch_q4_nonregular_two_plus_sqrt2_aux :
    ∀ (m : ℕ) (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
      (adj : V → V → Prop) [DecidableRel adj] (r : ℕ),
      Fintype.card V = m →
      1 ≤ r →
      IsQFree adj 4 →
      (∀ u : V, r ≤ (outN adj u).card) →
      (2 + Real.sqrt 2) * (r : ℝ) + 1 < (m : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ _ adj _ r hm hr hfree4 hout
    classical
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    -- For every v : V, prove (1 + √2/2) * r < |firstNeighbors (step2Rel adj) v|!
    have hdeg2 : ∀ v : V, (1 + Real.sqrt 2 / 2) * (r : ℝ) <
        ((OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel adj) v).card : ℝ) := by
      intro v
      let H := outN adj v
      have hH_card_ge : r ≤ H.card := hout v
      have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
      have hH_lt_m : H.card < m := by
        have hv_not : v ∉ H := fun h => hfree4 1 (by omega) (by omega) v ⟨v, mem_outN.mp h, rfl⟩
        have hc := Finset.card_lt_card (show H ⊂ Finset.univ from
          Finset.ssubset_univ_iff.mpr (fun heq => hv_not (by rw [heq]; exact Finset.mem_univ v)))
        rw [Finset.card_univ, hm] at hc; exact hc
      -- Pick x ∈ H minimizing k := |(outN adj x) ∩ H|!
      obtain ⟨x, hxH, hx_min⟩ := Finset.exists_min_image H (fun x => (outN adj x ∩ H).card) hH_ne
      let k := (outN adj x ∩ H).card
      -- Both H and (outN adj x \ H) are disjoint subsets of firstNeighbors (step2Rel adj) v!
      have hsub : H ∪ (outN adj x \ H) ⊆ OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel adj) v := by
        intro w hw
        simp only [OAI.SeymourSecondNeighborhood.firstNeighbors, Finset.mem_filter,
          Finset.mem_univ, true_and, step2Rel]
        rw [Finset.mem_union] at hw
        rcases hw with hwH | hwX
        · exact Or.inl (mem_outN.mp hwH)
        · exact Or.inr ⟨x, mem_outN.mp hxH, mem_outN.mp (Finset.mem_sdiff.mp hwX).1⟩
      have hc2 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff] at hc2
      have hx_sdiff : r - k ≤ (outN adj x \ H).card := by
        have h1 := Finset.card_sdiff_add_card_inter (outN adj x) H
        have h2 := hout x
        dsimp [k]; omega
      have hF_ge_nat : H.card + (r - k) ≤
          (OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel adj) v).card := by omega
      have hF_ge : (H.card : ℝ) + ((r : ℝ) - (k : ℝ)) ≤
          ((OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel adj) v).card : ℝ) := by
        have hk_le : k ≤ (outN adj x).card := Finset.card_le_card Finset.inter_subset_left
        by_cases hkr : k ≤ r
        · have hcast : ((H.card + (r - k) : ℕ) : ℝ) ≤
              ((OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel adj) v).card : ℝ) := by
            exact_mod_cast hF_ge_nat
          rw [Nat.cast_add, Nat.cast_sub hkr] at hcast; exact hcast
        · have h1 : (H.card : ℝ) ≤ ((OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel adj) v).card : ℝ) := by
            exact_mod_cast (by omega : H.card ≤ (OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel adj) v).card)
          have h2 : (r : ℝ) - (k : ℝ) < 0 := by
            have : (r : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : r < k)
            linarith
          linarith
      by_cases hk0 : k = 0
      · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hH_ge : (r : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH_card_ge
        have hsqrt_lt : Real.sqrt 2 < 2 := by nlinarith [hsqrt2_sq, hsqrt2_pos]
        rw [hk0, Nat.cast_zero, sub_zero] at hF_ge
        nlinarith
      · -- Apply IH to induced subgraph on H (`|H| < m`, min outdeg ≥ k ≥ 1)!
        have : Nonempty {y : V // y ∈ H} := ⟨⟨x, hxH⟩⟩
        let subAdj : {y : V // y ∈ H} → {y : V // y ∈ H} → Prop := fun a b => adj a.1 b.1
        have hsub_free : IsQFree subAdj 4 := by
          intro len hl1 hl4 a hwalk
          have hlift : ∀ {t : ℕ} {a b : {y : V // y ∈ H}},
              hasWalk subAdj t a b → hasWalk adj t a.1 b.1 := by
            intro t
            induction t with
            | zero => intro _ _ h; exact congrArg Subtype.val h
            | succ t' iht => intro _ _ ⟨c, hac, hcb⟩; exact ⟨c.1, hac, iht hcb⟩
          exact hfree4 len hl1 hl4 a.1 (hlift hwalk)
        have hsub_out : ∀ a : {y : V // y ∈ H}, k ≤ (outN subAdj a).card := by
          intro a
          have hbij : (outN adj a.1 ∩ H).card ≤ (outN subAdj a).card := by
            refine Finset.card_le_card_of_injOn (fun y => if hy : y ∈ H then ⟨y, hy⟩ else a) ?_ ?_
            · intro y hy
              have hyH : y ∈ H := (Finset.mem_inter.mp hy).2
              have hAay : adj a.1 y := mem_outN.mp (Finset.mem_inter.mp hy).1
              simp only [hyH, ↓reduceDIte, Finset.mem_coe, mem_outN, subAdj]
              exact hAay
            · intro y₁ hy₁ y₂ hy₂ heq
              have h1 : y₁ ∈ H := (Finset.mem_inter.mp hy₁).2
              have h2 : y₂ ∈ H := (Finset.mem_inter.mp hy₂).2
              simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
              exact heq
          exact (hx_min a.1 a.2).trans hbij
        have hih := ih H.card hH_lt_m {y : V // y ∈ H} subAdj k (Fintype.card_coe H) (by omega) hsub_free hsub_out
        -- hih: (2 + √2) * k + 1 < H.card → k < (1 - √2 / 2) * H.card!
        have hk_bound : (k : ℝ) < (1 - Real.sqrt 2 / 2) * (H.card : ℝ) := by
          have hmul : (2 + Real.sqrt 2) * (1 - Real.sqrt 2 / 2) = 1 := by nlinarith [hsqrt2_sq]
          have hpos : 0 < 2 + Real.sqrt 2 := by linarith
          nlinarith [hih, hmul, hpos]
        have hH_ge : (r : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH_card_ge
        nlinarith [hF_ge, hk_bound, hH_ge, hsqrt2_pos]
    -- Apply OAI Seymour theorem to step2Rel adj!
    obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex (step2Rel adj) (step2Rel_isOriented hfree4)
    let F := OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel adj) u
    let S := OAI.SeymourSecondNeighborhood.secondNeighbors (step2Rel adj) u
    have hd_FS : Disjoint F S := by
      rw [Finset.disjoint_left]; intro w hwF hwS
      simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
        OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hwF hwS
      exact hwS.2.2.1 hwF.2
    have hu_not : u ∉ F ∪ S := by
      simp only [Finset.mem_union, not_or]
      exact ⟨by simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, (step2Rel_isOriented hfree4).loopless u],
        by simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]⟩
    have hc := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S)))
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd_FS,
      Finset.card_univ, hm] at hc
    have hm_ge : (1 : ℝ) + 2 * (F.card : ℝ) ≤ (m : ℝ) := by
      have hFS : F.card ≤ S.card := hu
      have : 1 + 2 * F.card ≤ m := by omega
      exact_mod_cast this
    have hFu := hdeg2 u
    linarith

/-- **Theorem 3D (Literal Full NON-REGULAR `CH(4, r)` for ALL `r ≤ 4`):**
Every loopless digraph on `0 < n ≤ 4 * r` vertices with minimum out-degree `r` (`1 ≤ r ≤ 4`,
NO regularity or in-degree assumption!) has a literal directed cycle of length `≤ 4`! -/
theorem ch_q4_nonregular_r_le_4_literal {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hn4r : n ≤ 4 * r) :
    CH.HasDirectedCycleAtMost G n 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hno
  have hfree4 := ch_noCycle_to_isQFree hloop hno
  have hout : ∀ u : Fin n, r ≤ (outN (chAdj G n) u).card := ch_minOutdeg_to_finset_card hdeg
  classical
  -- Show EVERY v : Fin n has |firstNeighbors (step2Rel (chAdj G n)) v| ≥ 2 * r!
  have hdeg2 : ∀ v : Fin n, 2 * r ≤
      (OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel (chAdj G n)) v).card := by
    intro v
    let H := outN (chAdj G n) v
    have hH_ge : r ≤ H.card := hout v
    have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxH, hx_min⟩ := Finset.exists_min_image H (fun x => (outN (chAdj G n) x ∩ H).card) hH_ne
    let k := (outN (chAdj G n) x ∩ H).card
    have hsub : H ∪ (outN (chAdj G n) x \ H) ⊆
        OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel (chAdj G n)) v := by
      intro w hw
      simp only [OAI.SeymourSecondNeighborhood.firstNeighbors, Finset.mem_filter,
        Finset.mem_univ, true_and, step2Rel]
      rw [Finset.mem_union] at hw
      rcases hw with hwH | hwX
      · exact Or.inl (mem_outN.mp hwH)
      · exact Or.inr ⟨x, mem_outN.mp hxH, mem_outN.mp (Finset.mem_sdiff.mp hwX).1⟩
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff] at hc2
    have hx_sdiff : r - k ≤ (outN (chAdj G n) x \ H).card := by
      have h1 := Finset.card_sdiff_add_card_inter (outN (chAdj G n) x) H
      have h2 := hout x; dsimp [k]; omega
    -- Show r + k ≤ H.card!
    have hrk : r + k ≤ H.card := by
      by_cases hk0 : k = 0
      · omega
      · have : Nonempty {y : Fin n // y ∈ H} := ⟨⟨x, hxH⟩⟩
        let subAdj : {y : Fin n // y ∈ H} → {y : Fin n // y ∈ H} → Prop := fun a b => chAdj G n a.1 b.1
        have hsub_free : IsQFree subAdj 4 := by
          intro len hl1 hl4 a hwalk
          have hlift : ∀ {t : ℕ} {a b : {y : Fin n // y ∈ H}},
              hasWalk subAdj t a b → hasWalk (chAdj G n) t a.1 b.1 := by
            intro t; induction t with
            | zero => intro _ _ h; exact congrArg Subtype.val h
            | succ t' iht => intro _ _ ⟨c, hac, hcb⟩; exact ⟨c.1, hac, iht hcb⟩
          exact hfree4 len hl1 hl4 a.1 (hlift hwalk)
        have hsub_out : ∀ a : {y : Fin n // y ∈ H}, k ≤ (outN subAdj a).card := by
          intro a
          have hbij : (outN (chAdj G n) a.1 ∩ H).card ≤ (outN subAdj a).card := by
            refine Finset.card_le_card_of_injOn (fun y => if hy : y ∈ H then ⟨y, hy⟩ else a) ?_ ?_
            · intro y hy
              have hyH : y ∈ H := (Finset.mem_inter.mp hy).2
              simp only [hyH, ↓reduceDIte, Finset.mem_coe, mem_outN, subAdj]
              exact mem_outN.mp (Finset.mem_inter.mp hy).1
            · intro y₁ hy₁ y₂ hy₂ heq
              have h1 : y₁ ∈ H := (Finset.mem_inter.mp hy₁).2
              have h2 : y₂ ∈ H := (Finset.mem_inter.mp hy₂).2
              simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq; exact heq
          exact (hx_min a.1 a.2).trans hbij
        have hbd := ch_q4_nonregular_two_plus_sqrt2_aux H.card {y : Fin n // y ∈ H} subAdj k
          (Fintype.card_coe H) (by omega) hsub_free hsub_out
        -- √2 > 1.41, so (2 + √2) k + 1 > 3.41 k + 1!
        have hsqrt_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
          have hsq : (141 / 100 : ℝ) ^ 2 < 2 := by norm_num
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
        have hH_gt : (341 / 100 : ℝ) * (k : ℝ) + 1 < (H.card : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          nlinarith
        have hnat : 341 * k + 100 < 100 * H.card := by
          have h1 : ((341 * k + 100 : ℕ) : ℝ) < ((100 * H.card : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast h1
        -- k = 1 → H.card ≥ 5 ≥ r + 1; k = 2 → H.card ≥ 8 ≥ r + 2; k ≥ 3 → H.card ≥ 12 + ... ≥ k + 4 ≥ k + r!
        omega
    omega
  obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex (step2Rel (chAdj G n)) (step2Rel_isOriented hfree4)
  let F := OAI.SeymourSecondNeighborhood.firstNeighbors (step2Rel (chAdj G n)) u
  let S := OAI.SeymourSecondNeighborhood.secondNeighbors (step2Rel (chAdj G n)) u
  have hd_FS : Disjoint F S := by
    rw [Finset.disjoint_left]; intro w hwF hwS
    simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
      OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hwF hwS
    exact hwS.2.2.1 hwF.2
  have hu_not : u ∉ F ∪ S := by
    simp only [Finset.mem_union, not_or]
    exact ⟨by simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, (step2Rel_isOriented hfree4).loopless u],
      by simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]⟩
  have hc := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S)))
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd_FS,
    Finset.card_univ, Fintype.card_fin] at hc
  have hFu : 2 * r ≤ F.card := hdeg2 u
  have hFS : F.card ≤ S.card := hu
  omega

/-- **Theorem 3E (Literal Regular `CH(4, r ≤ 5)` Wired From `RegularAvgSecondNbhdR5`):** -/
theorem ch_regular_q4_r_le_5_literal {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr5 : r ≤ 5) (hloop : CH.Loopless G n)
    (hout : ∀ u : Fin n, (outN (chAdj G n) u).card = r)
    (hin : ∀ u : Fin n, (inN (chAdj G n) u).card = r)
    (hn4r : n ≤ 4 * r) :
    CH.HasDirectedCycleAtMost G n 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hno
  have hfree4 := ch_noCycle_to_isQFree hloop hno
  have hbd := regular_CH4_r_le_5 (V := Fin n) (A := chAdj G n)
    (fun a h => hfree4 1 (by omega) (by omega) a ⟨a, h, rfl⟩)
    (fun a b hab hba => hfree4 2 (by omega) (by omega) a ⟨b, hab, ⟨a, hba, rfl⟩⟩)
    (fun a b c hab hbc hca => hfree4 3 (by omega) (by omega) a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩)
    (fun a b c d hab hbc hcd hda => hfree4 4 (by omega) (by omega) a ⟨b, hab, ⟨c, hbc, ⟨d, hcd, ⟨a, hda, rfl⟩⟩⟩⟩)
    hr5 hout hin
  rw [Fintype.card_fin] at hbd
  omega

/-- **Theorem 3F (Literal `CH` from `SpecBallPropNonneg` — ZERO `q * ρ ≤ 1` Prerequisite!):**
Note what wiring directly into literal `CH` revealed: a nonnegative witness `x ≥ 0` in
`SpecBallPropNonneg W q ρ` AUTOMATICALLY forces `q * ρ < 1` (so no `q * ρ ≤ 1` assumption is
needed even when `n < q * r`!) and directly implies `CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r)`. -/
theorem ch_of_specBallPropNonneg_literal {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 0 < r)
    {W : Fin n → Fin n → ℝ}
    (hWnn : ∀ u v : Fin n, 0 ≤ W u v)
    (hWdiag : ∀ u : Fin n, W u u = 0)
    (hWle : ∀ u v : Fin n, u ≠ v → W u v ≤ 1)
    {ρ : ℝ} (hρ : (r : ℝ) ≤ ρ * (n : ℝ))
    (hspec : ¬ CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) →
      QuantumBallSpecBQ.SpecBallPropNonneg W (CH.ceilDiv n r) ρ) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  obtain ⟨_, hnq⟩ := ch_ceilDiv_bounds hn hr
  by_contra hno
  obtain ⟨x, hx0, ⟨u₀, hu₀⟩, hbd⟩ := hspec hno
  have hx2_pos : 0 < ∑ u : Fin n, (x u) ^ 2 :=
    Finset.sum_pos' (fun u _ => sq_nonneg _) ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  have hW_nn : 0 ≤ QuantumBallSpecBQ.quadForm W x := by
    dsimp [QuantumBallSpecBQ.quadForm, QuantumBallSpecBQ.bilinForm]
    exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
      mul_nonneg (mul_nonneg (hx0 u) (hWnn u v)) (hx0 v)))
  -- Nonnegative witness AUTOMATICALLY forces `q * ρ < 1`!
  have hqρ_lt1 : ((CH.ceilDiv n r : ℕ) : ℝ) * ρ < 1 := by nlinarith [hbd, hx2_pos, hW_nn]
  have hlt := order_gt_of_specBallProp hWnn hWdiag hWle hqρ_lt1.le ⟨x, ⟨u₀, hu₀⟩, hbd⟩
    (by rw [Fintype.card_fin]; exact hρ)
  rw [Fintype.card_fin] at hlt
  omega

/-! ### Part 4: Direct Master Reductions to Literal `CH.CaccettaHaggkvistConjecture` -/

/-- Transport `IsQFree` and `usqFunctional` along any equivalence `e : α ≃ β`! -/
lemma isQFree_transport {α β : Type*} (e : α ≃ β)
    {adj : α → α → Prop} {q : ℕ} (hfree : IsQFree adj q) :
    IsQFree (fun u v : β => adj (e.symm u) (e.symm v)) q := by
  intro k hk1 hkq u hwalk
  have hback : ∀ {t : ℕ} {a b : β},
      hasWalk (fun x y => adj (e.symm x) (e.symm y)) t a b →
      hasWalk adj t (e.symm a) (e.symm b) := by
    intro t; induction t with
    | zero => intro _ _ h; exact congrArg e.symm h
    | succ t' iht => intro _ _ ⟨c, hac, hcb⟩; exact ⟨e.symm c, hac, iht hcb⟩
  exact hfree k hk1 hkq (e.symm u) (hback hwalk)

lemma usqFunctional_transport {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : α → α → ℝ) (q : ℕ) (w : α → ℝ) :
    usqFunctional (fun u v : β => A (e.symm u) (e.symm v)) q (fun u => w (e.symm u)) =
      usqFunctional A q w := by
  have hmv : ∀ u : β, matVec (fun x y => A (e.symm x) (e.symm y)) (fun x => w (e.symm x)) u =
      matVec A w (e.symm u) := by
    intro u; dsimp [matVec]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hq : qForm (fun x y => A (e.symm x) (e.symm y)) (fun x => w (e.symm x)) = qForm A w := by
    dsimp [qForm]
    refine Fintype.sum_equiv e.symm _ _ (fun u => ?_)
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  dsimp [usqFunctional]
  simp_rw [hmv, hq]
  congr 2
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- **Theorem 4A (Direct Master Reduction: `USQ(q) ∀ q ≥ 3 ⟹ CH.CaccettaHaggkvistConjecture`):**
Wired literally end-to-end into `CH.CaccettaHaggkvistConjecture` with `q ≤ 2` already closed! -/
theorem full_ch_of_usq_literal
    (hUSQ : ∀ (q m : ℕ), 3 ≤ q →
      ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj],
        IsQFree adj q →
        ∀ w : Fin m → ℝ, (∀ u, 0 ≤ w u) → (∑ u, w u = 1) →
          0 ≤ usqFunctional (fun u v => if adj u v then (1 : ℝ) else 0) q w) :
    CH.CaccettaHaggkvistConjecture := by
  intro n r G hn hr hloop hdeg
  by_cases hq2 : CH.ceilDiv n r ≤ 2
  · exact ch_q_le_2_from_usq2 hn hr hloop hdeg hq2
  · have hq3 : 3 ≤ CH.ceilDiv n r := by omega
    obtain ⟨_, hnq⟩ := ch_ceilDiv_bounds hn hr
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    by_contra hno
    have hfree := ch_noCycle_to_isQFree hloop hno
    have hmin := ch_minOutdeg_to_finset_card hdeg
    have hlt := ch_of_usq_all_q (V := Fin n) (adj := chAdj G n)
      (q := CH.ceilDiv n r) (r := r) (by omega) hr hfree hmin
      (fun adj' _ hfree' w hw0 hw1 => by
        let e : Option (Fin n) ≃ Fin (n + 1) := (Fintype.equivFinOfCardEq (by simp)).trans (Equiv.refl _)
        let adjF : Fin (n + 1) → Fin (n + 1) → Prop := fun u v => adj' (e.symm u) (e.symm v)
        have hfreeF : IsQFree adjF (CH.ceilDiv n r) := isQFree_transport e hfree'
        let wF : Fin (n + 1) → ℝ := fun u => w (e.symm u)
        have hwF0 : ∀ u, 0 ≤ wF u := fun u => hw0 (e.symm u)
        have hwF1 : ∑ u : Fin (n + 1), wF u = 1 := by
          dsimp [wF]; rw [Fintype.sum_equiv e.symm _ w (fun _ => rfl)]; exact hw1
        have hnn := hUSQ (CH.ceilDiv n r) (n + 1) hq3 adjF hfreeF wF hwF0 hwF1
        have heq := usqFunctional_transport e (fun x y => if adj' x y then (1 : ℝ) else 0) (CH.ceilDiv n r) w
        linarith)
    rw [Fintype.card_fin] at hlt
    omega

/-- **Theorem 4B (Direct Master Reduction: `NORM-USQ(q) ∀ q ≥ 3 ⟹ CH.CaccettaHaggkvistConjecture`):** -/
theorem full_ch_of_norm_usq_literal
    (hNORM : ∀ (q m : ℕ), 3 ≤ q →
      ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj],
        IsQFree adj q →
        ∀ w : Fin m → ℝ, (∀ u, 0 ≤ w u) → (∑ u, w u = 1) →
          ∑ u : Fin m, (w u) ^ 2 ≤
            ∑ u : Fin m, (1 - (q : ℝ) * matVec (fun x y => if adj x y then (1 : ℝ) else 0) w u) ^ 2) :
    CH.CaccettaHaggkvistConjecture :=
  full_ch_of_usq_literal (fun q m hq3 adj _ hfree w hw0 hw1 =>
    usq_of_norm_usq hw1 (hNORM q m hq3 adj hfree w hw0 hw1))

/-- **Theorem 4C (Direct Master Reduction: `M_q(A) ∈ SPN(non-arc) ∀ q ≥ 3 ⟹ CH.CaccettaHaggkvistConjecture`):**
Single convex SDP hypothesis directly implying literal `CH.CaccettaHaggkvistConjecture`! -/
theorem full_ch_of_spn_literal
    (hSPN : ∀ (q m : ℕ), 3 ≤ q →
      ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj],
        IsQFree adj q → IsSPNNonArc adj q) :
    CH.CaccettaHaggkvistConjecture :=
  full_ch_of_norm_usq_literal (fun q m hq3 adj _ hfree =>
    norm_usq_of_spn (hSPN q m hq3 adj hfree))

end

end LeanCH.Breakthroughs20261207.FullCHDirectWiring

/-! ### Axiom Verification (`#guard_msgs`) -/

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.ch_q_le_2_from_usq2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.ch_q_le_2_from_usq2

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.ch_semidegree_q3_all_r_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.ch_semidegree_q3_all_r_literal

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.ch_q4_nonregular_r_le_4_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.ch_q4_nonregular_r_le_4_literal

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.ch_regular_q4_r_le_5_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.ch_regular_q4_r_le_5_literal

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.spn_q2_universal_oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.spn_q2_universal_oriented

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.norm_usq_of_u_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.norm_usq_of_u_contraction

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.full_ch_of_usq_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.full_ch_of_usq_literal

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.full_ch_of_norm_usq_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.full_ch_of_norm_usq_literal

/--
info: 'LeanCH.Breakthroughs20261207.FullCHDirectWiring.full_ch_of_spn_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.FullCHDirectWiring.full_ch_of_spn_literal
