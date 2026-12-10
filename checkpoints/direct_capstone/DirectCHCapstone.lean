import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import LeanCH.BR.CH.Conjecture
import OAI.Combinatorics.SecondNeighborhood.Main

/-! # Direct Minimal Capstone for Literal `CH.CaccettaHaggkvistConjecture`

A single, zero-legacy-import Lean module (using `Mathlib`, `LeanCH.BR.CH.Conjecture`,
and the vendored second-neighborhood theorem) wiring literal `CH.CaccettaHaggkvistConjecture` for ALL `q ≥ 2` and
ALL `r ≥ 1` to all-`q` open goals:

1. **Quadratic Spectral/Dual Obstruction (`literal_CH_of_no_directCHObstruction`):**
   `(∀ q m, ¬ Nonempty (DirectCHObstruction q m)) → CH.CaccettaHaggkvistConjecture`
   where `DirectCHObstruction q m` (`3 ≤ q < m`) packs a minimum-order `q`-free digraph `adj` on
   `Fin m` with:
   - full fractional hereditary induction `hIH_frac` on all `2 ≤ k < m`,
   - strict interior minimizer `x > 0`, `∑ x = 1`, `μ = mSubMatForm (adjMat adj) q x < 0`,
   - strict positive dual `g > 0`, `∑ g = G > 1`, `G² ≥ 1 + (m/(m-1))(-μ)`, `‖g‖² ≥ ‖x‖² + (-μ)/(m-1)`,
   - exact coupled linear KKT: `q A x + g = G 1` and `q Aᵀ g + x = (1 - μ) 1`,
   - global primal PSD `K ⪰ 0` AND global dual PSD `K^{rev} ⪰ 0`,
   - strict invertibility `A v = 0 → v = 0`, no in-twins (`N⁻(u) ≠ N⁻(v)`), no out-twins (`N⁺(u) ≠ N⁺(v)`),
   - exact primal (`hdel_v`) AND dual (`hdel_rev_v`) single-vertex deletion inequalities,
   - strict Turán violation `1 - ‖x‖² < q xᵀ A x`.

2. **All-`q` `q`-th Neighborhood Law (`literal_CH_of_weighted_Tq`):**
   `(∀ q, 2 ≤ q → WeightedTq q) → CH.CaccettaHaggkvistConjecture`.

3. **Paired signed weights (`literal_CH_of_paired_bounds`).** The exact residual identity below
   combines both stationary equations. Constructing the two weights on each q-free support suffices.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Minimal Digraph Primitives & Exact Bridge from Literal `CH.Digraph` -/

/-- Out-neighborhood finset `N⁺(u)`. -/
def outN {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (u : V) : Finset V :=
  Finset.univ.filter (fun v => adj u v)

/-- In-neighborhood finset `N⁻(v)`. -/
def inN {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => adj u v)

lemma mem_outN {V : Type*} [Fintype V] {adj : V → V → Prop} [DecidableRel adj] {u v : V} :
    v ∈ outN adj u ↔ adj u v := by
  simp [outN]

lemma mem_inN {V : Type*} [Fintype V] {adj : V → V → Prop} [DecidableRel adj] {u v : V} :
    u ∈ inN adj v ↔ adj u v := by
  simp [inN]

/-- Existence of a directed walk of exact length `k` from `u` to `v`. -/
def hasWalk {V : Type*} (adj : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, adj u w ∧ hasWalk adj k w v

/-- A digraph is `q`-free if it has no closed directed walk of length `1 ≤ k ≤ q`. -/
def IsQFree {V : Type*} (adj : V → V → Prop) (q : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ q → ∀ u : V, ¬ hasWalk adj k u u

/-- Reversed adjacency relation `D^rev`. -/
def revAdj {V : Type*} (adj : V → V → Prop) : V → V → Prop := fun u v => adj v u

instance instDecRevAdj {V : Type*} (adj : V → V → Prop) [DecidableRel adj] :
    DecidableRel (revAdj adj) :=
  fun u v => inferInstanceAs (Decidable (adj v u))

/-- `0–1` adjacency matrix of `adj`. -/
def adjMat {V : Type*} (adj : V → V → Prop) [DecidableRel adj] (u v : V) : ℝ :=
  if adj u v then 1 else 0

/-- Matrix–vector product `(A x)_u = ∑_v A u v * x v`. -/
def matVec {V : Type*} [Fintype V] (A : V → V → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, A u v * x v

/-- Standard probability simplex `Δ_m ⊂ ℝ^m`. -/
def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ u, 0 ≤ x u) ∧ ∑ u : Fin m, x u = 1}

lemma isCompact_simplex (m : ℕ) : IsCompact (simplex m) := by
  have hsub : simplex m ⊆ Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro x hx u _
    refine ⟨hx.1 u, ?_⟩
    have hle : x u ≤ ∑ v : Fin m, x v :=
      Finset.single_le_sum (fun v _ => hx.1 v) (Finset.mem_univ u)
    linarith [hx.2]
  have hclosed : IsClosed (simplex m) := by
    have h1 : IsClosed {x : Fin m → ℝ | ∀ u, 0 ≤ x u} := by
      have : {x : Fin m → ℝ | ∀ u, 0 ≤ x u} = ⋂ u : Fin m, {x : Fin m → ℝ | 0 ≤ x u} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
    have h2 : IsClosed {x : Fin m → ℝ | ∑ u : Fin m, x u = 1} :=
      isClosed_eq (continuous_finsetSum _ fun u _ => continuous_apply u) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma isQFree_mono {V : Type*} {adj₁ adj₂ : V → V → Prop} {q : ℕ}
    (hle : ∀ u v, adj₁ u v → adj₂ u v) (hfree : IsQFree adj₂ q) : IsQFree adj₁ q := by
  have hlift : ∀ (k : ℕ) (u v : V), hasWalk adj₁ k u v → hasWalk adj₂ k u v := by
    intro k; induction k with
    | zero => intro u v h; exact h
    | succ k ih => intro u v ⟨w, huw, hwv⟩; exact ⟨w, hle u w huw, ih w v hwv⟩
  intro k hk1 hkq u hw
  exact hfree k hk1 hkq u (hlift k u u hw)

lemma isQFree_subtype {V : Type*} {adj : V → V → Prop} {q : ℕ}
    (hfree : IsQFree adj q) (P : V → Prop) :
    IsQFree (fun a b : {u : V // P u} => adj a.1 b.1) q := by
  have hlift : ∀ (k : ℕ) (a b : {u : V // P u}),
      hasWalk (fun c d : {u : V // P u} => adj c.1 d.1) k a b → hasWalk adj k a.1 b.1 := by
    intro k; induction k with
    | zero => intro a b h; subst h; rfl
    | succ k ih => intro a b ⟨c, hac, hcb⟩; exact ⟨c.1, hac, ih c b hcb⟩
  intro k hk1 hkq a hw
  exact hfree k hk1 hkq a.1 (hlift k a a hw)

lemma isQFree_transport {V W : Type*} (e : V ≃ W) {adj : V → V → Prop} {q : ℕ}
    (hfree : IsQFree adj q) : IsQFree (fun u v : W => adj (e.symm u) (e.symm v)) q := by
  have hlift : ∀ (k : ℕ) (u v : W),
      hasWalk (fun a b : W => adj (e.symm a) (e.symm b)) k u v →
      hasWalk adj k (e.symm u) (e.symm v) := by
    intro k; induction k with
    | zero => intro u v h; subst h; rfl
    | succ k ih => intro u v ⟨w, huw, hwv⟩; exact ⟨e.symm w, huw, ih w v hwv⟩
  intro k hk1 hkq u hw
  exact hfree k hk1 hkq (e.symm u) (hlift k u u hw)

lemma isQFree_revAdj {V : Type*} {adj : V → V → Prop} {q : ℕ} (hfree : IsQFree adj q) :
    IsQFree (revAdj adj) q := by
  have hconcat : ∀ (k : ℕ) (x y z : V), hasWalk adj k x y → adj y z → hasWalk adj (k + 1) x z := by
    intro k; induction k with
    | zero => intro x y z hxy hyz; subst hxy; exact ⟨z, hyz, rfl⟩
    | succ k ih => intro x y z ⟨w, hxw, hwy⟩ hyz; exact ⟨w, hxw, ih w y z hwy hyz⟩
  have hwalk_rev : ∀ (k : ℕ) (a b : V), hasWalk (revAdj adj) k a b → hasWalk adj k b a := by
    intro k; induction k with
    | zero => intro a b h; exact h.symm
    | succ k ih => intro a b ⟨c, hac, hcb⟩; exact hconcat k b c a (ih c b hcb) hac
  intro k hk1 hkq u hw
  exact hfree k hk1 hkq u (hwalk_rev k u u hw)

/-- The `Fin n` adjacency relation extracted from a literal `CH.Digraph`. -/
def chAdj (G : CH.Digraph) (n : ℕ) : Fin n → Fin n → Prop :=
  fun u v => G u.val v.val = true

instance instDecChAdj (G : CH.Digraph) (n : ℕ) : DecidableRel (chAdj G n) :=
  fun u v => inferInstanceAs (Decidable (G u.val v.val = true))

private def IsClosedWalk (G : CH.Digraph) (n : ℕ) : List ℕ → Prop
  | [] => False
  | first :: rest =>
      (∀ v, v ∈ first :: rest → v < n) ∧
      CH.EdgesFrom G first rest ∧
      G (rest.getLastD first) first = true

private lemma edgesFrom_append {G : CH.Digraph} :
    ∀ (a : ℕ) (l₁ l₂ : List ℕ),
      CH.EdgesFrom G a (l₁ ++ l₂) ↔
        CH.EdgesFrom G a l₁ ∧ CH.EdgesFrom G (l₁.getLastD a) l₂
  | a, [], l₂ => by simp [CH.EdgesFrom]
  | a, b :: t, l₂ => by
      simp only [List.cons_append, CH.EdgesFrom, List.getLastD_cons]
      rw [edgesFrom_append b t l₂, and_assoc]

private lemma getLastD_append_cons (a : ℕ) (l₁ : List ℕ) (b : ℕ) (l₂ : List ℕ) :
    (l₁ ++ b :: l₂).getLastD a = l₂.getLastD b := by
  induction l₁ generalizing a with
  | nil => exact List.getLastD_cons
  | cons x xs ih => simp only [List.cons_append, List.getLastD_cons]; exact ih x

private lemma exists_dup_split {α : Type*} :
    ∀ l : List α, ¬ l.Nodup → ∃ (l₁ l₂ l₃ : List α) (a : α), l = l₁ ++ a :: l₂ ++ a :: l₃
  | [], h => absurd List.nodup_nil h
  | x :: xs, h => by
      by_cases hmem : x ∈ xs
      · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hmem
        exact ⟨[], l₂, l₃, x, by simp⟩
      · have hnot : ¬ xs.Nodup := fun hxs => h (List.nodup_cons.mpr ⟨hmem, hxs⟩)
        obtain ⟨l₁, l₂, l₃, a, rfl⟩ := exists_dup_split xs hnot
        exact ⟨x :: l₁, l₂, l₃, a, by simp⟩

private lemma hasDirectedCycleAtMost_of_closedWalk {G : CH.Digraph} {n : ℕ}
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
            have hlt : first < n := hbnd first List.mem_cons_self
            simp only [List.getLastD_nil] at hlast
            rw [hloop first hlt] at hlast
            exact Bool.noConfusion hlast
        | cons nxt tl =>
            by_cases hnd : (first :: nxt :: tl).Nodup
            · exact ⟨first :: nxt :: tl,
                ⟨List.cons_ne_nil nxt tl, hnd, hbnd, hedges, hlast⟩, by omega⟩
            · obtain ⟨l₁, l₂, l₃, a, hsplit⟩ := exists_dup_split (first :: nxt :: tl) hnd
              have hlen_sum : l₁.length + l₂.length + l₃.length + 2 = k := by
                have := congrArg List.length hsplit
                simp only [List.length_append, List.length_cons] at this hlen
                omega
              cases l₁ with
              | nil =>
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

private lemma hasWalk_to_pathList {G : CH.Digraph} {n : ℕ} :
    ∀ (k : ℕ) (u v : Fin n), hasWalk (chAdj G n) k u v →
      ∃ rest : List ℕ,
        rest.length = k ∧
        (∀ x, x ∈ rest → x < n) ∧
        CH.EdgesFrom G u.val rest ∧
        rest.getLastD u.val = v.val
  | 0, u, v, h => by subst h; exact ⟨[], rfl, by simp, trivial, rfl⟩
  | k + 1, u, v, ⟨w, huw, hwv⟩ => by
      obtain ⟨rest, hlen, hbnd, hedges, hlast⟩ := hasWalk_to_pathList k w v hwv
      refine ⟨w.val :: rest, by simp [hlen], ?_, ⟨huw, hedges⟩, by rw [List.getLastD_cons]; exact hlast⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact w.isLt
      · exact hbnd x hx'

lemma ch_noCycle_to_isQFree {G : CH.Digraph} {n q : ℕ}
    (hloop : CH.Loopless G n) (hno : ¬ CH.HasDirectedCycleAtMost G n q) :
    IsQFree (chAdj G n) q := by
  intro k hk1 hkq u hw
  obtain ⟨rest, hlen, hbnd, hedges, hlast⟩ := hasWalk_to_pathList k u u hw
  cases rest with
  | nil => simp at hlen; omega
  | cons nxt tl =>
      have hlast' : tl.getLastD nxt = u.val := by rw [← List.getLastD_cons (a := u.val)]; exact hlast
      have hcw : IsClosedWalk G n (nxt :: tl) := ⟨hbnd, hedges.2, by rw [hlast']; exact hedges.1⟩
      obtain ⟨cyc, hcyc, hclen⟩ := hasDirectedCycleAtMost_of_closedWalk hloop k (nxt :: tl) hlen hcw
      exact hno ⟨cyc, hcyc, by omega⟩

lemma ch_minOutdeg_to_finset_card {G : CH.Digraph} {n r : ℕ}
    (hmin : CH.MinOutdegreeAtLeast G n r) (u : Fin n) :
    r ≤ (outN (chAdj G n) u).card := by
  obtain ⟨ns, hlen, hnd, hmem⟩ := hmin u.val u.isLt
  have hsub : ns.toFinset ⊆ (outN (chAdj G n) u).image Fin.val := by
    intro w hw
    have hw' := List.mem_toFinset.mp hw
    obtain ⟨hlt, hedge⟩ := hmem w hw'
    exact Finset.mem_image.mpr ⟨⟨w, hlt⟩, mem_outN.mpr hedge, rfl⟩
  have hcard1 : ns.toFinset.card = r := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have hcard2 : ((outN (chAdj G n) u).image Fin.val).card = (outN (chAdj G n) u).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  calc r = ns.toFinset.card := hcard1.symm
    _ ≤ ((outN (chAdj G n) u).image Fin.val).card := Finset.card_le_card hsub
    _ = (outN (chAdj G n) u).card := hcard2

/-- Elementary 12-line closure of `q ≤ 2` (`n ≤ 2 r`) for literal `CH`. -/
lemma ch_q_le_two {n r : ℕ} {G : CH.Digraph} (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r) (hle : n ≤ 2 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_contra hno
  have hq : CH.ceilDiv n r ≤ 2 := by
    dsimp [CH.ceilDiv]; exact (Nat.div_le_iff_le_mul_add_pred hr).mpr (by omega)
  have hq2 : 2 ≤ CH.ceilDiv n r := by
    -- If `n ≤ r`, any vertex has `r ≤ d⁺(u) < n`, impossible!
    have hlt_nr : r < n := by
      have h0 : r ≤ (outN (chAdj G n) ⟨0, hn⟩).card := ch_minOutdeg_to_finset_card hmin ⟨0, hn⟩
      have hnot : (⟨0, hn⟩ : Fin n) ∉ outN (chAdj G n) ⟨0, hn⟩ := by
        simp [mem_outN, chAdj, hloop 0 hn]
      have hsub : outN (chAdj G n) ⟨0, hn⟩ ⊆ Finset.univ.erase ⟨0, hn⟩ :=
        fun v hv => Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hv), Finset.mem_univ v⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
      omega
    dsimp [CH.ceilDiv]
    exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hfree2 : IsQFree (chAdj G n) 2 := by
    have hf := ch_noCycle_to_isQFree hloop hno
    intro k hk1 hk2 u hw; exact hf k hk1 (by omega) u hw
  have hdeg_le : ∀ u : Fin n, (outN (chAdj G n) u).card + (inN (chAdj G n) u).card ≤ n - 1 := by
    intro u
    have hdisj : Disjoint (outN (chAdj G n) u) (inN (chAdj G n) u) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact hfree2 2 (by omega) (by omega) u ⟨v, mem_outN.mp h1, ⟨u, mem_inN.mp h2, rfl⟩⟩
    have hsub : outN (chAdj G n) u ∪ inN (chAdj G n) u ⊆ Finset.univ.erase u := by
      intro v hv; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
      rintro rfl
      rcases Finset.mem_union.mp hv with h | h
      · exact hfree2 1 (by omega) (by omega) v ⟨v, mem_outN.mp h, rfl⟩
      · exact hfree2 1 (by omega) (by omega) v ⟨v, mem_inN.mp h, rfl⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hsum_eq : ∑ u : Fin n, (inN (chAdj G n) u).card = ∑ u : Fin n, (outN (chAdj G n) u).card := by
    simp only [inN, outN, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_lb : n * r ≤ ∑ u : Fin n, (outN (chAdj G n) u).card := by
    calc n * r = ∑ _u : Fin n, r := by simp
      _ ≤ ∑ u : Fin n, (outN (chAdj G n) u).card := Finset.sum_le_sum fun u _ => ch_minOutdeg_to_finset_card hmin u
  have hsum_ub : ∑ u : Fin n, ((outN (chAdj G n) u).card + (inN (chAdj G n) u).card) ≤ n * (n - 1) := by
    calc ∑ u : Fin n, ((outN (chAdj G n) u).card + (inN (chAdj G n) u).card)
        ≤ ∑ _u : Fin n, (n - 1) := Finset.sum_le_sum fun u _ => hdeg_le u
      _ = n * (n - 1) := by simp
  rw [Finset.sum_add_distrib, hsum_eq] at hsum_ub
  have h2nr : n * (2 * r) ≤ n * (n - 1) := by linarith
  have hle_sub : 2 * r ≤ n - 1 := Nat.le_of_mul_le_mul_left h2nr hn
  omega

/-! ### Part 2: Quadratic Form `mSubMatForm`, Fractional Box `MSubFracCopos`, & Literal `CH` Bridge -/

/-- The exact simplified `M_q^{sub}` quadratic form for an arbitrary real matrix `A : V → V → ℝ`. -/
def mSubMatForm {V : Type*} [Fintype V] (A : V → V → ℝ) (q : ℕ) (x : V → ℝ) : ℝ :=
  (q : ℝ) ^ 2 * ((∑ u : V, (matVec A x u) ^ 2) -
    (∑ u : V, matVec A x u) ^ 2 / ((Fintype.card V : ℝ) - 1)) +
  ((∑ u : V, x u) ^ 2 - ∑ u : V, (x u) ^ 2)

/-- Box of real matrices `0 ≤ A ≤ adjMat adj` supported on `adj`. -/
def matBox {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj] : Set (Fin m → Fin m → ℝ) :=
  {A | ∀ u v, 0 ≤ A u v ∧ A u v ≤ adjMat adj u v}

lemma matBox_compact {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj] :
    IsCompact (matBox adj) := by
  have hEq : matBox adj =
      Set.univ.pi (fun u : Fin m => Set.univ.pi (fun v : Fin m => Set.Icc (0 : ℝ) (adjMat adj u v))) := by
    ext A; constructor
    · intro h u _ v _; exact h u v
    · intro h u v; exact h u (Set.mem_univ u) v (Set.mem_univ v)
  rw [hEq]
  exact isCompact_univ_pi fun u => isCompact_univ_pi fun v => isCompact_Icc

lemma adjMat_mem_matBox {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj] :
    adjMat adj ∈ matBox adj :=
  fun u v => ⟨by dsimp [adjMat]; split_ifs <;> norm_num, le_refl _⟩

lemma transpose_mem_matBox_rev {m : ℕ} {adj : Fin m → Fin m → Prop} [DecidableRel adj]
    {A : Fin m → Fin m → ℝ} (hA : A ∈ matBox adj) :
    (fun u v => A v u) ∈ matBox (revAdj adj) :=
  fun u v => hA v u

/-- `MSubFracCopos q m`: every fractional matrix `0 ≤ A ≤ adjMat adj` on a `q`-free digraph on
`Fin m` satisfies `0 ≤ mSubMatForm A q x` on `Δ_m`. -/
def MSubFracCopos (q m : ℕ) : Prop :=
  ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj],
    IsQFree adj q → ∀ A ∈ matBox adj, ∀ x ∈ simplex m, 0 ≤ mSubMatForm A q x

lemma mSubFracCopos_transport {q m : ℕ} (h : MSubFracCopos q m)
    {V : Type*} [Fintype V] (hcard : Fintype.card V = m)
    (adj : V → V → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (A : V → V → ℝ) (hA : ∀ u v, 0 ≤ A u v ∧ A u v ≤ adjMat adj u v)
    (x : V → ℝ) (hx0 : ∀ u, 0 ≤ x u) (hx1 : ∑ u : V, x u = 1) :
    0 ≤ mSubMatForm A q x := by
  let e : V ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let adjF : Fin m → Fin m → Prop := fun u v => adj (e.symm u) (e.symm v)
  let AF : Fin m → Fin m → ℝ := fun u v => A (e.symm u) (e.symm v)
  let xF : Fin m → ℝ := fun u => x (e.symm u)
  have hfreeF : IsQFree adjF q := isQFree_transport e hfree
  have hAF : AF ∈ matBox adjF := fun u v => hA (e.symm u) (e.symm v)
  have hxF : xF ∈ simplex m := ⟨fun u => hx0 (e.symm u), by
    dsimp [xF]; rw [Fintype.sum_equiv e.symm _ x (fun _ => rfl)]; exact hx1⟩
  have hnn := h adjF hfreeF AF hAF xF hxF
  have hmv : ∀ u : Fin m, matVec AF xF u = matVec A x (e.symm u) := fun u => by
    dsimp [matVec, AF, xF]; exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have heq : mSubMatForm AF q xF = mSubMatForm A q x := by
    dsimp [mSubMatForm]; rw [Fintype.card_fin, hcard]; simp_rw [hmv]
    congr 1
    · congr 1
      · congr 1
        · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
        · congr 1; congr 1; exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    · congr 1
      · congr 1; exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  linarith

/-- **Direct 25-Line Bridge (`MSubFracCopos ∀ q ≥ 3, m ≥ 2 ⟹ CH.CaccettaHaggkvistConjecture`):** -/
theorem full_ch_of_mSubFracCopos
    (hFrac : ∀ q m : ℕ, 3 ≤ q → 2 ≤ m → MSubFracCopos q m) :
    CH.CaccettaHaggkvistConjecture := by
  intro n r G hn hr hloop hmin
  by_cases hle2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle2
  · by_contra hno
    set q : ℕ := CH.ceilDiv n r
    have hq3 : 3 ≤ q := by
      dsimp [q, CH.ceilDiv]; exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
    have hnq : n ≤ q * r := by
      dsimp [q, CH.ceilDiv]
      have hdiv := Nat.div_add_mod (n + r - 1) r
      rw [mul_comm] at hdiv
      have hmod := Nat.mod_lt (n + r - 1) hr
      omega
    have hn2 : 2 ≤ n := by omega
    have hfree : IsQFree (chAdj G n) q := ch_noCycle_to_isQFree hloop hno
    -- Trim each vertex's out-neighborhood to exact cardinality `r`:
    have hex_sub : ∀ u : Fin n, ∃ S : Finset (Fin n), S ⊆ outN (chAdj G n) u ∧ S.card = r :=
      fun u => Finset.exists_subset_card_eq (ch_minOutdeg_to_finset_card hmin u)
    choose S hS_sub hS_card using hex_sub
    let adj' : Fin n → Fin n → Prop := fun u v => v ∈ S u
    have hfree' : IsQFree adj' q :=
      isQFree_mono (fun u v huv => mem_outN.mp (hS_sub u huv)) hfree
    let w : Fin n → ℝ := fun _ => 1 / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
    have hw : w ∈ simplex n := ⟨fun _ => div_nonneg zero_le_one hn_pos.le, by
      dsimp [w]; simp [hn_ne]⟩
    have hnn := hFrac q n hq3 hn2 adj' hfree' (adjMat adj') (adjMat_mem_matBox adj') w hw
    have hmv : ∀ u : Fin n, matVec (adjMat adj') w u = (r : ℝ) / (n : ℝ) := by
      intro u
      dsimp [matVec, adjMat, adj', w]
      rw [← Finset.sum_mul, Finset.sum_boole]
      have hfilt : Finset.univ.filter (fun v : Fin n => v ∈ S u) = S u := by ext v; simp
      rw [hfilt, hS_card u]; ring
    have heval : mSubMatForm (adjMat adj') q w =
        (((n : ℝ) - 1) ^ 2 - ((q : ℝ) * (r : ℝ)) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      dsimp [mSubMatForm]
      rw [Fintype.card_fin]
      simp_rw [hmv, w]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne, hn1_ne]
      ring
    rw [heval] at hnn
    have hnum : 0 ≤ ((n : ℝ) - 1) ^ 2 - ((q : ℝ) * (r : ℝ)) ^ 2 := by
      have hden := mul_pos hn_pos hn1_pos
      exact (div_nonneg_iff.mp hnn).resolve_right (fun h => by linarith) |>.1
    have hqr_le : (q : ℝ) * (r : ℝ) ≤ (n : ℝ) - 1 := by
      have hqr_nn : 0 ≤ (q : ℝ) * (r : ℝ) := by positivity
      nlinarith
    have hqr_nat : q * r + 1 ≤ n := by
      have : ((q * r : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-! ### Part 3: Core Real-Matrix Structural Lemmas (`m ≤ q`, Titu Drop, Row Shift, Dual, Invertibility, `K^{rev} ⪰ 0`, Deletions, Turán) -/

/-- Any matrix with a zero row has `mSubMatForm A q x ≥ 0` for all `x ≥ 0`. -/
lemma mSubMatForm_nonneg_of_zero_row {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (q : ℕ) (hm2 : 2 ≤ Fintype.card V)
    (z : V) (hz : ∀ u : V, A z u = 0) {x : V → ℝ} (hx0 : ∀ u, 0 ≤ x u) :
    0 ≤ mSubMatForm A q x := by
  have hm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm2
    linarith
  have hyz : matVec A x z = 0 := Finset.sum_eq_zero fun u _ => by rw [hz u, zero_mul]
  let S : Finset V := Finset.univ.erase z
  have hS_card : (S.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have h1 : S.card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    rw [h1, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hY_eq : ∑ u : V, matVec A x u = ∑ u ∈ S, matVec A x u := by
    have hsp := Finset.add_sum_erase Finset.univ (fun u => matVec A x u) (Finset.mem_univ z)
    linarith
  have hY2_eq : ∑ u : V, (matVec A x u) ^ 2 = ∑ u ∈ S, (matVec A x u) ^ 2 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun u => (matVec A x u) ^ 2) (Finset.mem_univ z)
    have h0 : (matVec A x z) ^ 2 = 0 := by rw [hyz]; ring
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : V => (1 : ℝ)) (fun u => matVec A x u)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card] at hcs
  have hqterm : 0 ≤ (∑ u : V, (matVec A x u) ^ 2) -
      (∑ u : V, matVec A x u) ^ 2 / ((Fintype.card V : ℝ) - 1) := by
    rw [hY_eq, hY2_eq, sub_nonneg, div_le_iff₀ hm1_pos]; linarith
  have hxterm : 0 ≤ (∑ u : V, x u) ^ 2 - ∑ u : V, (x u) ^ 2 := by
    have hsq : (∑ u : V, x u) ^ 2 = (∑ u : V, (x u) ^ 2) +
        ∑ u : V, ∑ v ∈ Finset.univ.erase u, x u * x v := by
      rw [sq, Finset.sum_mul]
      have h1 : ∀ u : V, x u * ∑ v : V, x v = (x u) ^ 2 + ∑ v ∈ Finset.univ.erase u, x u * x v := by
        intro u; rw [Finset.mul_sum]
        have hsp := Finset.add_sum_erase Finset.univ (fun v : V => x u * x v) (Finset.mem_univ u)
        linarith [sq (x u)]
      simp_rw [h1, Finset.sum_add_distrib]
    have hnn : 0 ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u, x u * x v :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hx0 u) (hx0 v)
    linarith
  dsimp [mSubMatForm]
  exact add_nonneg (mul_nonneg (sq_nonneg _) hqterm) hxterm

private theorem exists_sink_of_isQFree {m q : ℕ} (hm : 0 < m) (hmq : m ≤ q)
    {adj : Fin m → Fin m → Prop} (hfree : IsQFree adj q) : ∃ z, ∀ u, ¬ adj z u := by
  by_contra hno; push Not at hno
  choose f hf using hno
  let seq : ℕ → Fin m := fun k => Nat.iterate f k ⟨0, by omega⟩
  have hstep : ∀ k, adj (seq k) (seq (k + 1)) := fun k => by
    dsimp [seq]
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hf _
  have hwalk : ∀ a b, a ≤ b → hasWalk adj (b - a) (seq a) (seq b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => rfl
    | succ d ih =>
        have hconcat : ∀ (k : ℕ) (u v w : Fin m), hasWalk adj k u v → adj v w → hasWalk adj (k + 1) u w := by
          intro k; induction k with
          | zero => intro u v w huv hvw; subst huv; exact ⟨w, hvw, rfl⟩
          | succ k ihk => intro u v w ⟨c, huc, hcv⟩ hvw; exact ⟨c, huc, ihk c v w hcv hvw⟩
        exact hconcat d (seq a) (seq (a + d)) (seq (a + d + 1)) (ih (Nat.le_add_right a d)) (hstep (a + d))
  have hcard_lt : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m + 1) => seq k.1) hcard_lt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have hw := hwalk i.1 j.1 (le_of_lt hlt); rw [heq] at hw
    exact hfree (j.1 - i.1) (by omega) (by omega) (seq j.1) hw
  · have hw := hwalk j.1 i.1 (le_of_lt hlt); rw [← heq] at hw
    exact hfree (i.1 - j.1) (by omega) (by omega) (seq i.1) hw

/-- Base case `2 ≤ m ≤ q`: every `q`-free digraph on `m ≤ q` vertices has a sink. -/
theorem mSubFracCopos_base_le_q {q m : ℕ} (hm2 : 2 ≤ m) (hmq : m ≤ q) : MSubFracCopos q m := by
  intro adj _ hfree A hA x hx
  obtain ⟨z, hz⟩ := exists_sink_of_isQFree (by omega) hmq hfree
  have hrow0 : ∀ u : Fin m, A z u = 0 := fun u => by
    have h1 := hA z u
    have h0 : adjMat adj z u = 0 := by simp [adjMat, hz u]
    linarith
  exact mSubMatForm_nonneg_of_zero_row A q (by rw [Fintype.card_fin]; exact hm2) z hrow0 hx.1

/-- Real-matrix principal-submatrix Titu drop (`x v = 0 → drop to m - 1`). -/
theorem mSubMatForm_zero_coord_titu {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (q : ℕ) (hm3 : 3 ≤ Fintype.card V)
    {x : V → ℝ} {v : V} (hxv : x v = 0) :
    mSubMatForm (fun (a b : {u : V // u ≠ v}) => A a.1 b.1) q (fun a => x a.1) ≤
      mSubMatForm A q x := by
  let S : Finset V := Finset.univ.erase v
  have hcard_coe : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
    have heq : Fintype.card {u : V // u ≠ v} = S.card := by simp [S]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm3
    linarith
  have hm2_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm3
    linarith
  have hm1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  have hm2_ne : (Fintype.card V : ℝ) - 2 ≠ 0 := ne_of_gt hm2_pos
  have hsum_sub : ∀ f : V → ℝ, ∑ a : {u : V // u ≠ v}, f a.1 = ∑ w ∈ S, f w := fun f =>
    Finset.sum_bij (fun a _ => a.1) (fun a _ => by simp [S, a.2])
      (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hmv_eq : ∀ a : {u : V // u ≠ v},
      matVec (fun c d : {u : V // u ≠ v} => A c.1 d.1) (fun c => x c.1) a = matVec A x a.1 := by
    intro a; dsimp [matVec]; rw [hsum_sub (fun w => A a.1 w * x w)]
    have hsp := Finset.add_sum_erase Finset.univ (fun w : V => A a.1 w * x w) (Finset.mem_univ v)
    simp only [hxv, mul_zero, zero_add] at hsp; exact hsp
  have hx_eq : ∑ a : {u : V // u ≠ v}, x a.1 = ∑ u : V, x u := by
    rw [hsum_sub x]
    have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v); linarith
  have hx2_eq : ∑ a : {u : V // u ≠ v}, (x a.1) ^ 2 = ∑ u : V, (x u) ^ 2 := by
    rw [hsum_sub (fun u => (x u) ^ 2)]
    have hsp := Finset.add_sum_erase Finset.univ (fun u => (x u) ^ 2) (Finset.mem_univ v)
    have h0 : (x v) ^ 2 = 0 := by rw [hxv]; ring
    linarith
  have hY_tot : ∑ u : V, matVec A x u = matVec A x v + ∑ w ∈ S, matVec A x w :=
    (Finset.add_sum_erase Finset.univ (fun u => matVec A x u) (Finset.mem_univ v)).symm
  have hY2_tot : ∑ u : V, (matVec A x u) ^ 2 = (matVec A x v) ^ 2 + ∑ w ∈ S, (matVec A x w) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun u => (matVec A x u) ^ 2) (Finset.mem_univ v)).symm
  have hcard_cast : ((Fintype.card {u : V // u ≠ v} : ℕ) : ℝ) - 1 = (Fintype.card V : ℝ) - 2 := by
    rw [hcard_coe, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]; ring
  have hdiff : mSubMatForm A q x -
      mSubMatForm (fun (a b : {u : V // u ≠ v}) => A a.1 b.1) q (fun a => x a.1) =
      (q : ℝ) ^ 2 *
        ((((Fintype.card V : ℝ) - 2) * matVec A x v - ∑ w ∈ S, matVec A x w) ^ 2 /
          (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2))) := by
    dsimp [mSubMatForm]
    simp_rw [hmv_eq, hsum_sub (fun w => (matVec A x w) ^ 2), hsum_sub (fun w => matVec A x w)]
    rw [hx_eq, hx2_eq, hcard_cast, hY_tot, hY2_tot]
    field_simp [hm1_ne, hm2_ne]; ring
  have hsq_nn : 0 ≤ (q : ℝ) ^ 2 *
      ((((Fintype.card V : ℝ) - 2) * matVec A x v - ∑ w ∈ S, matVec A x w) ^ 2 /
        (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2))) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (mul_pos hm1_pos hm2_pos).le)
  linarith

/-- Exact single-row shift identity for `mSubMatForm`. -/
lemma mSubMatForm_single_row_shift {m : ℕ} (hm2 : 2 ≤ m)
    (A A' : Fin m → Fin m → ℝ) (q : ℕ) (x : Fin m → ℝ) (v : Fin m)
    (δ G gv : ℝ)
    (hG : G = (q : ℝ) / ((m : ℝ) - 1) * ∑ u : Fin m, matVec A x u)
    (hgv : gv = G - (q : ℝ) * matVec A x v)
    (hother : ∀ u : Fin m, u ≠ v → matVec A' x u = matVec A x u)
    (hrow : matVec A' x v = matVec A x v + δ) :
    mSubMatForm A' q x - mSubMatForm A q x =
      -2 * (q : ℝ) * δ * gv +
        (q : ℝ) ^ 2 * δ ^ 2 * (((m : ℝ) - 2) / ((m : ℝ) - 1)) := by
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hY : ∑ u : Fin m, matVec A' x u = (∑ u : Fin m, matVec A x u) + δ := by
    have hsp1 := Finset.add_sum_erase Finset.univ (fun u => matVec A' x u) (Finset.mem_univ v)
    have hsp2 := Finset.add_sum_erase Finset.univ (fun u => matVec A x u) (Finset.mem_univ v)
    have heq : ∑ u ∈ Finset.univ.erase v, matVec A' x u = ∑ u ∈ Finset.univ.erase v, matVec A x u :=
      Finset.sum_congr rfl fun u hu => hother u (Finset.mem_erase.mp hu).1
    linarith
  have hY2 : ∑ u : Fin m, (matVec A' x u) ^ 2 =
      (∑ u : Fin m, (matVec A x u) ^ 2) + 2 * δ * matVec A x v + δ ^ 2 := by
    have hsp1 := Finset.add_sum_erase Finset.univ (fun u => (matVec A' x u) ^ 2) (Finset.mem_univ v)
    have hsp2 := Finset.add_sum_erase Finset.univ (fun u => (matVec A x u) ^ 2) (Finset.mem_univ v)
    have heq : ∑ u ∈ Finset.univ.erase v, (matVec A' x u) ^ 2 =
        ∑ u ∈ Finset.univ.erase v, (matVec A x u) ^ 2 :=
      Finset.sum_congr rfl fun u hu => by rw [hother u (Finset.mem_erase.mp hu).1]
    have hsq : (matVec A' x v) ^ 2 = (matVec A x v) ^ 2 + 2 * δ * matVec A x v + δ ^ 2 := by
      rw [hrow]; ring
    linarith
  dsimp [mSubMatForm]; rw [Fintype.card_fin, hY, hY2, hgv, hG]
  field_simp [hm1_ne]; ring

/-- Exact transpose dual defect identity on `Aᵀ` at `g / G`. -/
lemma mSubMatForm_transpose_dual {m : ℕ} (hm2 : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (q : ℕ) (x g : Fin m → ℝ) (G μ : ℝ)
    (hx1 : ∑ u : Fin m, x u = 1)
    (hG_def : G = (q : ℝ) / ((m : ℝ) - 1) * ∑ u : Fin m, matVec A x u)
    (hG_ne : G ≠ 0)
    (hg_def : ∀ u : Fin m, g u = G - (q : ℝ) * matVec A x u)
    (hKKT : ∀ v : Fin m, (q : ℝ) * (∑ u : Fin m, A u v * g u) + x v = 1 - μ)
    (hμ : mSubMatForm A q x = μ) :
    G ^ 2 * ((m : ℝ) - 1) * mSubMatForm (fun u v => A v u) q (fun u => g u / G) =
      μ * ((m : ℝ) * (1 - μ) - 1) := by
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hqY : (q : ℝ) * ∑ u : Fin m, matVec A x u = ((m : ℝ) - 1) * G := by
    rw [hG_def]; field_simp [hm1_ne]
  have hg_sum : ∑ u : Fin m, g u = G := by
    simp_rw [hg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; linarith
  have hgnorm : ∑ u : Fin m, (g u) ^ 2 = G ^ 2 + μ - 1 + ∑ u : Fin m, (x u) ^ 2 := by
    have h1 : ∑ u : Fin m, (g u) ^ 2 =
        (m : ℝ) * G ^ 2 - 2 * G * ((q : ℝ) * ∑ u : Fin m, matVec A x u) +
        (q : ℝ) ^ 2 * ∑ u : Fin m, (matVec A x u) ^ 2 := by
      have ht : ∀ u, (g u) ^ 2 = G ^ 2 - (2 * G * (q : ℝ)) * matVec A x u +
          (q : ℝ) ^ 2 * (matVec A x u) ^ 2 := fun u => by rw [hg_def u]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hdiv : (q : ℝ) ^ 2 * ((∑ u : Fin m, matVec A x u) ^ 2 / ((m : ℝ) - 1)) = ((m : ℝ) - 1) * G ^ 2 := by
      rw [mul_div_assoc', ← mul_pow, hqY]; field_simp [hm1_ne]
    dsimp [mSubMatForm] at hμ; rw [Fintype.card_fin, hx1, one_pow] at hμ
    rw [hqY] at h1; linarith
  have hqATg : ∀ v : Fin m, (q : ℝ) * matVec (fun u w => A w u) g v = (1 - μ) - x v := fun v => by
    have hv := hKKT v; dsimp [matVec]; linarith
  have hsum_qATg : (q : ℝ) * ∑ v : Fin m, matVec (fun u w => A w u) g v = (m : ℝ) * (1 - μ) - 1 := by
    rw [Finset.mul_sum]; simp_rw [hqATg, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hx1]; ring
  have hsum_qATg2 : (q : ℝ) ^ 2 * ∑ v : Fin m, (matVec (fun u w => A w u) g v) ^ 2 =
      (m : ℝ) * (1 - μ) ^ 2 - 2 * (1 - μ) + ∑ v : Fin m, (x v) ^ 2 := by
    have ht : ∀ v, (q : ℝ) ^ 2 * (matVec (fun u w => A w u) g v) ^ 2 =
        (1 - μ) ^ 2 - 2 * (1 - μ) * x v + (x v) ^ 2 := fun v => by
      have hv := hqATg v
      calc (q : ℝ) ^ 2 * (matVec (fun u w => A w u) g v) ^ 2
          = ((q : ℝ) * matVec (fun u w => A w u) g v) ^ 2 := by ring
        _ = ((1 - μ) - x v) ^ 2 := by rw [hv]
        _ = (1 - μ) ^ 2 - 2 * (1 - μ) * x v + (x v) ^ 2 := by ring
    rw [Finset.mul_sum]; simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hx1]
    ring
  have hmv_div : ∀ v : Fin m, matVec (fun u w => A w u) (fun u => g u / G) v =
      matVec (fun u w => A w u) g v / G := fun v => by
    dsimp [matVec]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
  dsimp [mSubMatForm]; rw [Fintype.card_fin]; simp_rw [hmv_div]
  have hs1 : ∑ v : Fin m, (matVec (fun u w => A w u) g v / G) ^ 2 =
      (∑ v : Fin m, (matVec (fun u w => A w u) g v) ^ 2) / G ^ 2 := by simp_rw [div_pow, ← Finset.sum_div]
  have hs2 : ∑ v : Fin m, matVec (fun u w => A w u) g v / G =
      (∑ v : Fin m, matVec (fun u w => A w u) g v) / G := by rw [← Finset.sum_div]
  have hs3 : ∑ u : Fin m, g u / G = 1 := by rw [← Finset.sum_div, hg_sum, div_self hG_ne]
  have hs4 : ∑ u : Fin m, (g u / G) ^ 2 = (∑ u : Fin m, (g u) ^ 2) / G ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div]
  rw [hs1, hs2, hs3, hs4]
  have hdiv1 : G ^ 2 * ((m : ℝ) - 1) * ((q : ℝ) ^ 2 * ((∑ v : Fin m, (matVec (fun u w => A w u) g v) ^ 2) / G ^ 2 -
      ((∑ v : Fin m, matVec (fun u w => A w u) g v) / G) ^ 2 / ((m : ℝ) - 1)) +
      (1 ^ 2 - (∑ u : Fin m, (g u) ^ 2) / G ^ 2)) =
      ((m : ℝ) - 1) * ((q : ℝ) ^ 2 * ∑ v : Fin m, (matVec (fun u w => A w u) g v) ^ 2) -
      ((q : ℝ) * ∑ v : Fin m, matVec (fun u w => A w u) g v) ^ 2 +
      ((m : ℝ) - 1) * (G ^ 2 - ∑ u : Fin m, (g u) ^ 2) := by
    field_simp [hG_ne, hm1_ne]
  rw [hdiv1, hsum_qATg2, hsum_qATg, hgnorm]; ring

/-- Strict invertibility of `A`: `A v = 0 → v = 0`. -/
theorem mSubDual_A_injective {m : ℕ} (hm2 : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (q : ℕ) (x g : Fin m → ℝ) (μ : ℝ)
    (hx_pos : ∀ u : Fin m, 0 < x u) (hx1 : ∑ u : Fin m, x u = 1) (hneg : μ < 0)
    (hKKT : ∀ v : Fin m, (q : ℝ) * (∑ u : Fin m, A u v * g u) + x v = 1 - μ)
    (hPSD : ∀ z : Fin m → ℝ, 0 ≤ mSubMatForm A q z - μ * (∑ u : Fin m, z u) ^ 2) :
    ∀ v : Fin m → ℝ, (∀ u : Fin m, matVec A v u = 0) → v = 0 := by
  intro v hAv
  have hdot : ∑ w : Fin m, x w * v w = (1 - μ) * ∑ w : Fin m, v w := by
    have h1 : ∑ w : Fin m, ((q : ℝ) * (∑ u : Fin m, A u w * g u) + x w) * v w =
        (1 - μ) * ∑ w : Fin m, v w := by
      simp_rw [hKKT, ← Finset.mul_sum]
    have h2 : ∑ w : Fin m, (∑ u : Fin m, A u w * g u) * v w = 0 := by
      have hswap : ∑ w : Fin m, (∑ u : Fin m, A u w * g u) * v w =
          ∑ u : Fin m, g u * matVec A v u := by
        dsimp [matVec]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
      rw [hswap]; exact Finset.sum_eq_zero fun u _ => by rw [hAv u, mul_zero]
    have h3 : ∑ w : Fin m, ((q : ℝ) * (∑ u : Fin m, A u w * g u) + x w) * v w =
        (q : ℝ) * (∑ w : Fin m, (∑ u : Fin m, A u w * g u) * v w) + ∑ w : Fin m, x w * v w := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [h2, mul_zero, zero_add] at h3; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) x v
  have hpsd_v := hPSD v
  dsimp [mSubMatForm] at hpsd_v; simp_rw [hAv] at hpsd_v
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_div, sub_self, mul_zero, zero_add] at hpsd_v
  have hx_lt1 : ∑ w : Fin m, (x w) ^ 2 < 1 := by
    have hsq : (∑ u : Fin m, x u) ^ 2 = (∑ u : Fin m, (x u) ^ 2) +
        ∑ u : Fin m, ∑ w ∈ Finset.univ.erase u, x u * x w := by
      rw [sq, Finset.sum_mul]
      have h1 : ∀ u : Fin m, x u * ∑ w : Fin m, x w = (x u) ^ 2 + ∑ w ∈ Finset.univ.erase u, x u * x w := by
        intro u; rw [Finset.mul_sum]
        have hsp := Finset.add_sum_erase Finset.univ (fun w : Fin m => x u * x w) (Finset.mem_univ u)
        linarith [sq (x u)]
      simp_rw [h1, Finset.sum_add_distrib]
    have hpair_pos : 0 < ∑ u : Fin m, ∑ w ∈ Finset.univ.erase u, x u * x w := by
      have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
      have h1 : (⟨1, by omega⟩ : Fin m) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m) :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hle1 : x ⟨0, by omega⟩ * x ⟨1, by omega⟩ ≤
          ∑ w ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), x ⟨0, by omega⟩ * x w :=
        Finset.single_le_sum (f := fun w : Fin m => x ⟨0, by omega⟩ * x w)
          (fun w _ => mul_nonneg (hx_pos _).le (hx_pos _).le) h1
      have hle2 : (∑ w ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), x ⟨0, by omega⟩ * x w) ≤
          ∑ u : Fin m, ∑ w ∈ Finset.univ.erase u, x u * x w :=
        Finset.single_le_sum (f := fun u : Fin m => ∑ w ∈ Finset.univ.erase u, x u * x w)
          (fun u _ => Finset.sum_nonneg fun w _ => mul_nonneg (hx_pos _).le (hx_pos _).le) h0
      linarith [mul_pos (hx_pos ⟨0, by omega⟩) (hx_pos ⟨1, by omega⟩)]
    rw [hx1, one_pow] at hsq; linarith
  have hsum_v_sq_0 : (∑ w : Fin m, v w) ^ 2 = 0 := by
    have hchain : (1 - μ) ^ 2 * (∑ w : Fin m, v w) ^ 2 ≤
        (∑ w : Fin m, (x w) ^ 2) * ((1 - μ) * (∑ w : Fin m, v w) ^ 2) := by
      have h1 : ((1 - μ) * ∑ w : Fin m, v w) ^ 2 ≤ (∑ w : Fin m, (x w) ^ 2) * (∑ w : Fin m, (v w) ^ 2) := by
        rw [← hdot]; exact hcs
      have h2 : ∑ w : Fin m, (v w) ^ 2 ≤ (1 - μ) * (∑ w : Fin m, v w) ^ 2 := by linarith
      have hx2_nn : 0 ≤ ∑ w : Fin m, (x w) ^ 2 := Finset.sum_nonneg fun w _ => sq_nonneg (x w)
      have h3 := mul_le_mul_of_nonneg_left h2 hx2_nn
      linarith
    have hfac : (1 - μ) * (1 - μ - ∑ w : Fin m, (x w) ^ 2) * (∑ w : Fin m, v w) ^ 2 ≤ 0 := by linarith
    have hpos : 0 < (1 - μ) * (1 - μ - ∑ w : Fin m, (x w) ^ 2) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (∑ w : Fin m, v w)]
  have hv_norm_0 : ∑ w : Fin m, (v w) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun w _ => sq_nonneg (v w))
  funext w
  have hw2 : (v w) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (v u)).mp hv_norm_0 w (Finset.mem_univ w)
  exact sq_eq_zero_iff.mp hw2

/-- 7-line pure-SOS proof of global dual PSD `K^{rev} ⪰ 0`. -/
theorem mSubDual_Krev_PSD {m : ℕ} (hm2 : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (q : ℕ) (hq : 1 ≤ q) (x g : Fin m → ℝ) (G μ : ℝ)
    (hx_pos : ∀ u : Fin m, 0 < x u) (hx1 : ∑ u : Fin m, x u = 1) (hneg : μ < 0)
    (hG_def : G = (q : ℝ) / ((m : ℝ) - 1) * ∑ u : Fin m, matVec A x u)
    (hg_def : ∀ u : Fin m, g u = G - (q : ℝ) * matVec A x u)
    (hKKT : ∀ v : Fin m, (q : ℝ) * (∑ u : Fin m, A u v * g u) + x v = 1 - μ)
    (hμ : mSubMatForm A q x = μ)
    (hPSD : ∀ z : Fin m → ℝ, 0 ≤ mSubMatForm A q z - μ * (∑ u : Fin m, z u) ^ 2) :
    ∀ u : Fin m → ℝ,
      0 ≤ (q : ℝ) ^ 2 * (∑ w : Fin m, (matVec (fun i j => A j i) u w) ^ 2) -
          ((q : ℝ) ^ 2 * (1 - μ) / ((m : ℝ) * (1 - μ) - 1)) *
            (∑ w : Fin m, matVec (fun i j => A j i) u w) ^ 2 +
          ((∑ w : Fin m, u w) ^ 2 - ∑ w : Fin m, (u w) ^ 2) := by
  intro u
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  set α : ℝ := 1 - μ
  have hα_gt1 : 1 < α := by linarith
  have hmα_pos : 0 < (m : ℝ) * α - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  have hmα_ne : (m : ℝ) * α - 1 ≠ 0 := ne_of_gt hmα_pos
  have hsurj : Function.Surjective (matVec A) := by
    let f : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := matVec A
        map_add' := fun a b => funext fun i => by
          dsimp [matVec]; simp_rw [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a => funext fun i => by
          dsimp [matVec]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
    exact LinearMap.injective_iff_surjective.mp
      ((injective_iff_map_eq_zero f).mpr fun v hv =>
        mSubDual_A_injective hm2 A q x g μ hx_pos hx1 hneg hKKT hPSD v (fun i => congrFun hv i))
  let rhs : Fin m → ℝ := fun i => (u i - ∑ w : Fin m, u w) / (q : ℝ)
  obtain ⟨v, hv⟩ := hsurj rhs
  have hqAv : ∀ i : Fin m, (q : ℝ) * matVec A v i = u i - ∑ w : Fin m, u w := fun i => by
    have hi := congrFun hv i; dsimp [rhs] at hi; rw [hi]; field_simp [hq_ne]
  let z : Fin m → ℝ := fun w => (q : ℝ) * matVec (fun i j => A j i) u w
  set Z : ℝ := ∑ w : Fin m, z w
  set t : ℝ := -(∑ w : Fin m, v w) - Z / ((m : ℝ) * α - 1)
  let vt : Fin m → ℝ := fun w => v w + t * x w
  let d : Fin m → ℝ := fun w => vt w - (z w - (α / ((m : ℝ) * α - 1)) * Z)
  have hd_sq : 0 ≤ ∑ w : Fin m, (d w) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvt_sum : ∑ w : Fin m, vt w = -Z / ((m : ℝ) * α - 1) := by
    dsimp [vt]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx1]
    dsimp [t]; field_simp [hmα_ne]; ring
  have hd_exp : ∑ w : Fin m, (d w) ^ 2 =
      ((∑ w : Fin m, (vt w) ^ 2) - α * (∑ w : Fin m, vt w) ^ 2) -
      2 * (∑ w : Fin m, z w * vt w) +
      ((∑ w : Fin m, (z w) ^ 2) - (α / ((m : ℝ) * α - 1)) * Z ^ 2) := by
    have hpt : ∀ w : Fin m, (d w) ^ 2 =
        (vt w) ^ 2 - 2 * (z w * vt w) + (2 * (α / ((m : ℝ) * α - 1)) * Z) * vt w +
        (z w) ^ 2 - (2 * (α / ((m : ℝ) * α - 1)) * Z) * z w +
        ((α / ((m : ℝ) * α - 1)) * Z) ^ 2 := fun w => by dsimp [d]; ring
    have hs : ∑ w : Fin m, (d w) ^ 2 =
        (∑ w : Fin m, (vt w) ^ 2) - 2 * (∑ w : Fin m, z w * vt w) +
        (2 * (α / ((m : ℝ) * α - 1)) * Z) * (∑ w : Fin m, vt w) +
        (∑ w : Fin m, (z w) ^ 2) - (2 * (α / ((m : ℝ) * α - 1)) * Z) * (∑ w : Fin m, z w) +
        (m : ℝ) * ((α / ((m : ℝ) * α - 1)) * Z) ^ 2 := by
      calc ∑ w : Fin m, (d w) ^ 2
          = ∑ w : Fin m, (((vt w) ^ 2 - 2 * (z w * vt w) + (2 * (α / ((m : ℝ) * α - 1)) * Z) * vt w +
              (z w) ^ 2 - (2 * (α / ((m : ℝ) * α - 1)) * Z) * z w) +
              ((α / ((m : ℝ) * α - 1)) * Z) ^ 2) := Finset.sum_congr rfl fun w _ => hpt w
        _ = (∑ w : Fin m, ((vt w) ^ 2 - 2 * (z w * vt w) + (2 * (α / ((m : ℝ) * α - 1)) * Z) * vt w +
              (z w) ^ 2 - (2 * (α / ((m : ℝ) * α - 1)) * Z) * z w)) +
              (m : ℝ) * ((α / ((m : ℝ) * α - 1)) * Z) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ w : Fin m, (vt w) ^ 2) - 2 * (∑ w : Fin m, z w * vt w) +
              (2 * (α / ((m : ℝ) * α - 1)) * Z) * (∑ w : Fin m, vt w) +
              (∑ w : Fin m, (z w) ^ 2) - (2 * (α / ((m : ℝ) * α - 1)) * Z) * (∑ w : Fin m, z w) +
              (m : ℝ) * ((α / ((m : ℝ) * α - 1)) * Z) ^ 2 := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hscalar :
        (2 * (α / ((m : ℝ) * α - 1)) * Z) * (-Z / ((m : ℝ) * α - 1)) -
        (2 * (α / ((m : ℝ) * α - 1)) * Z) * Z +
        (m : ℝ) * ((α / ((m : ℝ) * α - 1)) * Z) ^ 2 =
        -α * (-Z / ((m : ℝ) * α - 1)) ^ 2 - (α / ((m : ℝ) * α - 1)) * Z ^ 2 := by
      field_simp [hmα_ne]; ring
    rw [hs, hvt_sum, show ∑ w : Fin m, z w = Z from rfl]
    linarith [hscalar]
  have hg_sum : ∑ w : Fin m, g w = G := by
    simp_rw [hg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hqY : (q : ℝ) * ∑ w : Fin m, matVec A x w = ((m : ℝ) - 1) * G := by
      rw [hG_def]; field_simp [hm1_ne]
    linarith
  have hqAvt : ∀ i : Fin m, (q : ℝ) * matVec A vt i =
      (u i - t * g i) - (∑ w : Fin m, (u w - t * g w)) := fun i => by
    have hmv : matVec A vt i = matVec A v i + t * matVec A x i := by
      dsimp [vt, matVec]; simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmv, mul_add, hqAv i]
    have hgi : (q : ℝ) * matVec A x i = G - g i := by linarith [hg_def i]
    have hsum_ug : ∑ w : Fin m, (u w - t * g w) = (∑ w : Fin m, u w) - t * G := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hg_sum]
    rw [hsum_ug]
    have hmul : (q : ℝ) * (t * matVec A x i) = t * ((q : ℝ) * matVec A x i) := by ring
    rw [hmul, hgi]; ring
  have hqAvt_sum : (q : ℝ) * ∑ i : Fin m, matVec A vt i =
      -((m : ℝ) - 1) * ∑ w : Fin m, (u w - t * g w) := by
    rw [Finset.mul_sum]; simp_rw [hqAvt, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hQ_vt : (q : ℝ) ^ 2 * ((∑ i : Fin m, (matVec A vt i) ^ 2) -
        (∑ i : Fin m, matVec A vt i) ^ 2 / ((m : ℝ) - 1)) =
      (∑ i : Fin m, (u i - t * g i) ^ 2) - (∑ w : Fin m, (u w - t * g w)) ^ 2 := by
    have hs1 : (q : ℝ) ^ 2 * ∑ i : Fin m, (matVec A vt i) ^ 2 =
        (∑ i : Fin m, (u i - t * g i) ^ 2) +
        ((m : ℝ) - 2) * (∑ w : Fin m, (u w - t * g w)) ^ 2 := by
      set S : ℝ := ∑ w : Fin m, (u w - t * g w)
      have ht : ∀ i, (q : ℝ) ^ 2 * (matVec A vt i) ^ 2 =
          (u i - t * g i) ^ 2 - 2 * S * (u i - t * g i) + S ^ 2 := fun i => by
        calc (q : ℝ) ^ 2 * (matVec A vt i) ^ 2
            = ((q : ℝ) * matVec A vt i) ^ 2 := by ring
          _ = ((u i - t * g i) - S) ^ 2 := by rw [hqAvt i]
          _ = (u i - t * g i) ^ 2 - 2 * S * (u i - t * g i) + S ^ 2 := by ring
      rw [Finset.mul_sum]; simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      change (∑ i, (u i - t * g i) ^ 2) - 2 * S * S + (m : ℝ) * S ^ 2 = _
      ring
    have hs2 : (q : ℝ) ^ 2 * ((∑ i : Fin m, matVec A vt i) ^ 2 / ((m : ℝ) - 1)) =
        ((m : ℝ) - 1) * (∑ w : Fin m, (u w - t * g w)) ^ 2 := by
      rw [mul_div_assoc', ← mul_pow, hqAvt_sum]; field_simp [hm1_ne]
    rw [mul_sub, hs1, hs2]; ring
  have hz_dot_vt : ∑ w : Fin m, z w * vt w =
      (∑ i : Fin m, u i * (u i - t * g i)) - (∑ i : Fin m, u i) * (∑ w : Fin m, (u w - t * g w)) := by
    have hswap : ∑ w : Fin m, z w * vt w = ∑ i : Fin m, u i * ((q : ℝ) * matVec A vt i) := by
      dsimp [z, matVec]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring
    rw [hswap]; simp_rw [hqAvt, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hpsd_vt := hPSD vt
  dsimp [mSubMatForm] at hpsd_vt; rw [Fintype.card_fin] at hpsd_vt
  have hQ_nonneg : (∑ w : Fin m, (vt w) ^ 2) - α * (∑ w : Fin m, vt w) ^ 2 ≤
      (∑ i : Fin m, (u i - t * g i) ^ 2) - (∑ w : Fin m, (u w - t * g w)) ^ 2 := by
    rw [← hQ_vt]; dsimp [α]; linarith
  have hgnorm_t : (∑ i : Fin m, (u i - t * g i) ^ 2) - (∑ w : Fin m, (u w - t * g w)) ^ 2 -
      2 * ((∑ i : Fin m, u i * (u i - t * g i)) - (∑ i : Fin m, u i) * (∑ w : Fin m, (u w - t * g w))) =
      ((∑ w : Fin m, u w) ^ 2 - ∑ w : Fin m, (u w) ^ 2) + t ^ 2 * ((∑ i : Fin m, (g i) ^ 2) - G ^ 2) := by
    have h1 : ∑ i : Fin m, (u i - t * g i) ^ 2 =
        (∑ i : Fin m, (u i) ^ 2) - 2 * t * (∑ i : Fin m, u i * g i) + t ^ 2 * (∑ i : Fin m, (g i) ^ 2) := by
      have ht : ∀ i, (u i - t * g i) ^ 2 = (u i) ^ 2 - (2 * t) * (u i * g i) + t ^ 2 * (g i) ^ 2 :=
        fun _ => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : Fin m, u i * (u i - t * g i) =
        (∑ i : Fin m, (u i) ^ 2) - t * (∑ i : Fin m, u i * g i) := by
      have ht : ∀ i, u i * (u i - t * g i) = (u i) ^ 2 - t * (u i * g i) := fun _ => by ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h3 : ∑ w : Fin m, (u w - t * g w) = (∑ w : Fin m, u w) - t * G := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hg_sum]
    rw [h1, h2, h3]; ring
  have hgnorm_le : ∑ i : Fin m, (g i) ^ 2 - G ^ 2 ≤ 0 := by
    have hgnorm : ∑ i : Fin m, (g i) ^ 2 = G ^ 2 + μ - 1 + ∑ i : Fin m, (x i) ^ 2 := by
      have h1 : ∑ i : Fin m, (g i) ^ 2 =
          (m : ℝ) * G ^ 2 - 2 * G * ((q : ℝ) * ∑ i : Fin m, matVec A x i) +
          (q : ℝ) ^ 2 * ∑ i : Fin m, (matVec A x i) ^ 2 := by
        have ht : ∀ i, (g i) ^ 2 = G ^ 2 - (2 * G * (q : ℝ)) * matVec A x i +
            (q : ℝ) ^ 2 * (matVec A x i) ^ 2 := fun i => by rw [hg_def i]; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
      have hqY : (q : ℝ) * ∑ i : Fin m, matVec A x i = ((m : ℝ) - 1) * G := by
        rw [hG_def]; field_simp [hm1_ne]
      have hdiv : (q : ℝ) ^ 2 * ((∑ i : Fin m, matVec A x i) ^ 2 / ((m : ℝ) - 1)) = ((m : ℝ) - 1) * G ^ 2 := by
        rw [mul_div_assoc', ← mul_pow, hqY]; field_simp [hm1_ne]
      dsimp [mSubMatForm] at hμ; rw [Fintype.card_fin, hx1, one_pow] at hμ
      rw [hqY] at h1; linarith
    have hx_le1 : ∑ i : Fin m, (x i) ^ 2 ≤ 1 := by
      have hsq : (∑ i : Fin m, x i) ^ 2 = (∑ i : Fin m, (x i) ^ 2) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, x i * x j := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ i, x i * ∑ j, x j = (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * x j := fun i => by
          rw [Finset.mul_sum]
          have hsp := Finset.add_sum_erase Finset.univ (fun j : Fin m => x i * x j) (Finset.mem_univ i)
          linarith [sq (x i)]
        simp_rw [h1, Finset.sum_add_distrib]
      have hnn : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, x i * x j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hx_pos i).le (hx_pos j).le
      rw [hx1, one_pow] at hsq; linarith
    linarith
  have hz_sq_eq : ∑ w : Fin m, (z w) ^ 2 = (q : ℝ) ^ 2 * ∑ w : Fin m, (matVec (fun i j => A j i) u w) ^ 2 := by
    dsimp [z]; simp_rw [mul_pow, ← Finset.mul_sum]
  have hZ_eq : Z = (q : ℝ) * ∑ w : Fin m, matVec (fun i j => A j i) u w := by
    dsimp [Z, z]; rw [← Finset.mul_sum]
  have hcoeff_eq : (α / ((m : ℝ) * α - 1)) * Z ^ 2 =
      ((q : ℝ) ^ 2 * (1 - μ) / ((m : ℝ) * (1 - μ) - 1)) *
        (∑ w : Fin m, matVec (fun i j => A j i) u w) ^ 2 := by
    rw [hZ_eq]; dsimp [α]; ring
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hgnorm_le]

/-- Dual single-vertex deletion law (`hdel_rev_v`, unlocked by `g > 0`). -/
theorem mSubDual_del_rev_v {m : ℕ} (hm3 : 3 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (q : ℕ) (hq : 1 ≤ q)
    (hfree : IsQFree adj q) (hIH : MSubFracCopos q (m - 1))
    (x g : Fin m → ℝ) (G μ : ℝ)
    (hx1 : ∑ u : Fin m, x u = 1)
    (hG_def : G = (q : ℝ) / ((m : ℝ) - 1) * ∑ u : Fin m, matVec (adjMat adj) x u)
    (hg_def : ∀ u : Fin m, g u = G - (q : ℝ) * matVec (adjMat adj) x u)
    (hg_pos : ∀ u : Fin m, 0 < g u)
    (hKKT : ∀ v : Fin m, (q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u) + x v = 1 - μ)
    (hμ : mSubMatForm (adjMat adj) q x = μ) :
    ∀ v : Fin m,
      0 ≤ μ * (1 - μ) + (q : ℝ) ^ 2 * ((outN adj v).card : ℝ) * (g v) ^ 2 - (x v) ^ 2 -
          ((q : ℝ) * ((outN adj v).card : ℝ) * g v - x v + μ) ^ 2 / ((m : ℝ) - 2) := by
  intro v
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hm2_ne : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hg_sum : ∑ u : Fin m, g u = G := by
    simp_rw [hg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hqY : (q : ℝ) * ∑ u : Fin m, matVec (adjMat adj) x u = ((m : ℝ) - 1) * G := by
      rw [hG_def]; field_simp [hm1_ne]
    linarith
  let S : Finset (Fin m) := Finset.univ.erase v
  have hS_card : Fintype.card {u : Fin m // u ∈ S} = m - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [← Fintype.card_coe, hS_card]; omega)
  let W : ℝ := G - g v
  have hsum_S : ∑ u ∈ S, g u = W := by
    have hsp := Finset.add_sum_erase Finset.univ g (Finset.mem_univ v); linarith
  have hW_pos : 0 < W := by rw [← hsum_S]; exact Finset.sum_pos (fun u _ => hg_pos u) hS_ne
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  let adjS : {u : Fin m // u ∈ S} → {u : Fin m // u ∈ S} → Prop := fun a b => revAdj adj a.1 b.1
  let gS : {u : Fin m // u ∈ S} → ℝ := fun a => g a.1 / W
  have hIH_v : 0 ≤ mSubMatForm (adjMat adjS) q gS := by
    refine mSubFracCopos_transport hIH hS_card adjS
      (isQFree_subtype (isQFree_revAdj hfree) (fun u => u ∈ S)) (adjMat adjS)
      (fun a b => ⟨by dsimp [adjMat]; split_ifs <;> norm_num, le_refl _⟩)
      gS (fun a => div_nonneg (hg_pos a.1).le hW_pos.le) ?_
    dsimp [gS]; rw [← Finset.sum_div, Finset.sum_attach S g, hsum_S, div_self hW_ne]
  have hscaled : 0 ≤ mSubMatForm (adjMat adjS) q (fun a => g a.1) := by
    have hmv_sc : ∀ a, matVec (adjMat adjS) gS a = matVec (adjMat adjS) (fun b => g b.1) a / W := by
      intro a; dsimp [matVec, gS]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hhom : W ^ 2 * mSubMatForm (adjMat adjS) q gS = mSubMatForm (adjMat adjS) q (fun a => g a.1) := by
      dsimp [mSubMatForm]; simp_rw [hmv_sc]
      have h1 : ∑ a : {u : Fin m // u ∈ S}, (matVec (adjMat adjS) (fun b => g b.1) a / W) ^ 2 =
          (∑ a : {u : Fin m // u ∈ S}, (matVec (adjMat adjS) (fun b => g b.1) a) ^ 2) / W ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
      have h2 : ∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => g b.1) a / W =
          (∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => g b.1) a) / W := by
        rw [← Finset.sum_div]
      have h3 : ∑ a : {u : Fin m // u ∈ S}, gS a = (∑ a : {u : Fin m // u ∈ S}, g a.1) / W := by
        dsimp [gS]; rw [← Finset.sum_div]
      have h4 : ∑ a : {u : Fin m // u ∈ S}, (gS a) ^ 2 = (∑ a : {u : Fin m // u ∈ S}, (g a.1) ^ 2) / W ^ 2 := by
        dsimp [gS]; simp_rw [div_pow, ← Finset.sum_div]
      rw [← Finset.univ_eq_attach] at *
      rw [h1, h2, h3, h4]; field_simp [hW_ne]
    rw [← hhom]; exact mul_nonneg (sq_nonneg W) hIH_v
  have hloop : ¬ adj v v := fun h => hfree 1 (by omega) hq v ⟨v, h, rfl⟩
  let z : Fin m → ℝ := fun u => matVec (fun a b => adjMat adj b a) g u
  have hqz : ∀ u : Fin m, (q : ℝ) * z u = (1 - μ) - x u := fun u => by
    have hu := hKKT u; dsimp [z, matVec]; linarith
  have hmvS : ∀ a : {u : Fin m // u ∈ S},
      matVec (adjMat adjS) (fun b => g b.1) a = z a.1 - adjMat adj v a.1 * g v := by
    intro a; dsimp [matVec, adjS, revAdj, z]
    have hsp := Finset.add_sum_erase Finset.univ (fun w : Fin m => adjMat adj w a.1 * g w) (Finset.mem_univ v)
    change ∑ b : {u : Fin m // u ∈ S}, adjMat adj b.1 a.1 * g b.1 = _
    rw [Finset.sum_coe_sort S (fun w => adjMat adj w a.1 * g w)]; linarith
  have hout_sum : ∑ u : Fin m, adjMat adj v u = ((outN adj v).card : ℝ) := by
    dsimp [adjMat]; rw [Finset.sum_boole]
    have hset : Finset.univ.filter (fun u : Fin m => adj v u) = outN adj v := by ext u; simp [mem_outN]
    rw [hset]
  have hout_sumS : ∑ u ∈ S, adjMat adj v u = ((outN adj v).card : ℝ) := by
    have hsp := Finset.add_sum_erase Finset.univ (fun u : Fin m => adjMat adj v u) (Finset.mem_univ v)
    have h0 : adjMat adj v v = 0 := by simp [adjMat, hloop]
    linarith
  have hsum_qS : (q : ℝ) * ∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => g b.1) a =
      ((m : ℝ) - 2) * (1 - μ) - ((q : ℝ) * ((outN adj v).card : ℝ) * g v - x v + μ) := by
    simp_rw [hmvS]
    rw [Finset.sum_coe_sort S (fun u => z u - adjMat adj v u * g v),
      Finset.sum_sub_distrib, ← Finset.sum_mul, hout_sumS, mul_sub, Finset.mul_sum]
    simp_rw [hqz, Finset.sum_sub_distrib, Finset.sum_const, ← Fintype.card_coe, hS_card]
    have hS_x : ∑ u ∈ S, x u = 1 - x v := by
      have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v); linarith
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    simp only [nsmul_eq_mul, hcast, hS_x]; ring
  have hcross : ∑ u ∈ S, adjMat adj v u * ((q : ℝ) * z u) =
      (1 - μ) * ((outN adj v).card : ℝ) - matVec (adjMat adj) x v := by
    have hfull : ∑ u ∈ S, adjMat adj v u * ((q : ℝ) * z u) =
        ∑ u : Fin m, adjMat adj v u * ((q : ℝ) * z u) := by
      have hsp := Finset.add_sum_erase Finset.univ (fun u => adjMat adj v u * ((q : ℝ) * z u)) (Finset.mem_univ v)
      have h0 : adjMat adj v v * ((q : ℝ) * z v) = 0 := by simp [adjMat, hloop]
      linarith
    rw [hfull]; simp_rw [hqz, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hout_sum]
    dsimp [matVec]; ring
  have hsum_q2S : (q : ℝ) ^ 2 * ∑ a : {u : Fin m // u ∈ S}, (matVec (adjMat adjS) (fun b => g b.1) a) ^ 2 =
      ((m : ℝ) - 1) * (1 - μ) ^ 2 - 2 * (1 - μ) * (1 - x v) + (∑ u : Fin m, (x u) ^ 2) - (x v) ^ 2 -
      2 * (q : ℝ) * g v * ((1 - μ) * ((outN adj v).card : ℝ) - matVec (adjMat adj) x v) +
      (q : ℝ) ^ 2 * ((outN adj v).card : ℝ) * (g v) ^ 2 := by
    simp_rw [hmvS]
    rw [Finset.sum_coe_sort S (fun u => (z u - adjMat adj v u * g v) ^ 2)]
    have ht : ∀ u : Fin m, (q : ℝ) ^ 2 * (z u - adjMat adj v u * g v) ^ 2 =
        ((1 - μ) ^ 2 - (2 * (1 - μ)) * x u + (x u) ^ 2) -
        (2 * (q : ℝ) * g v) * (adjMat adj v u * ((q : ℝ) * z u)) +
        ((q : ℝ) ^ 2 * (g v) ^ 2) * adjMat adj v u := fun u => by
      have h1 : (q : ℝ) * (z u - adjMat adj v u * g v) = ((1 - μ) - x u) - (q : ℝ) * g v * adjMat adj v u := by
        linarith [hqz u]
      have hsq : adjMat adj v u ^ 2 = adjMat adj v u := by dsimp [adjMat]; split_ifs <;> norm_num
      calc (q : ℝ) ^ 2 * (z u - adjMat adj v u * g v) ^ 2
          = ((q : ℝ) * (z u - adjMat adj v u * g v)) ^ 2 := by ring
        _ = (((1 - μ) - x u) - (q : ℝ) * g v * adjMat adj v u) ^ 2 := by rw [h1]
        _ = ((1 - μ) ^ 2 - (2 * (1 - μ)) * x u + (x u) ^ 2) -
              (2 * (q : ℝ) * g v) * (adjMat adj v u * ((1 - μ) - x u)) +
              ((q : ℝ) ^ 2 * (g v) ^ 2) * adjMat adj v u ^ 2 := by ring
        _ = _ := by rw [hqz u, hsq]
    rw [Finset.mul_sum]; simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Fintype.card_coe,
      hS_card, nsmul_eq_mul, ← Finset.mul_sum, hcross, hout_sumS]
    have hS_x : ∑ u ∈ S, x u = 1 - x v := by
      have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v); linarith
    have hS_x2 : ∑ u ∈ S, (x u) ^ 2 = (∑ u : Fin m, (x u) ^ 2) - (x v) ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun u => (x u) ^ 2) (Finset.mem_univ v); linarith
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    simp only [hcast, hS_x, hS_x2]; ring
  have hgnorm : ∑ u : Fin m, (g u) ^ 2 = G ^ 2 + μ - 1 + ∑ u : Fin m, (x u) ^ 2 := by
    have h1 : ∑ u : Fin m, (g u) ^ 2 =
        (m : ℝ) * G ^ 2 - 2 * G * ((q : ℝ) * ∑ u : Fin m, matVec (adjMat adj) x u) +
        (q : ℝ) ^ 2 * ∑ u : Fin m, (matVec (adjMat adj) x u) ^ 2 := by
      have ht : ∀ u, (g u) ^ 2 = G ^ 2 - (2 * G * (q : ℝ)) * matVec (adjMat adj) x u +
          (q : ℝ) ^ 2 * (matVec (adjMat adj) x u) ^ 2 := fun u => by rw [hg_def u]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hqY : (q : ℝ) * ∑ u : Fin m, matVec (adjMat adj) x u = ((m : ℝ) - 1) * G := by
      rw [hG_def]; field_simp [hm1_ne]
    have hdiv : (q : ℝ) ^ 2 * ((∑ u : Fin m, matVec (adjMat adj) x u) ^ 2 / ((m : ℝ) - 1)) =
        ((m : ℝ) - 1) * G ^ 2 := by
      rw [mul_div_assoc', ← mul_pow, hqY]; field_simp [hm1_ne]
    dsimp [mSubMatForm] at hμ; rw [Fintype.card_fin, hx1, one_pow] at hμ
    rw [hqY] at h1; linarith
  have hsum_gS : ∑ a : {u : Fin m // u ∈ S}, g a.1 = G - g v := by
    rw [Finset.sum_coe_sort S g, hsum_S]
  have hsum_g2S : ∑ a : {u : Fin m // u ∈ S}, (g a.1) ^ 2 = (∑ u : Fin m, (g u) ^ 2) - (g v) ^ 2 := by
    rw [Finset.sum_coe_sort S (fun u => (g u) ^ 2)]
    have hsp := Finset.add_sum_erase Finset.univ (fun u => (g u) ^ 2) (Finset.mem_univ v); linarith
  have hcardS_cast : ((Fintype.card {u : Fin m // u ∈ S} : ℕ) : ℝ) - 1 = (m : ℝ) - 2 := by
    rw [hS_card, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  dsimp [mSubMatForm] at hscaled
  rw [← Finset.univ_eq_attach] at hscaled
  rw [hcardS_cast, hsum_gS, hsum_g2S, mul_sub] at hscaled
  have hdivS : (q : ℝ) ^ 2 * ((∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => g b.1) a) ^ 2 / ((m : ℝ) - 2)) =
      (((m : ℝ) - 2) * (1 - μ) - ((q : ℝ) * ((outN adj v).card : ℝ) * g v - x v + μ)) ^ 2 / ((m : ℝ) - 2) := by
    rw [mul_div_assoc', ← mul_pow, hsum_qS]
  rw [hsum_q2S, hdivS, hgnorm] at hscaled
  have hqyv : (q : ℝ) * matVec (adjMat adj) x v = G - g v := by linarith [hg_def v]
  have h2qgv : 2 * (q : ℝ) * g v * ((1 - μ) * ((outN adj v).card : ℝ) - matVec (adjMat adj) x v) =
      2 * (q : ℝ) * g v * (1 - μ) * ((outN adj v).card : ℝ) - 2 * g v * (G - g v) := by
    have : 2 * (q : ℝ) * g v * matVec (adjMat adj) x v = 2 * g v * ((q : ℝ) * matVec (adjMat adj) x v) := by ring
    rw [mul_sub, this, hqyv]; ring
  rw [h2qgv] at hscaled
  have hcancel :
      (((m : ℝ) - 1) * (1 - μ) ^ 2 - 2 * (1 - μ) * (1 - x v) + (∑ u : Fin m, (x u) ^ 2) - (x v) ^ 2 -
        (2 * (q : ℝ) * g v * (1 - μ) * ((outN adj v).card : ℝ) - 2 * g v * (G - g v)) +
        (q : ℝ) ^ 2 * ((outN adj v).card : ℝ) * (g v) ^ 2 -
        (((m : ℝ) - 2) * (1 - μ) - ((q : ℝ) * ((outN adj v).card : ℝ) * g v - x v + μ)) ^ 2 / ((m : ℝ) - 2)) +
      ((G - g v) ^ 2 - (G ^ 2 + μ - 1 + ∑ u : Fin m, (x u) ^ 2 - (g v) ^ 2)) =
      μ * (1 - μ) + (q : ℝ) ^ 2 * ((outN adj v).card : ℝ) * (g v) ^ 2 - (x v) ^ 2 -
        ((q : ℝ) * ((outN adj v).card : ℝ) * g v - x v + μ) ^ 2 / ((m : ℝ) - 2) := by
    field_simp [hm2_ne]; ring
  linarith

/-- Primal single-vertex deletion law (`hdel_v`). -/
theorem mSubDual_del_v {m : ℕ} (hm3 : 3 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (q : ℕ) (hq : 1 ≤ q)
    (hfree : IsQFree adj q) (hIH : MSubFracCopos q (m - 1))
    (x g : Fin m → ℝ) (G μ : ℝ)
    (hx_pos : ∀ u : Fin m, 0 < x u) (hx1 : ∑ u : Fin m, x u = 1)
    (hG_def : G = (q : ℝ) / ((m : ℝ) - 1) * ∑ u : Fin m, matVec (adjMat adj) x u)
    (hg_def : ∀ u : Fin m, g u = G - (q : ℝ) * matVec (adjMat adj) x u)
    (hKKT : ∀ v : Fin m, (q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u) + x v = 1 - μ)
    (hμ : mSubMatForm (adjMat adj) q x = μ) :
    ∀ v : Fin m,
      (-μ) * (1 - 2 * x v) ≤
        (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 - (g v) ^ 2 -
          (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v) ^ 2 / ((m : ℝ) - 2) := by
  intro v
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hm2_ne : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  let S : Finset (Fin m) := Finset.univ.erase v
  have hS_card : Fintype.card {u : Fin m // u ∈ S} = m - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [← Fintype.card_coe, hS_card]; omega)
  let W : ℝ := 1 - x v
  have hsum_S : ∑ u ∈ S, x u = W := by
    have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v); linarith
  have hW_pos : 0 < W := by rw [← hsum_S]; exact Finset.sum_pos (fun u _ => hx_pos u) hS_ne
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  let adjS : {u : Fin m // u ∈ S} → {u : Fin m // u ∈ S} → Prop := fun a b => adj a.1 b.1
  let xS : {u : Fin m // u ∈ S} → ℝ := fun a => x a.1 / W
  have hIH_v : 0 ≤ mSubMatForm (adjMat adjS) q xS := by
    refine mSubFracCopos_transport hIH hS_card adjS
      (isQFree_subtype hfree (fun u => u ∈ S)) (adjMat adjS)
      (fun a b => ⟨by dsimp [adjMat]; split_ifs <;> norm_num, le_refl _⟩)
      xS (fun a => div_nonneg (hx_pos a.1).le hW_pos.le) ?_
    dsimp [xS]; rw [← Finset.sum_div, Finset.sum_attach S x, hsum_S, div_self hW_ne]
  have hscaled : 0 ≤ mSubMatForm (adjMat adjS) q (fun a => x a.1) := by
    have hmv_sc : ∀ a, matVec (adjMat adjS) xS a = matVec (adjMat adjS) (fun b => x b.1) a / W := by
      intro a; dsimp [matVec, xS]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hhom : W ^ 2 * mSubMatForm (adjMat adjS) q xS = mSubMatForm (adjMat adjS) q (fun a => x a.1) := by
      dsimp [mSubMatForm]; simp_rw [hmv_sc]
      have h1 : ∑ a : {u : Fin m // u ∈ S}, (matVec (adjMat adjS) (fun b => x b.1) a / W) ^ 2 =
          (∑ a : {u : Fin m // u ∈ S}, (matVec (adjMat adjS) (fun b => x b.1) a) ^ 2) / W ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
      have h2 : ∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a / W =
          (∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a) / W := by
        rw [← Finset.sum_div]
      have h3 : ∑ a : {u : Fin m // u ∈ S}, xS a = (∑ a : {u : Fin m // u ∈ S}, x a.1) / W := by
        dsimp [xS]; rw [← Finset.sum_div]
      have h4 : ∑ a : {u : Fin m // u ∈ S}, (xS a) ^ 2 = (∑ a : {u : Fin m // u ∈ S}, (x a.1) ^ 2) / W ^ 2 := by
        dsimp [xS]; simp_rw [div_pow, ← Finset.sum_div]
      rw [← Finset.univ_eq_attach] at *
      rw [h1, h2, h3, h4]; field_simp [hW_ne]
    rw [← hhom]; exact mul_nonneg (sq_nonneg W) hIH_v
  let y : Fin m → ℝ := matVec (adjMat adj) x
  have hloop : ¬ adj v v := fun h => hfree 1 (by omega) hq v ⟨v, h, rfl⟩
  have hmvS : ∀ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a = y a.1 - adjMat adj a.1 v * x v := by
    intro a; dsimp [matVec, adjS, y]
    have hsp := Finset.add_sum_erase Finset.univ (fun w : Fin m => adjMat adj a.1 w * x w) (Finset.mem_univ v)
    change ∑ b : {u : Fin m // u ∈ S}, adjMat adj a.1 b.1 * x b.1 = _
    rw [Finset.sum_coe_sort S (fun w => adjMat adj a.1 w * x w)]; linarith
  have hin_sum : ∑ z : Fin m, adjMat adj z v = ((inN adj v).card : ℝ) := by
    dsimp [adjMat]; rw [Finset.sum_boole]
    have hset : Finset.univ.filter (fun z : Fin m => adj z v) = inN adj v := by ext z; simp [mem_inN]
    rw [hset]
  have hin_sumS : ∑ z ∈ S, adjMat adj z v = ((inN adj v).card : ℝ) := by
    have hsp := Finset.add_sum_erase Finset.univ (fun z : Fin m => adjMat adj z v) (Finset.mem_univ v)
    have h0 : adjMat adj v v = 0 := by simp [adjMat, hloop]
    linarith
  have hsum_yS : ∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a =
      (∑ z : Fin m, y z) - y v - ((inN adj v).card : ℝ) * x v := by
    simp_rw [hmvS]; rw [Finset.sum_coe_sort S (fun z => y z - adjMat adj z v * x v),
      Finset.sum_sub_distrib, ← Finset.sum_mul, hin_sumS]
    have hsp := Finset.add_sum_erase Finset.univ y (Finset.mem_univ v); linarith
  have hcross : (q : ℝ) ^ 2 * ∑ z ∈ S, adjMat adj z v * y z =
      (q : ℝ) * G * ((inN adj v).card : ℝ) - (1 - μ - x v) := by
    have hfull : ∑ z ∈ S, adjMat adj z v * y z = ∑ z : Fin m, adjMat adj z v * y z := by
      have hsp := Finset.add_sum_erase Finset.univ (fun z : Fin m => adjMat adj z v * y z) (Finset.mem_univ v)
      have h0 : adjMat adj v v * y v = 0 := by simp [adjMat, hloop]
      linarith
    rw [hfull]
    have h1 : (q : ℝ) * ∑ z : Fin m, adjMat adj z v * y z =
        G * ((inN adj v).card : ℝ) - ∑ z : Fin m, adjMat adj z v * g z := by
      have ht : ∀ z : Fin m, adjMat adj z v * g z = G * adjMat adj z v - (q : ℝ) * (adjMat adj z v * y z) :=
        fun z => by rw [hg_def z]; dsimp [y]; ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hin_sum]; ring
    have hmul := congrArg (fun a : ℝ => (q : ℝ) * a) h1
    linarith [hKKT v]
  have hsum_y2S : (q : ℝ) ^ 2 * ∑ a : {u : Fin m // u ∈ S}, (matVec (adjMat adjS) (fun b => x b.1) a) ^ 2 =
      (q : ℝ) ^ 2 * (∑ z : Fin m, (y z) ^ 2) - (G - g v) ^ 2 -
      2 * x v * ((q : ℝ) * G * ((inN adj v).card : ℝ) - (1 - μ - x v)) +
      (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 := by
    simp_rw [hmvS]; rw [Finset.sum_coe_sort S (fun z => (y z - adjMat adj z v * x v) ^ 2)]
    have ht : ∀ z : Fin m, (y z - adjMat adj z v * x v) ^ 2 =
        (y z) ^ 2 - (2 * x v) * (adjMat adj z v * y z) + (x v) ^ 2 * adjMat adj z v := by
      intro z; dsimp [adjMat]; split_ifs <;> ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hin_sumS]
    have hsp := Finset.add_sum_erase Finset.univ (fun z : Fin m => (y z) ^ 2) (Finset.mem_univ v)
    have hgv : (q : ℝ) * y v = G - g v := by linarith [hg_def v]
    have h1 : (q : ℝ) ^ 2 * ∑ z ∈ S, (y z) ^ 2 = (q : ℝ) ^ 2 * (∑ z : Fin m, (y z) ^ 2) - (G - g v) ^ 2 := by
      have hqyv2 : (q : ℝ) ^ 2 * (y v) ^ 2 = (G - g v) ^ 2 := by rw [← mul_pow, hgv]
      linarith [congrArg (fun a : ℝ => (q : ℝ) ^ 2 * a) hsp]
    have h2 : (q : ℝ) ^ 2 * (2 * x v * ∑ z ∈ S, adjMat adj z v * y z) =
        2 * x v * ((q : ℝ) ^ 2 * ∑ z ∈ S, adjMat adj z v * y z) := by ring
    rw [mul_add, mul_sub, h1, h2, hcross]; ring
  have hsum_xS : ∑ a : {u : Fin m // u ∈ S}, x a.1 = 1 - x v := by rw [Finset.sum_coe_sort S x, hsum_S]
  have hsum_x2S : ∑ a : {u : Fin m // u ∈ S}, (x a.1) ^ 2 = (∑ u : Fin m, (x u) ^ 2) - (x v) ^ 2 := by
    rw [Finset.sum_coe_sort S (fun u => (x u) ^ 2)]
    have hsp := Finset.add_sum_erase Finset.univ (fun u => (x u) ^ 2) (Finset.mem_univ v); linarith
  have hcardS_cast : ((Fintype.card {u : Fin m // u ∈ S} : ℕ) : ℝ) - 1 = (m : ℝ) - 2 := by
    rw [hS_card, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  have hqY_eq : (q : ℝ) * ∑ z : Fin m, y z = ((m : ℝ) - 1) * G := by
    dsimp [y]; rw [hG_def]; field_simp [hm1_ne]
  have hqy_sq : (q : ℝ) ^ 2 * ∑ z : Fin m, (y z) ^ 2 = μ + ((m : ℝ) - 1) * G ^ 2 - 1 + ∑ u : Fin m, (x u) ^ 2 := by
    have hdiv : (q : ℝ) ^ 2 * ((∑ z : Fin m, y z) ^ 2 / ((m : ℝ) - 1)) = ((m : ℝ) - 1) * G ^ 2 := by
      rw [mul_div_assoc', ← mul_pow, hqY_eq]; field_simp [hm1_ne]
    dsimp [mSubMatForm, y] at hμ hdiv ⊢; rw [Fintype.card_fin, hx1, one_pow] at hμ; linarith
  have hqYS : (q : ℝ) * ∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a =
      ((m : ℝ) - 2) * G + (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v) := by
    rw [hsum_yS]
    have hgv : (q : ℝ) * y v = G - g v := by linarith [hg_def v]
    linarith [hqY_eq]
  dsimp [mSubMatForm] at hscaled
  rw [← Finset.univ_eq_attach] at hscaled
  rw [hcardS_cast, hsum_xS, hsum_x2S, mul_sub] at hscaled
  have hdivS : (q : ℝ) ^ 2 * ((∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a) ^ 2 / ((m : ℝ) - 2)) =
      (((m : ℝ) - 2) * G + (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v)) ^ 2 / ((m : ℝ) - 2) := by
    rw [mul_div_assoc', ← mul_pow, hqYS]
  rw [hsum_y2S, hqy_sq, hdivS] at hscaled
  have hcancel :
      (μ + ((m : ℝ) - 1) * G ^ 2 - 1 + ∑ u : Fin m, (x u) ^ 2 - (G - g v) ^ 2 -
        2 * x v * ((q : ℝ) * G * ((inN adj v).card : ℝ) - (1 - μ - x v)) +
        (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 -
        (((m : ℝ) - 2) * G + (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v)) ^ 2 / ((m : ℝ) - 2)) +
        ((1 - x v) ^ 2 - (∑ u : Fin m, (x u) ^ 2 - (x v) ^ 2)) =
      μ * (1 - 2 * x v) + (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 - (g v) ^ 2 -
        (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v) ^ 2 / ((m : ℝ) - 2) := by
    field_simp [hm2_ne]; ring
  linarith

/-- Pure-SOS proof of strict Turán violation `1 - ‖x‖² < q xᵀ A x` whenever `mSubMatForm A q x < 0`. -/
theorem mSubDual_turan_violation {m : ℕ} (hm2 : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (hAnn : ∀ u v, 0 ≤ A u v) (q : ℕ)
    (x : Fin m → ℝ) (hx_pos : ∀ u, 0 < x u) (hx1 : ∑ u : Fin m, x u = 1)
    (hneg : mSubMatForm A q x < 0) :
    1 - ∑ u : Fin m, (x u) ^ 2 < (q : ℝ) * ∑ u : Fin m, x u * matVec A x u := by
  by_contra hle; push Not at hle
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  set α : ℝ := ∑ u : Fin m, (x u) ^ 2
  have h1mα_pos : 0 < 1 - α := by
    have hsq : (∑ u : Fin m, x u) ^ 2 = α + ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, x u * x v := by
      rw [sq, Finset.sum_mul]
      have h1 : ∀ u : Fin m, x u * ∑ v : Fin m, x v = (x u) ^ 2 + ∑ v ∈ Finset.univ.erase u, x u * x v := fun u => by
        rw [Finset.mul_sum]
        have hsp := Finset.add_sum_erase Finset.univ (fun v : Fin m => x u * x v) (Finset.mem_univ u)
        linarith [sq (x u)]
      simp_rw [h1, Finset.sum_add_distrib]; rfl
    have hpair_pos : 0 < ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, x u * x v := by
      have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
      have h1 : (⟨1, by omega⟩ : Fin m) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m) :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hle1 : x ⟨0, by omega⟩ * x ⟨1, by omega⟩ ≤
          ∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), x ⟨0, by omega⟩ * x v :=
        Finset.single_le_sum (f := fun v : Fin m => x ⟨0, by omega⟩ * x v)
          (fun v _ => mul_nonneg (hx_pos _).le (hx_pos _).le) h1
      have hle2 : (∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), x ⟨0, by omega⟩ * x v) ≤
          ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, x u * x v :=
        Finset.single_le_sum (f := fun u : Fin m => ∑ v ∈ Finset.univ.erase u, x u * x v)
          (fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hx_pos _).le (hx_pos _).le) h0
      linarith [mul_pos (hx_pos ⟨0, by omega⟩) (hx_pos ⟨1, by omega⟩)]
    rw [hx1, one_pow] at hsq; linarith
  have h1mα_ne : 1 - α ≠ 0 := ne_of_gt h1mα_pos
  set η : ℝ := 1 - α - (q : ℝ) * ∑ u : Fin m, x u * matVec A x u
  have hη_nn : 0 ≤ η := by linarith
  have hη_le : η ≤ 1 - α := by
    have hnn : 0 ≤ (q : ℝ) * ∑ u : Fin m, x u * matVec A x u :=
      mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx_pos u).le (Finset.sum_nonneg fun v _ => mul_nonneg (hAnn u v) (hx_pos v).le))
    linarith
  let e : Fin m → ℝ := fun u => 1 - (q : ℝ) * matVec A x u - x u
  set S : ℝ := ∑ u : Fin m, e u
  have hS_eq : S = ((m : ℝ) - 1) - (q : ℝ) * ∑ u : Fin m, matVec A x u := by
    dsimp [S, e]; simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hx1]; ring
  have hxe : ∑ u : Fin m, x u * e u = η := by
    have ht : ∀ u, x u * e u = x u - (q : ℝ) * (x u * matVec A x u) - (x u) ^ 2 := fun u => by
      dsimp [e]; ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hx1]
    dsimp [η, α]; ring
  have he2 : ∑ u : Fin m, (e u) ^ 2 = (q : ℝ) ^ 2 * (∑ u : Fin m, (matVec A x u) ^ 2) -
      2 * (q : ℝ) * (∑ u : Fin m, matVec A x u) + (m : ℝ) - α - 2 * η := by
    have ht : ∀ u, (e u) ^ 2 = 1 - (2 * (q : ℝ)) * matVec A x u + (q : ℝ) ^ 2 * (matVec A x u) ^ 2 -
        2 * x u + (2 * (q : ℝ)) * (x u * matVec A x u) + (x u) ^ 2 := fun u => by dsimp [e]; ring
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hx1]
    dsimp [η, α]; ring
  have hsq1_nn : 0 ≤ ∑ u : Fin m, (e u - (S / ((m : ℝ) - 1)) * (1 - x u)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq1_exp : ∑ u : Fin m, (e u - (S / ((m : ℝ) - 1)) * (1 - x u)) ^ 2 =
      (∑ u : Fin m, (e u) ^ 2) - 2 * (S / ((m : ℝ) - 1)) * (S - η) +
      (S / ((m : ℝ) - 1)) ^ 2 * ((m : ℝ) - 2 + α) := by
    have ht : ∀ u, (e u - (S / ((m : ℝ) - 1)) * (1 - x u)) ^ 2 =
        (e u) ^ 2 - (2 * (S / ((m : ℝ) - 1))) * (e u - x u * e u) +
        (S / ((m : ℝ) - 1)) ^ 2 * (1 - 2 * x u + (x u) ^ 2) := fun u => by ring
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hx1, hxe]
    change (∑ u, (e u) ^ 2) - 2 * (S / ((m : ℝ) - 1)) * (S - η) +
      (S / ((m : ℝ) - 1)) ^ 2 * ((m : ℝ) * 1 - 2 * 1 + α) = _
    ring
  have hsq2_nn : 0 ≤ (1 - α) * (S / ((m : ℝ) - 1) - η / (1 - α)) ^ 2 :=
    mul_nonneg h1mα_pos.le (sq_nonneg _)
  have hterm3_nn : 0 ≤ η * (2 * (1 - α) - η) / (1 - α) :=
    div_nonneg (mul_nonneg hη_nn (by linarith)) h1mα_pos.le
  have hSOS : mSubMatForm A q x =
      (∑ u : Fin m, (e u - (S / ((m : ℝ) - 1)) * (1 - x u)) ^ 2) +
      (1 - α) * (S / ((m : ℝ) - 1) - η / (1 - α)) ^ 2 +
      η * (2 * (1 - α) - η) / (1 - α) := by
    rw [hsq1_exp, he2]
    dsimp [mSubMatForm]; rw [Fintype.card_fin, hx1, one_pow]
    change (q : ℝ) ^ 2 * ((∑ u, (matVec A x u) ^ 2) - (∑ u, matVec A x u) ^ 2 / ((m : ℝ) - 1)) + (1 - α) = _
    rw [hS_eq]
    set Y : ℝ := ∑ u : Fin m, matVec A x u
    set Y2 : ℝ := ∑ u : Fin m, (matVec A x u) ^ 2
    field_simp [hm1_ne, h1mα_ne]; ring
  linarith

/-! ### Part 4: Minimum-Order Obstruction Extraction (`DirectCHObstruction q m`) -/

/-- **THE SINGLE DIRECT ALL-`q` LITERAL-`CH` OBSTRUCTION STRUCTURE:**
Refuting `DirectCHObstruction q m` for all `q, m` proves literal `CH.CaccettaHaggkvistConjecture`
for ALL `q ≥ 2` and ALL `r ≥ 1`! -/
structure DirectCHObstruction (q m : ℕ) where
  hq : 3 ≤ q
  hm : q < m
  adj : Fin m → Fin m → Prop
  decAdj : DecidableRel adj
  hfree : IsQFree adj q
  hIH_frac : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos q k
  x : Fin m → ℝ
  hx_pos : ∀ u : Fin m, 0 < x u
  hx1 : ∑ u : Fin m, x u = 1
  hmin : ∀ A ∈ matBox adj, ∀ x' ∈ simplex m, mSubMatForm (adjMat adj) q x ≤ mSubMatForm A q x'
  hneg : mSubMatForm (adjMat adj) q x < 0
  G : ℝ
  g : Fin m → ℝ
  hG_def : G = (q : ℝ) / ((m : ℝ) - 1) * ∑ u : Fin m, matVec (adjMat adj) x u
  hg_def : ∀ u : Fin m, g u = G - (q : ℝ) * matVec (adjMat adj) x u
  hg_pos : ∀ u : Fin m, 0 < g u
  hg_sum : ∑ u : Fin m, g u = G
  hG_sq_lb : 1 + ((m : ℝ) / ((m : ℝ) - 1)) * (-mSubMatForm (adjMat adj) q x) ≤ G ^ 2
  hG_gt_one : 1 < G
  hg_norm_lb : ∑ u : Fin m, (x u) ^ 2 + (-mSubMatForm (adjMat adj) q x) / ((m : ℝ) - 1) ≤
      ∑ u : Fin m, (g u) ^ 2
  hKKT : ∀ v : Fin m,
      (q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u) + x v = 1 - mSubMatForm (adjMat adj) q x
  hPSD : ∀ z : Fin m → ℝ,
      0 ≤ mSubMatForm (adjMat adj) q z - mSubMatForm (adjMat adj) q x * (∑ u : Fin m, z u) ^ 2
  hKrev_PSD : ∀ u : Fin m → ℝ,
      0 ≤ (q : ℝ) ^ 2 * (∑ w : Fin m, (matVec (fun i j => adjMat adj j i) u w) ^ 2) -
          ((q : ℝ) ^ 2 * (1 - mSubMatForm (adjMat adj) q x) /
            ((m : ℝ) * (1 - mSubMatForm (adjMat adj) q x) - 1)) *
            (∑ w : Fin m, matVec (fun i j => adjMat adj j i) u w) ^ 2 +
          ((∑ w : Fin m, u w) ^ 2 - ∑ w : Fin m, (u w) ^ 2)
  hA_inj : ∀ v : Fin m → ℝ, (∀ u : Fin m, matVec (adjMat adj) v u = 0) → v = 0
  hdel_v : ∀ v : Fin m,
      (-mSubMatForm (adjMat adj) q x) * (1 - 2 * x v) ≤
        (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 - (g v) ^ 2 -
        (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v) ^ 2 / ((m : ℝ) - 2)
  hdel_rev_v : ∀ v : Fin m,
      0 ≤ mSubMatForm (adjMat adj) q x * (1 - mSubMatForm (adjMat adj) q x) +
        (q : ℝ) ^ 2 * ((outN adj v).card : ℝ) * (g v) ^ 2 - (x v) ^ 2 -
        ((q : ℝ) * ((outN adj v).card : ℝ) * g v - x v + mSubMatForm (adjMat adj) q x) ^ 2 / ((m : ℝ) - 2)
  hno_in_twins : ∀ u v : Fin m, u ≠ v → inN adj u ≠ inN adj v
  hno_out_twins : ∀ u v : Fin m, u ≠ v → outN adj u ≠ outN adj v
  hturan : 1 - ∑ u : Fin m, (x u) ^ 2 < (q : ℝ) * ∑ u : Fin m, x u * matVec (adjMat adj) x u

private theorem mSubMatForm_tangent_expand {m q : ℕ} (hm2 : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (x z : Fin m → ℝ) (hx : x ∈ simplex m) (hz0 : ∑ u, z u = 0) :
    let G := (q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A x w
    let g := fun u => G - (q : ℝ) * matVec A x u
    ∀ t : ℝ, mSubMatForm A q (fun u => x u + t * z u) =
      mSubMatForm A q x - 2 * t * (∑ v, ((q : ℝ) * ∑ u, A u v * g u + x v) * z v) +
        t ^ 2 * mSubMatForm A q z := by
  let G := (q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A x w
  let g (u : Fin m) := G - (q : ℝ) * matVec A x u
  let μ := mSubMatForm A q x
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  change ∀ t : ℝ, mSubMatForm A q (fun u => x u + t * z u) =
    μ - 2 * t * (∑ v, ((q : ℝ) * ∑ u, A u v * g u + x v) * z v) + t ^ 2 * mSubMatForm A q z
  intro t
  have hmv_lin : ∀ u : Fin m, matVec A (fun w => x w + t * z w) u =
      matVec A x u + t * matVec A z u := fun u => by
    dsimp [matVec]; simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
  have hlin_simpl : (q : ℝ) ^ 2 * ((∑ u : Fin m, matVec A x u * matVec A z u) -
        (∑ u : Fin m, matVec A x u) * (∑ u : Fin m, matVec A z u) / ((m : ℝ) - 1)) -
      ∑ u : Fin m, x u * z u =
      -(∑ v : Fin m, ((q : ℝ) * ∑ u : Fin m, A u v * g u + x v) * z v) := by
    have hswap : ∑ v : Fin m, (∑ u : Fin m, A u v * g u) * z v =
        ∑ u : Fin m, g u * matVec A z u := by
      dsimp [matVec]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hg_exp : (q : ℝ) * ∑ u : Fin m, g u * matVec A z u =
        (q : ℝ) * G * (∑ u : Fin m, matVec A z u) -
        (q : ℝ) ^ 2 * ∑ u : Fin m, matVec A x u * matVec A z u := by
      have ht : ∀ u : Fin m, g u * matVec A z u =
          G * matVec A z u - (q : ℝ) * (matVec A x u * matVec A z u) := fun u => by dsimp [g]; ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have hdist : ∑ v : Fin m, ((q : ℝ) * ∑ u : Fin m, A u v * g u + x v) * z v =
        (q : ℝ) * (∑ v : Fin m, (∑ u : Fin m, A u v * g u) * z v) + ∑ v : Fin m, x v * z v := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hdist, hswap, hg_exp]; dsimp [G]
    set S1 : ℝ := ∑ u : Fin m, matVec A x u
    set S2 : ℝ := ∑ u : Fin m, matVec A z u
    set S3 : ℝ := ∑ u : Fin m, matVec A x u * matVec A z u
    set S4 : ℝ := ∑ u : Fin m, x u * z u
    field_simp [hm1_ne]; ring
  dsimp [μ, mSubMatForm]; rw [Fintype.card_fin]; simp_rw [hmv_lin]
  have hs1 : ∑ u : Fin m, (matVec A x u + t * matVec A z u) ^ 2 =
      (∑ u : Fin m, (matVec A x u) ^ 2) + 2 * t * (∑ u : Fin m, matVec A x u * matVec A z u) +
      t ^ 2 * (∑ u : Fin m, (matVec A z u) ^ 2) := by
    have ht : ∀ u, (matVec A x u + t * matVec A z u) ^ 2 =
        (matVec A x u) ^ 2 + (2 * t) * (matVec A x u * matVec A z u) +
        t ^ 2 * (matVec A z u) ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs2 : ∑ u : Fin m, (matVec A x u + t * matVec A z u) =
      (∑ u : Fin m, matVec A x u) + t * (∑ u : Fin m, matVec A z u) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hx_s : ∑ u : Fin m, (x u + t * z u) = 1 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hz0]; ring
  have hx2_s : ∑ u : Fin m, (x u + t * z u) ^ 2 =
      (∑ u : Fin m, (x u) ^ 2) + 2 * t * (∑ u : Fin m, x u * z u) + t ^ 2 * (∑ u : Fin m, (z u) ^ 2) := by
    have ht : ∀ u, (x u + t * z u) ^ 2 = (x u) ^ 2 + (2 * t) * (x u * z u) + t ^ 2 * (z u) ^ 2 :=
      fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs1, hs2, hx_s, hx2_s, hx.2, hz0]
  set Yx : ℝ := ∑ u : Fin m, matVec A x u
  set Yz : ℝ := ∑ u : Fin m, matVec A z u
  set Yx2 : ℝ := ∑ u : Fin m, (matVec A x u) ^ 2
  set Yz2 : ℝ := ∑ u : Fin m, (matVec A z u) ^ 2
  set Yxz : ℝ := ∑ u : Fin m, matVec A x u * matVec A z u
  set X2 : ℝ := ∑ u : Fin m, (x u) ^ 2
  set Z2 : ℝ := ∑ u : Fin m, (z u) ^ 2
  set XZ : ℝ := ∑ u : Fin m, x u * z u
  set Lval : ℝ := ∑ v : Fin m, ((q : ℝ) * ∑ u : Fin m, A u v * g u + x v) * z v
  have hL : (q : ℝ) ^ 2 * (Yxz - Yx * Yz / ((m : ℝ) - 1)) - XZ = -Lval := hlin_simpl
  have hmul := congrArg (fun a : ℝ => 2 * t * a) hL
  field_simp [hm1_ne] at hmul ⊢
  linarith

private lemma mSubMatForm_interior_kkt_psd {m q : ℕ} (hm2 : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (x : Fin m → ℝ) (hx : x ∈ simplex m) (hx_pos : ∀ u, 0 < x u)
    (hmin_x : ∀ x' ∈ simplex m, mSubMatForm A q x ≤ mSubMatForm A q x') :
    (∀ v, (q : ℝ) * ∑ u, A u v *
      (((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A x w) - (q : ℝ) * matVec A x u) +
      x v = 1 - mSubMatForm A q x) ∧
    (∀ z : Fin m → ℝ, 0 ≤ mSubMatForm A q z -
      mSubMatForm A q x * (∑ u : Fin m, z u) ^ 2) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  set μ : ℝ := mSubMatForm A q x
  set G : ℝ := (q : ℝ) / ((m : ℝ) - 1) * ∑ w : Fin m, matVec A x w
  let g : Fin m → ℝ := fun u => G - (q : ℝ) * matVec A x u
  have hz_laws : ∀ z : Fin m → ℝ, ∑ u : Fin m, z u = 0 →
      (∑ v : Fin m, ((q : ℝ) * ∑ u : Fin m, A u v * g u + x v) * z v = 0) ∧
      0 ≤ mSubMatForm A q z := by
    intro z hz0
    have hquad_exp (t : ℝ) : mSubMatForm A q (fun u => x u + t * z u) =
        μ - 2 * t * (∑ v, ((q : ℝ) * ∑ u, A u v * g u + x v) * z v) + t ^ 2 * mSubMatForm A q z :=
      mSubMatForm_tangent_expand hm2 A x z hx hz0 t
    obtain ⟨ε, hε_pos, hε_feas⟩ : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → (fun u => x u + t * z u) ∈ simplex m := by
      have hne_u : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      set M : ℝ := (Finset.univ.sup' hne_u fun u => |z u|) + 1
      set δ : ℝ := Finset.univ.inf' hne_u fun u => x u
      have hM_pos : 0 < M := by
        have : 0 ≤ Finset.univ.sup' hne_u fun u => |z u| :=
          le_trans (abs_nonneg _) (Finset.le_sup' (fun u => |z u|) (Finset.mem_univ ⟨0, by omega⟩))
        linarith
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_u).mpr fun u _ => hx_pos u
      refine ⟨δ / M, div_pos hδ_pos hM_pos, fun t ht => ⟨fun u => ?_, ?_⟩⟩
      · have hxu : δ ≤ x u := Finset.inf'_le (fun w => x w) (Finset.mem_univ u)
        have hzu : |z u| ≤ M := by
          have := Finset.le_sup' (fun w => |z w|) (Finset.mem_univ u); linarith
        have htz : -(t * z u) ≤ |t| * |z u| := by rw [← abs_mul]; exact neg_le_abs _
        have hprod : |t| * |z u| ≤ (δ / M) * M := mul_le_mul ht hzu (abs_nonneg _) (div_pos hδ_pos hM_pos).le
        rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at hprod; linarith
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hz0]; ring
    set L : ℝ := ∑ v : Fin m, ((q : ℝ) * ∑ u : Fin m, A u v * g u + x v) * z v
    set Q : ℝ := mSubMatForm A q z
    have hnonneg : ∀ t : ℝ, |t| ≤ ε → 0 ≤ -2 * t * L + t ^ 2 * Q := fun t ht => by
      have h1 := hmin_x (fun u => x u + t * z u) (hε_feas t ht)
      have h2 := hquad_exp t
      linarith
    have hL0 : L = 0 := by
      by_contra hneL
      let s : ℝ := if 0 < L then 1 else -1
      have hsL : 0 < s * L := by
        dsimp [s]; split_ifs with h
        · linarith
        · have : L < 0 := lt_of_le_of_ne (le_of_not_gt h) hneL; linarith
      set m₀ : ℝ := min ε (s * L / (|Q| + 1))
      let t₀ : ℝ := s * m₀
      have hpos_m : 0 < m₀ := lt_min hε_pos (div_pos hsL (by linarith [abs_nonneg Q]))
      have ht0_abs : |t₀| ≤ ε := by
        dsimp [t₀]; rw [abs_mul]
        have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
        rw [hs1, one_mul, abs_of_pos hpos_m]; exact min_le_left _ _
      have hm_le : m₀ ≤ s * L / (|Q| + 1) := min_le_right _ _
      have hQ_le : Q ≤ |Q| + 1 := by linarith [le_abs_self Q]
      have h1 := hnonneg t₀ ht0_abs
      have ht0_sq : t₀ ^ 2 = m₀ ^ 2 := by
        dsimp [t₀]; have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        rw [mul_pow, hs2, one_mul]
      have ht0_L : t₀ * L = m₀ * (s * L) := by dsimp [t₀]; ring
      have hstep : m₀ * (|Q| + 1) ≤ s * L := (le_div_iff₀ (by linarith [abs_nonneg Q])).mp hm_le
      have hsub : 0 ≤ -2 * (m₀ * (s * L)) + m₀ ^ 2 * Q := by
        have hrew : -2 * t₀ * L = -2 * (t₀ * L) := by ring
        rw [hrew, ht0_L, ht0_sq] at h1; exact h1
      have hQmul : m₀ ^ 2 * Q ≤ m₀ ^ 2 * (|Q| + 1) := mul_le_mul_of_nonneg_left hQ_le (sq_nonneg m₀)
      have hstep2 : m₀ ^ 2 * (|Q| + 1) ≤ m₀ * (s * L) := by
        have := mul_le_mul_of_nonneg_left hstep hpos_m.le; linarith
      nlinarith [mul_pos hpos_m hsL]
    have hQnn : 0 ≤ Q := by
      have h1 := hnonneg ε (by rw [abs_of_pos hε_pos])
      rw [hL0] at h1; nlinarith [sq_pos_of_pos hε_pos]
    exact ⟨hL0, hQnn⟩
  let c : Fin m → ℝ := fun v => (q : ℝ) * ∑ u : Fin m, A u v * g u + x v
  have hc_const : ∀ u v : Fin m, c u = c v := by
    intro u v
    let z : Fin m → ℝ := fun w => (if w = u then 1 else 0) - (if w = v then 1 else 0)
    have hz0 : ∑ w : Fin m, z w = 0 := by simp [z, Finset.sum_sub_distrib]
    have hL := (hz_laws z hz0).1
    have hexp : ∑ w : Fin m, c w * z w = c u - c v := by simp [z, mul_sub, Finset.sum_sub_distrib]
    dsimp [c] at hexp; linarith
  have hc_val : ∀ v : Fin m, c v = 1 - μ := by
    intro v
    have hdot : ∑ w : Fin m, c w * x w = c v := by
      simp_rw [hc_const _ v, ← Finset.mul_sum, hx.2, mul_one]
    have hg_sum : ∑ u : Fin m, g u = G := by
      simp_rw [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hqY : (q : ℝ) * ∑ u : Fin m, matVec A x u = ((m : ℝ) - 1) * G := by
        dsimp [G]; field_simp [hm1_ne]
      linarith
    have hgnorm : ∑ u : Fin m, (g u) ^ 2 = G ^ 2 + μ - 1 + ∑ u : Fin m, (x u) ^ 2 := by
      have h1 : ∑ u : Fin m, (g u) ^ 2 =
          (m : ℝ) * G ^ 2 - 2 * G * ((q : ℝ) * ∑ u : Fin m, matVec A x u) +
          (q : ℝ) ^ 2 * ∑ u : Fin m, (matVec A x u) ^ 2 := by
        have ht : ∀ u, (g u) ^ 2 = G ^ 2 - (2 * G * (q : ℝ)) * matVec A x u +
            (q : ℝ) ^ 2 * (matVec A x u) ^ 2 := fun _ => by dsimp [g]; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
      have hqY : (q : ℝ) * ∑ u : Fin m, matVec A x u = ((m : ℝ) - 1) * G := by
        dsimp [G]; field_simp [hm1_ne]
      have hμ_def : μ = (q : ℝ) ^ 2 * ((∑ u : Fin m, (matVec A x u) ^ 2) -
          (∑ u : Fin m, matVec A x u) ^ 2 / ((m : ℝ) - 1)) + (1 - ∑ u : Fin m, (x u) ^ 2) := by
        dsimp [μ, mSubMatForm]; rw [Fintype.card_fin, hx.2, one_pow]
      have hdiv : (q : ℝ) ^ 2 * ((∑ u : Fin m, matVec A x u) ^ 2 / ((m : ℝ) - 1)) = ((m : ℝ) - 1) * G ^ 2 := by
        rw [mul_div_assoc', ← mul_pow, hqY]; field_simp [hm1_ne]
      rw [hqY] at h1; linarith [h1, hμ_def, hdiv]
    have hswap : ∑ w : Fin m, (∑ u : Fin m, A u w * g u) * x w = ∑ u : Fin m, g u * matVec A x u := by
      dsimp [matVec]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
    have hqgx : (q : ℝ) * ∑ u : Fin m, g u * matVec A x u = G ^ 2 - ∑ u : Fin m, (g u) ^ 2 := by
      have ht : ∀ u, g u * ((q : ℝ) * matVec A x u) = G * g u - (g u) ^ 2 := fun u => by dsimp [g]; ring
      calc (q : ℝ) * ∑ u : Fin m, g u * matVec A x u
          = ∑ u : Fin m, g u * ((q : ℝ) * matVec A x u) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u : Fin m, (G * g u - (g u) ^ 2) := Finset.sum_congr rfl fun u _ => ht u
        _ = G ^ 2 - ∑ u : Fin m, (g u) ^ 2 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hg_sum]; ring
    have hcx : ∑ w : Fin m, c w * x w = (q : ℝ) * ∑ u : Fin m, g u * matVec A x u + ∑ w : Fin m, (x w) ^ 2 := by
      dsimp [c]; simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hswap, sq]
    linarith
  have hPSD : ∀ z : Fin m → ℝ, 0 ≤ mSubMatForm A q z - μ * (∑ u : Fin m, z u) ^ 2 := by
    intro z
    set s : ℝ := ∑ u : Fin m, z u
    let w : Fin m → ℝ := fun u => z u - s * x u
    have hw0 : ∑ u : Fin m, w u = 0 := by
      dsimp [w]; simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2]; ring
    have hdecomp : mSubMatForm A q z - μ * s ^ 2 = mSubMatForm A q w := by
      have hmv : ∀ u, matVec A z u = matVec A w u + s * matVec A x u := fun u => by
        dsimp [w, matVec]; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have : ∑ j : Fin m, A u j * (s * x j) = s * ∑ j : Fin m, A u j * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        linarith
      have hLw : (q : ℝ) ^ 2 * ((∑ u, matVec A x u * matVec A w u) -
          (∑ u, matVec A x u) * (∑ u, matVec A w u) / ((m : ℝ) - 1)) - ∑ u, x u * w u = 0 := by
        have hswap : ∑ v, (∑ u, A u v * g u) * w v = ∑ u, g u * matVec A w u := by
          dsimp [matVec]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hg_exp : (q : ℝ) * ∑ u, g u * matVec A w u =
            (q : ℝ) * G * (∑ u, matVec A w u) - (q : ℝ) ^ 2 * ∑ u, matVec A x u * matVec A w u := by
          have ht : ∀ u, g u * matVec A w u = G * matVec A w u - (q : ℝ) * (matVec A x u * matVec A w u) :=
            fun _ => by dsimp [g]; ring
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        have hL0 := (hz_laws w hw0).1
        have hdist : ∑ v, ((q : ℝ) * ∑ u, A u v * g u + x v) * w v =
            (q : ℝ) * (∑ v, (∑ u, A u v * g u) * w v) + ∑ v, x v * w v := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hdist, hswap, hg_exp] at hL0; dsimp [G] at hL0
        set S1 : ℝ := ∑ u : Fin m, matVec A x u
        set S2 : ℝ := ∑ u : Fin m, matVec A w u
        set S3 : ℝ := ∑ u : Fin m, matVec A x u * matVec A w u
        set S4 : ℝ := ∑ u : Fin m, x u * w u
        field_simp [hm1_ne] at hL0 ⊢; linarith
      have hz_eq : ∀ u, z u = w u + s * x u := fun u => by dsimp [w]; ring
      dsimp [μ, mSubMatForm]; rw [Fintype.card_fin]; simp_rw [hmv]
      have hs1 : ∑ u, (matVec A w u + s * matVec A x u) ^ 2 =
          (∑ u, (matVec A w u) ^ 2) + 2 * s * (∑ u, matVec A x u * matVec A w u) +
          s ^ 2 * (∑ u, (matVec A x u) ^ 2) := by
        have ht : ∀ u, (matVec A w u + s * matVec A x u) ^ 2 =
            (matVec A w u) ^ 2 + (2 * s) * (matVec A x u * matVec A w u) +
            s ^ 2 * (matVec A x u) ^ 2 := fun _ => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs2 : ∑ u, (matVec A w u + s * matVec A x u) =
          (∑ u, matVec A w u) + s * (∑ u, matVec A x u) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hz2 : ∑ u, (z u) ^ 2 = (∑ u, (w u) ^ 2) + 2 * s * (∑ u, x u * w u) + s ^ 2 * (∑ u, (x u) ^ 2) := by
        have ht : ∀ u, (z u) ^ 2 = (w u) ^ 2 + (2 * s) * (x u * w u) + s ^ 2 * (x u) ^ 2 :=
          fun u => by rw [hz_eq u]; ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs1, hs2, hz2, hx.2, hw0]
      set Yx : ℝ := ∑ u : Fin m, matVec A x u
      set Yw : ℝ := ∑ u : Fin m, matVec A w u
      set Yx2 : ℝ := ∑ u : Fin m, (matVec A x u) ^ 2
      set Yw2 : ℝ := ∑ u : Fin m, (matVec A w u) ^ 2
      set Yxw : ℝ := ∑ u : Fin m, matVec A x u * matVec A w u
      set X2 : ℝ := ∑ u : Fin m, (x u) ^ 2
      set W2 : ℝ := ∑ u : Fin m, (w u) ^ 2
      set XW : ℝ := ∑ u : Fin m, x u * w u
      have hmul := congrArg (fun a : ℝ => 2 * s * a) hLw
      field_simp [hm1_ne] at hmul ⊢; linarith
    rw [hdecomp]; exact (hz_laws w hw0).2
  exact ⟨hc_val, hPSD⟩

private lemma continuous_mSubMatForm {m : ℕ} (q : ℕ) :
    Continuous (fun p : (Fin m → Fin m → ℝ) × (Fin m → ℝ) => mSubMatForm p.1 q p.2) := by
  have hmv : ∀ u : Fin m, Continuous (fun p : (Fin m → Fin m → ℝ) × (Fin m → ℝ) => matVec p.1 p.2 u) :=
    fun u => continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp ((continuous_apply u).comp continuous_fst)).mul
        ((continuous_apply v).comp continuous_snd)
  have h1 : Continuous (fun p : (Fin m → Fin m → ℝ) × (Fin m → ℝ) => ∑ u : Fin m, (matVec p.1 p.2 u) ^ 2) :=
    continuous_finsetSum _ fun u _ => (hmv u).pow 2
  have h2 : Continuous (fun p : (Fin m → Fin m → ℝ) × (Fin m → ℝ) => ∑ u : Fin m, matVec p.1 p.2 u) :=
    continuous_finsetSum _ fun u _ => hmv u
  have h3 : Continuous (fun p : (Fin m → Fin m → ℝ) × (Fin m → ℝ) => ∑ u : Fin m, p.2 u) :=
    continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_snd
  have h4 : Continuous (fun p : (Fin m → Fin m → ℝ) × (Fin m → ℝ) => ∑ u : Fin m, (p.2 u) ^ 2) :=
    continuous_finsetSum _ fun u _ => ((continuous_apply u).comp continuous_snd).pow 2
  dsimp [mSubMatForm]
  exact (continuous_const.mul (h1.sub ((h2.pow 2).div_const _))).add ((h3.pow 2).sub h4)

private lemma box_minimizer_eq_adjMat {q m : ℕ} (hq : 3 ≤ q) (hm3 : 3 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (A : Fin m → Fin m → ℝ) (hA : A ∈ matBox adj)
    (x : Fin m → ℝ) (_hx : x ∈ simplex m) (hx_pos : ∀ u, 0 < x u)
    (hmin_A : ∀ A' ∈ matBox adj, mSubMatForm A q x ≤ mSubMatForm A' q x)
    (hg_pos : ∀ u : Fin m, 0 < ((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A x w) - (q : ℝ) * matVec A x u) :
    A = adjMat adj := by
  have hm2 : 2 ≤ m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set G : ℝ := (q : ℝ) / ((m : ℝ) - 1) * ∑ w : Fin m, matVec A x w
  let g : Fin m → ℝ := fun u => G - (q : ℝ) * matVec A x u
  funext u v
  by_cases huv : adj u v
  · have h1 : adjMat adj u v = 1 := by simp [adjMat, huv]
    rw [h1]; by_contra hne1
    have hlt1 : A u v < 1 := lt_of_le_of_ne (by linarith [(hA u v).2]) hne1
    let δ : ℝ := min (1 - A u v) (g u / ((q : ℝ) * x v))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (hg_pos u) (mul_pos hq_pos (hx_pos v)))
    have hδ_le1 : δ ≤ 1 - A u v := min_le_left _ _
    have hδ_le2 : δ * ((q : ℝ) * x v) ≤ g u :=
      (le_div_iff₀ (mul_pos hq_pos (hx_pos v))).mp (min_le_right _ _)
    let A' : Fin m → Fin m → ℝ := fun i j => if i = u ∧ j = v then A i j + δ else A i j
    have hA' : A' ∈ matBox adj := fun i j => by
      dsimp [A']; split_ifs with hij
      · rcases hij with ⟨rfl, rfl⟩
        exact ⟨by linarith [(hA i j).1], by rw [h1]; linarith⟩
      · exact hA i j
    have hdiff := mSubMatForm_single_row_shift hm2 A A' q x u (δ * x v) G (g u) rfl rfl
      (fun i hi => by dsimp [matVec, A']; refine Finset.sum_congr rfl fun j _ => by simp [hi])
      (by
        dsimp [matVec]
        calc ∑ j : Fin m, A' u j * x j
            = ∑ j : Fin m, (A u j * x j + if j = v then δ * x v else 0) :=
              Finset.sum_congr rfl fun j _ => by
                dsimp [A']; split_ifs with h1' h2' <;> simp_all; ring
          _ = (∑ j : Fin m, A u j * x j) + δ * x v := by
              rw [Finset.sum_add_distrib]; simp)
    have hge0 : 0 ≤ mSubMatForm A' q x - mSubMatForm A q x := sub_nonneg.mpr (hmin_A A' hA')
    have hfrac_le1 : ((m : ℝ) - 2) / ((m : ℝ) - 1) ≤ 1 := by rw [div_le_one hm1_pos]; linarith
    have hterm2 : (q : ℝ) ^ 2 * (δ * x v) ^ 2 * (((m : ℝ) - 2) / ((m : ℝ) - 1)) ≤
        (δ * ((q : ℝ) * x v)) ^ 2 := by
      have hsq : (q : ℝ) ^ 2 * (δ * x v) ^ 2 = (δ * ((q : ℝ) * x v)) ^ 2 := by ring
      rw [hsq]; nlinarith [sq_nonneg (δ * ((q : ℝ) * x v))]
    nlinarith [mul_pos hδ_pos (mul_pos hq_pos (hx_pos v))]
  · have h0 : adjMat adj u v = 0 := by simp [adjMat, huv]
    rw [h0]; exact le_antisymm (by linarith [(hA u v).2]) (hA u v).1

private lemma box_minimizer_g_nonneg {q m : ℕ} (hq : 3 ≤ q) (hm3 : 3 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (A : Fin m → Fin m → ℝ) (hA : A ∈ matBox adj)
    (x : Fin m → ℝ) (hx : x ∈ simplex m)
    (hmin_A : ∀ A' ∈ matBox adj, mSubMatForm A q x ≤ mSubMatForm A' q x)
    (hG_pos : 0 < (q : ℝ) / ((m : ℝ) - 1) * ∑ w : Fin m, matVec A x w) :
    ∀ v : Fin m, 0 ≤ ((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A x w) - (q : ℝ) * matVec A x v := by
  have hm2 : 2 ≤ m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set G : ℝ := (q : ℝ) / ((m : ℝ) - 1) * ∑ w : Fin m, matVec A x w
  let g : Fin m → ℝ := fun u => G - (q : ℝ) * matVec A x u
  intro v
  set yv : ℝ := matVec A x v
  have hyv_nn : 0 ≤ yv := Finset.sum_nonneg fun w _ => mul_nonneg (hA v w).1 (hx.1 w)
  rcases eq_or_lt_of_le hyv_nn with hyv0 | hyv_pos
  · change 0 ≤ G - (q : ℝ) * yv; rw [← hyv0]; linarith
  · by_contra hgv_neg; push Not at hgv_neg
    let ε : ℝ := min 1 ((-g v) / ((q : ℝ) * yv))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (mul_pos hq_pos hyv_pos))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε * ((q : ℝ) * yv) ≤ -g v :=
      (le_div_iff₀ (mul_pos hq_pos hyv_pos)).mp (min_le_right _ _)
    let A' : Fin m → Fin m → ℝ := fun u w => if u = v then (1 - ε) * A u w else A u w
    have hA' : A' ∈ matBox adj := fun u w => by
      dsimp [A']; split_ifs
      · exact ⟨mul_nonneg (by linarith) (hA u w).1, by nlinarith [(hA u w).1, (hA u w).2]⟩
      · exact hA u w
    have hdiff := mSubMatForm_single_row_shift hm2 A A' q x v (-(ε * yv)) G (g v) rfl rfl
      (fun u hu => by dsimp [matVec, A']; simp [hu])
      (by dsimp [matVec, A', yv]; simp only [↓reduceIte, mul_assoc]; rw [← Finset.mul_sum]; ring)
    have hge0 : 0 ≤ mSubMatForm A' q x - mSubMatForm A q x := sub_nonneg.mpr (hmin_A A' hA')
    have hfrac_le1 : ((m : ℝ) - 2) / ((m : ℝ) - 1) ≤ 1 := by rw [div_le_one hm1_pos]; linarith
    have hterm2 : (q : ℝ) ^ 2 * (-(ε * yv)) ^ 2 * (((m : ℝ) - 2) / ((m : ℝ) - 1)) ≤
        (ε * ((q : ℝ) * yv)) ^ 2 := by
      have hsq : (q : ℝ) ^ 2 * (-(ε * yv)) ^ 2 = (ε * ((q : ℝ) * yv)) ^ 2 := by ring
      rw [hsq]; nlinarith [sq_nonneg (ε * ((q : ℝ) * yv))]
    nlinarith [mul_pos hε_pos (mul_pos hq_pos hyv_pos)]

private lemma box_minimizer_g_pos {q m : ℕ} (hm3 : 3 ≤ m)
    (hIH : MSubFracCopos q (m - 1))
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (A : Fin m → Fin m → ℝ) (hA : A ∈ matBox adj)
    (x : Fin m → ℝ) (hx : x ∈ simplex m)
    (hneg : mSubMatForm A q x < 0)
    (hG_pos : 0 < (q : ℝ) / ((m : ℝ) - 1) * ∑ w : Fin m, matVec A x w)
    (hg_nn : ∀ v : Fin m, 0 ≤ ((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A x w) - (q : ℝ) * matVec A x v)
    (hc_val : ∀ v : Fin m, (q : ℝ) * ∑ u, A u v *
      (((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A x w) - (q : ℝ) * matVec A x u) +
      x v = 1 - mSubMatForm A q x) :
    ∀ v : Fin m, 0 < ((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A x w) - (q : ℝ) * matVec A x v := by
  have hm2 : 2 ≤ m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  set μ : ℝ := mSubMatForm A q x
  set G : ℝ := (q : ℝ) / ((m : ℝ) - 1) * ∑ w : Fin m, matVec A x w
  let g : Fin m → ℝ := fun u => G - (q : ℝ) * matVec A x u
  intro v; by_contra hle; push Not at hle
  have hgv0 : g v = 0 := le_antisymm hle (hg_nn v)
  have hdual := mSubMatForm_transpose_dual hm2 A q x g G μ hx.2 rfl (ne_of_gt hG_pos)
    (fun _ => rfl) hc_val rfl
  have hdual_neg : mSubMatForm (fun u w => A w u) q (fun u => g u / G) < 0 := by
    have hmα : 0 < (m : ℝ) * (1 - μ) - 1 := by
      have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      nlinarith
    nlinarith [mul_neg_of_neg_of_pos hneg hmα, mul_pos (sq_pos_of_pos hG_pos) hm1_pos]
  have hdrop := mSubMatForm_zero_coord_titu (fun u w => A w u) q
    (by rw [Fintype.card_fin]; exact hm3) (x := fun u => g u / G) (v := v) (by simp [hgv0])
  let S : Finset (Fin m) := Finset.univ.erase v
  have hcard_sub : Fintype.card {u : Fin m // u ≠ v} = m - 1 := by
    have heq : Fintype.card {u : Fin m // u ≠ v} = S.card := by simp [S]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hg_sum : ∑ u : Fin m, g u = G := by
    simp_rw [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hqY : (q : ℝ) * ∑ u : Fin m, matVec A x u = ((m : ℝ) - 1) * G := by
      dsimp [G]; field_simp [hm1_ne]
    linarith
  have hg_sub_sum : ∑ a : {u : Fin m // u ≠ v}, g a.1 / G = 1 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun u => g u / G) (Finset.mem_univ v)
    rw [hgv0, zero_div, zero_add] at hsp
    have hsub : ∑ a : {u : Fin m // u ≠ v}, g a.1 / G = ∑ w ∈ S, g w / G :=
      Finset.sum_bij (fun b _ => b.1) (fun b _ => by simp [S, b.2])
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hsub, hsp, ← Finset.sum_div, hg_sum, div_self (ne_of_gt hG_pos)]
  have hnn := mSubFracCopos_transport hIH hcard_sub
    (fun a b : {u : Fin m // u ≠ v} => revAdj adj a.1 b.1) (isQFree_subtype (isQFree_revAdj hfree) _)
    (fun a b => A b.1 a.1)
    (fun a b => by
      have h := hA b.1 a.1
      dsimp [adjMat, revAdj] at h ⊢
      by_cases hab : adj b.1 a.1 <;> simp [hab] at h ⊢ <;> exact h)
    (fun a => g a.1 / G) (fun a => div_nonneg (hg_nn a.1) hG_pos.le) hg_sub_sum
  linarith

private lemma exists_isMinOn_prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s : Set α} {t : Set β} (hs : IsCompact s) (ht : IsCompact t)
    {a₀ : α} {b₀ : β} (ha₀ : a₀ ∈ s) (hb₀ : b₀ ∈ t)
    {f : α × β → ℝ} (hf : Continuous f) :
    ∃ a ∈ s, ∃ b ∈ t, ∀ a' ∈ s, ∀ b' ∈ t, f (a, b) ≤ f (a', b') := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ := (hs.prod ht).exists_isMinOn ⟨(a₀, b₀), ha₀, hb₀⟩ hf.continuousOn
  exact ⟨a, ha, b, hb, fun a' ha' b' hb' => hmin ⟨ha', hb'⟩⟩

private lemma exists_box_simplex_min {q m : ℕ}
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (hfail : ∃ A ∈ matBox adj, ∃ x ∈ simplex m, mSubMatForm A q x < 0) :
    ∃ A ∈ matBox adj, ∃ x ∈ simplex m,
      (∀ A' ∈ matBox adj, ∀ x' ∈ simplex m, mSubMatForm A q x ≤ mSubMatForm A' q x') ∧
      mSubMatForm A q x < 0 := by
  obtain ⟨A₀, hA₀, x₀, hx₀, hneg₀⟩ := hfail
  obtain ⟨A, hA, x, hx, hmin_all⟩ :=
    exists_isMinOn_prod (matBox_compact adj) (isCompact_simplex m) hA₀ hx₀ (continuous_mSubMatForm q)
  exact ⟨A, hA, x, hx, hmin_all, lt_of_le_of_lt (hmin_all A₀ hA₀ x₀ hx₀) hneg₀⟩

private lemma box_minimizer_x_pos {q m : ℕ} (hm3 : 3 ≤ m)
    (hIH : MSubFracCopos q (m - 1))
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (A : Fin m → Fin m → ℝ) (hA : A ∈ matBox adj)
    (x : Fin m → ℝ) (hx : x ∈ simplex m) (hneg : mSubMatForm A q x < 0) :
    ∀ u : Fin m, 0 < x u := by
  intro v; by_contra hle; push Not at hle
  have hxv : x v = 0 := le_antisymm hle (hx.1 v)
  have hdrop := mSubMatForm_zero_coord_titu A q (by rw [Fintype.card_fin]; exact hm3) hxv
  let S : Finset (Fin m) := Finset.univ.erase v
  have hcard_sub : Fintype.card {u : Fin m // u ≠ v} = m - 1 := by
    have heq : Fintype.card {u : Fin m // u ≠ v} = S.card := by simp [S]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hx_sub_sum : ∑ a : {u : Fin m // u ≠ v}, x a.1 = 1 := by
    have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
    rw [hxv, zero_add] at hsp
    have hsub : ∑ a : {u : Fin m // u ≠ v}, x a.1 = ∑ w ∈ S, x w :=
      Finset.sum_bij (fun b _ => b.1) (fun b _ => by simp [S, b.2])
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hsub, hsp, hx.2]
  have hnn := mSubFracCopos_transport hIH hcard_sub
    (fun a b : {u : Fin m // u ≠ v} => adj a.1 b.1) (isQFree_subtype hfree _)
    (fun a b => A a.1 b.1) (fun a b => by simpa [adjMat] using hA a.1 b.1)
    (fun a => x a.1) (fun a => hx.1 a.1) hx_sub_sum
  linarith

private lemma extract_fractional_minimizer {q m : ℕ} (hq : 3 ≤ q) (hmq : q < m)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos q k)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (hfail : ∃ A ∈ matBox adj, ∃ x ∈ simplex m, mSubMatForm A q x < 0) :
    ∃ (x : Fin m → ℝ) (_hx : x ∈ simplex m),
      (∀ u, 0 < x u) ∧
      (∀ A ∈ matBox adj, ∀ x' ∈ simplex m, mSubMatForm (adjMat adj) q x ≤ mSubMatForm A q x') ∧
      mSubMatForm (adjMat adj) q x < 0 ∧
      (∀ u, 0 < ((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec (adjMat adj) x w) - (q : ℝ) * matVec (adjMat adj) x u) ∧
      (∀ v, (q : ℝ) * ∑ u, adjMat adj u v *
        (((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec (adjMat adj) x w) - (q : ℝ) * matVec (adjMat adj) x u) +
        x v = 1 - mSubMatForm (adjMat adj) q x) ∧
      (∀ z : Fin m → ℝ, 0 ≤ mSubMatForm (adjMat adj) q z -
        mSubMatForm (adjMat adj) q x * (∑ u : Fin m, z u) ^ 2) := by
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨A, hA, x, hx, hmin_all, hneg⟩ := exists_box_simplex_min adj hfail
  have hx_pos := box_minimizer_x_pos hm3 (hIH (m - 1) (by omega) (by omega)) adj hfree A hA x hx hneg
  obtain ⟨hc_val, hPSD⟩ := mSubMatForm_interior_kkt_psd hm2 A x hx hx_pos (fun x' hx' => hmin_all A hA x' hx')
  have hG_pos : 0 < (q : ℝ) / ((m : ℝ) - 1) * ∑ w : Fin m, matVec A x w := by
    have hY_nn : 0 ≤ ∑ u : Fin m, matVec A x u :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => mul_nonneg (hA u w).1 (hx.1 w)
    have hY_pos : 0 < ∑ u : Fin m, matVec A x u := by
      by_contra hle; push Not at hle
      have hY0 : ∑ u : Fin m, matVec A x u = 0 := le_antisymm hle hY_nn
      have hy0 : ∀ u, matVec A x u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
          Finset.sum_nonneg fun j _ => mul_nonneg (hA w j).1 (hx.1 j))).mp hY0 u (Finset.mem_univ u)
      have hnn := mSubMatForm_nonneg_of_zero_row A q (by rw [Fintype.card_fin]; exact hm2)
        ⟨0, by omega⟩ (fun w => by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hA ⟨0, by omega⟩ j).1 (hx.1 j))).mp
            (hy0 ⟨0, by omega⟩) w (Finset.mem_univ w)
          exact (mul_eq_zero.mp this).resolve_right (ne_of_gt (hx_pos w))) hx.1
      linarith
    exact mul_pos (div_pos hq_pos hm1_pos) hY_pos
  have hg_nn := box_minimizer_g_nonneg hq hm3 adj A hA x hx (fun A' hA' => hmin_all A' hA' x hx) hG_pos
  have hg_pos := box_minimizer_g_pos hm3 (hIH (m - 1) (by omega) (by omega)) adj hfree A hA x hx hneg hG_pos hg_nn hc_val
  have hA_eq : A = adjMat adj :=
    box_minimizer_eq_adjMat hq hm3 adj A hA x hx hx_pos (fun A' hA' => hmin_all A' hA' x hx) hg_pos
  rw [hA_eq] at hmin_all hneg hg_pos hc_val hPSD
  exact ⟨x, hx, hx_pos, hmin_all, hneg, hg_pos, hc_val, hPSD⟩

private def build_direct_obstruction {q m : ℕ} (hq : 3 ≤ q) (hmq : q < m)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos q k)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (x : Fin m → ℝ) (hx : x ∈ simplex m) (hx_pos : ∀ u, 0 < x u)
    (hmin : ∀ A ∈ matBox adj, ∀ x' ∈ simplex m, mSubMatForm (adjMat adj) q x ≤ mSubMatForm A q x')
    (hneg : mSubMatForm (adjMat adj) q x < 0)
    (hg_pos : ∀ u, 0 < ((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec (adjMat adj) x w) - (q : ℝ) * matVec (adjMat adj) x u)
    (hKKT : ∀ v, (q : ℝ) * ∑ u, adjMat adj u v *
      (((q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec (adjMat adj) x w) - (q : ℝ) * matVec (adjMat adj) x u) +
      x v = 1 - mSubMatForm (adjMat adj) q x)
    (hPSD : ∀ z : Fin m → ℝ, 0 ≤ mSubMatForm (adjMat adj) q z -
      mSubMatForm (adjMat adj) q x * (∑ u : Fin m, z u) ^ 2)
    (hWLOG : ∀ B ∈ matBox (revAdj adj), ∀ y ∈ simplex m,
      mSubMatForm (adjMat adj) q x ≤ mSubMatForm B q y) :
    DirectCHObstruction q m := by
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  set μ : ℝ := mSubMatForm (adjMat adj) q x
  set G : ℝ := (q : ℝ) / ((m : ℝ) - 1) * ∑ w : Fin m, matVec (adjMat adj) x w
  let g : Fin m → ℝ := fun u => G - (q : ℝ) * matVec (adjMat adj) x u
  have hg_sum : ∑ u : Fin m, g u = G := by
    simp_rw [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hqY : (q : ℝ) * ∑ u : Fin m, matVec (adjMat adj) x u = ((m : ℝ) - 1) * G := by
      dsimp [G]; field_simp [hm1_ne]
    linarith
  have hG_pos : 0 < G := by
    rw [← hg_sum]; exact Finset.sum_pos (fun u _ => hg_pos u) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hG_ne : G ≠ 0 := ne_of_gt hG_pos
  have hg_simplex : (fun u => g u / G) ∈ simplex m :=
    ⟨fun u => div_nonneg (hg_pos u).le hG_pos.le, by rw [← Finset.sum_div, hg_sum, div_self hG_ne]⟩
  have hμ_le_rev : μ ≤ mSubMatForm (fun u v => adjMat adj v u) q (fun u => g u / G) :=
    hWLOG (fun u v => adjMat adj v u) (transpose_mem_matBox_rev (adjMat_mem_matBox adj)) _ hg_simplex
  have hdual := mSubMatForm_transpose_dual hm2 (adjMat adj) q x g G μ hx.2 rfl hG_ne
    (fun _ => rfl) hKKT rfl
  have hG_sq_lb : 1 + ((m : ℝ) / ((m : ℝ) - 1)) * (-μ) ≤ G ^ 2 := by
    have h1 : G ^ 2 * ((m : ℝ) - 1) * μ ≤ μ * ((m : ℝ) * (1 - μ) - 1) := by
      have := mul_le_mul_of_nonneg_left hμ_le_rev (mul_pos (sq_pos_of_pos hG_pos) hm1_pos).le
      linarith
    have h2 : (m : ℝ) * (1 - μ) - 1 ≤ G ^ 2 * ((m : ℝ) - 1) := by nlinarith
    rw [show (1 : ℝ) + ((m : ℝ) / ((m : ℝ) - 1)) * (-μ) = ((m : ℝ) * (1 - μ) - 1) / ((m : ℝ) - 1) by
      field_simp [hm1_ne]; ring]
    exact (div_le_iff₀ hm1_pos).mpr (by linarith)
  have hG_gt_one : 1 < G := by
    have hpos : 0 < ((m : ℝ) / ((m : ℝ) - 1)) * (-μ) :=
      mul_pos (div_pos (by linarith) hm1_pos) (by linarith)
    nlinarith
  have hg_norm_lb : ∑ u : Fin m, (x u) ^ 2 + (-μ) / ((m : ℝ) - 1) ≤ ∑ u : Fin m, (g u) ^ 2 := by
    have hgnorm : ∑ u : Fin m, (g u) ^ 2 = G ^ 2 + μ - 1 + ∑ u : Fin m, (x u) ^ 2 := by
      have h1 : ∑ u : Fin m, (g u) ^ 2 =
          (m : ℝ) * G ^ 2 - 2 * G * ((q : ℝ) * ∑ u : Fin m, matVec (adjMat adj) x u) +
          (q : ℝ) ^ 2 * ∑ u : Fin m, (matVec (adjMat adj) x u) ^ 2 := by
        have ht : ∀ u, (g u) ^ 2 = G ^ 2 - (2 * G * (q : ℝ)) * matVec (adjMat adj) x u +
            (q : ℝ) ^ 2 * (matVec (adjMat adj) x u) ^ 2 := fun _ => by dsimp [g]; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
      have hqY : (q : ℝ) * ∑ u : Fin m, matVec (adjMat adj) x u = ((m : ℝ) - 1) * G := by
        dsimp [G]; field_simp [hm1_ne]
      have hdiv : (q : ℝ) ^ 2 * ((∑ u : Fin m, matVec (adjMat adj) x u) ^ 2 / ((m : ℝ) - 1)) =
          ((m : ℝ) - 1) * G ^ 2 := by
        rw [mul_div_assoc', ← mul_pow, hqY]; field_simp [hm1_ne]
      have hμ_def : μ = mSubMatForm (adjMat adj) q x := rfl
      dsimp [mSubMatForm] at hμ_def; rw [Fintype.card_fin, hx.2, one_pow] at hμ_def
      rw [hqY] at h1; linarith
    have hdiff : ((m : ℝ) / ((m : ℝ) - 1)) * (-μ) + μ = (-μ) / ((m : ℝ) - 1) := by
      field_simp [hm1_ne]; ring
    linarith
  have hA_inj := mSubDual_A_injective hm2 (adjMat adj) q x g μ hx_pos hx.2 hneg hKKT hPSD
  have hKrev_PSD := mSubDual_Krev_PSD hm2 (adjMat adj) q (by omega : 1 ≤ q) x g G μ
    hx_pos hx.2 hneg rfl (fun _ => rfl) hKKT rfl hPSD
  have hdel_v := mSubDual_del_v hm3 adj q (by omega : 1 ≤ q) hfree (hIH (m - 1) (by omega) (by omega))
    x g G μ hx_pos hx.2 rfl (fun _ => rfl) hKKT rfl
  have hdel_rev_v := mSubDual_del_rev_v hm3 adj q (by omega : 1 ≤ q) hfree (hIH (m - 1) (by omega) (by omega))
    x g G μ hx.2 rfl (fun _ => rfl) hg_pos hKKT rfl
  have hno_in_twins : ∀ u v : Fin m, u ≠ v → inN adj u ≠ inN adj v := by
    intro u v huv heq
    let z : Fin m → ℝ := fun w => (if w = u then 1 else 0) - (if w = v then 1 else 0)
    have hAz : ∀ w : Fin m, matVec (adjMat adj) z w = 0 := fun w => by
      dsimp [matVec, z]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hiff : adj w u ↔ adj w v := by rw [← mem_inN (adj := adj), ← mem_inN (adj := adj), heq]
      dsimp [adjMat]; simp [hiff]
    have hzu := congrFun (hA_inj z hAz) u
    simp [z, huv] at hzu
  have hno_out_twins : ∀ u v : Fin m, u ≠ v → outN adj u ≠ outN adj v := by
    intro u v huv heq
    let w_vec : Fin m → ℝ := fun w => (if w = u then 1 else 0) - (if w = v then 1 else 0)
    have hATw : ∀ j : Fin m, matVec (fun a b => adjMat adj b a) w_vec j = 0 := fun j => by
      dsimp [matVec, w_vec]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hiff : adj u j ↔ adj v j := by rw [← mem_outN (adj := adj), ← mem_outN (adj := adj), heq]
      dsimp [adjMat]; simp [hiff]
    have hK := hKrev_PSD w_vec
    simp_rw [hATw] at hK
    have hsum_w : ∑ i : Fin m, w_vec i = 0 := by simp [w_vec, Finset.sum_sub_distrib]
    have hsq_w : ∑ i : Fin m, (w_vec i) ^ 2 = 2 := by
      have ht : ∀ i : Fin m, (w_vec i) ^ 2 = (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
        intro i; dsimp [w_vec]; split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) huv
        · norm_num
        · norm_num
        · norm_num
      simp_rw [ht, Finset.sum_add_distrib]; norm_num
    rw [hsum_w, hsq_w] at hK; norm_num at hK
  have hturan := mSubDual_turan_violation hm2 (adjMat adj)
    (fun u v => by dsimp [adjMat]; split_ifs <;> norm_num) q x hx_pos hx.2 hneg
  exact {
    hq := hq
    hm := hmq
    adj := adj
    decAdj := inferInstance
    hfree := hfree
    hIH_frac := hIH
    x := x
    hx_pos := hx_pos
    hx1 := hx.2
    hmin := hmin
    hneg := hneg
    G := G
    g := g
    hG_def := rfl
    hg_def := fun _ => rfl
    hg_pos := hg_pos
    hg_sum := hg_sum
    hG_sq_lb := hG_sq_lb
    hG_gt_one := hG_gt_one
    hg_norm_lb := hg_norm_lb
    hKKT := hKKT
    hPSD := hPSD
    hKrev_PSD := hKrev_PSD
    hA_inj := hA_inj
    hdel_v := hdel_v
    hdel_rev_v := hdel_rev_v
    hno_in_twins := hno_in_twins
    hno_out_twins := hno_out_twins
    hturan := hturan
  }

/-- **MASTER DIRECT CAPSTONE THEOREM 1 (Quadratic/Dual Spectral Reduction):**
Refuting `DirectCHObstruction q m` for all `q, m` proves literal `CH.CaccettaHaggkvistConjecture`
for ALL `q ≥ 2` and ALL `r ≥ 1`! -/
theorem literal_CH_of_no_directCHObstruction
    (hNoObst : ∀ q m : ℕ, ¬ Nonempty (DirectCHObstruction q m)) :
    CH.CaccettaHaggkvistConjecture := by
  refine full_ch_of_mSubFracCopos (fun q m hq3 hm2 => ?_)
  by_contra hnot
  classical
  have hfail : ∃ k : ℕ, 2 ≤ k ∧ ¬ MSubFracCopos q k := ⟨m, hm2, hnot⟩
  let m₀ := Nat.find hfail
  have hm_spec : 2 ≤ m₀ ∧ ¬ MSubFracCopos q m₀ := Nat.find_spec hfail
  have hIH : ∀ k : ℕ, 2 ≤ k → k < m₀ → MSubFracCopos q k := fun k hk2 hkm => by
    by_contra hnot'; exact Nat.find_min hfail hkm ⟨hk2, hnot'⟩
  have hmq : q < m₀ := by
    by_contra hle; push Not at hle
    exact hm_spec.2 (mSubFracCopos_base_le_q hm_spec.1 hle)
  have hnot_all : ∃ (adj : Fin m₀ → Fin m₀ → Prop) (_ : DecidableRel adj),
      IsQFree adj q ∧ ∃ A ∈ matBox adj, ∃ x ∈ simplex m₀, mSubMatForm A q x < 0 := by
    have h := hm_spec.2; dsimp [MSubFracCopos] at h; push Not at h; exact h
  obtain ⟨adj, decAdj, hfree, hex⟩ := hnot_all
  obtain ⟨x, hx, hx_pos, hmin, hneg, hg_pos, hKKT, hPSD⟩ :=
    extract_fractional_minimizer hq3 hmq hIH adj hfree hex
  have hm1_ne : (m₀ : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ m₀)
    linarith
  set G : ℝ := (q : ℝ) / ((m₀ : ℝ) - 1) * ∑ w : Fin m₀, matVec (adjMat adj) x w
  let g : Fin m₀ → ℝ := fun u => G - (q : ℝ) * matVec (adjMat adj) x u
  have hg_sum : ∑ u : Fin m₀, g u = G := by
    simp_rw [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hqY : (q : ℝ) * ∑ u : Fin m₀, matVec (adjMat adj) x u = ((m₀ : ℝ) - 1) * G := by
      dsimp [G]; field_simp [hm1_ne]
    linarith
  have hG_pos : 0 < G := by
    rw [← hg_sum]; exact Finset.sum_pos (fun u _ => hg_pos u) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hrev_fail : ∃ B ∈ matBox (revAdj adj), ∃ y ∈ simplex m₀, mSubMatForm B q y < 0 := by
    refine ⟨fun u v => adjMat adj v u, transpose_mem_matBox_rev (adjMat_mem_matBox adj),
      fun u => g u / G,
      ⟨fun u => div_nonneg (hg_pos u).le hG_pos.le, by rw [← Finset.sum_div, hg_sum, div_self (ne_of_gt hG_pos)]⟩, ?_⟩
    have hdual := mSubMatForm_transpose_dual (by omega : 2 ≤ m₀) (adjMat adj) q x g G
      (mSubMatForm (adjMat adj) q x) hx.2 rfl (ne_of_gt hG_pos) (fun _ => rfl) hKKT rfl
    have hmα : 0 < (m₀ : ℝ) * (1 - mSubMatForm (adjMat adj) q x) - 1 := by
      have hm_r : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ m₀)
      nlinarith
    have hden_pos : 0 < G ^ 2 * ((m₀ : ℝ) - 1) := by
      have hm_r : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ m₀)
      exact mul_pos (sq_pos_of_pos hG_pos) (by linarith)
    nlinarith [mul_neg_of_neg_of_pos hneg hmα]
  obtain ⟨y, hy, hy_pos, hmin_rev, hneg_rev, hg_pos_rev, hKKT_rev, hPSD_rev⟩ :=
    extract_fractional_minimizer hq3 hmq hIH (revAdj adj) (isQFree_revAdj hfree) hrev_fail
  by_cases hcmp : mSubMatForm (adjMat adj) q x ≤ mSubMatForm (adjMat (revAdj adj)) q y
  · exact hNoObst q m₀ ⟨build_direct_obstruction hq3 hmq hIH adj hfree x hx hx_pos hmin hneg hg_pos hKKT hPSD
      (fun B hB y' hy' => le_trans hcmp (hmin_rev B hB y' hy'))⟩
  · push Not at hcmp
    exact hNoObst q m₀ ⟨build_direct_obstruction hq3 hmq hIH (revAdj adj) (isQFree_revAdj hfree)
      y hy hy_pos hmin_rev hneg_rev hg_pos_rev hKKT_rev hPSD_rev
      (fun B hB x' hx' => le_trans hcmp.le (hmin B (fun u v => hB u v) x' hx'))⟩

/-! ### Part 5: Direct All-`q` Reduction 2 — The `q`-th Neighborhood Law `(T_q)` -/

/-- Vertices reachable from `v` by a directed walk of length `1 ≤ k ≤ q`. -/
def outBall {V : Type*} [Fintype V] (adj : V → V → Prop) (q : ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => ∃ k, 1 ≤ k ∧ k ≤ q ∧ hasWalk adj k v u)

/-- **The `q`-th Neighborhood Law `(T_q)` (all `q ≥ 2`):**
For every `q`-free digraph on `Fin m` (`m ≥ 1`) and every nonnegative vertex weight `w ≥ 0`,
some vertex `v` satisfies `w(B_q(v) \ {v}) ≥ q * w(N⁺(v))` (note `v ∉ outBall adj q v` by `q`-freeness). -/
def WeightedTq (q : ℕ) : Prop :=
  ∀ (m : ℕ) (_ : 0 < m) (adj : Fin m → Fin m → Prop) [DecidableRel adj],
    IsQFree adj q → ∀ w : Fin m → ℝ, (∀ u, 0 ≤ w u) →
      ∃ v : Fin m, (q : ℝ) * (∑ u ∈ outN adj v, w u) ≤ ∑ u ∈ outBall adj q v, w u

/-- **MASTER DIRECT CAPSTONE THEOREM 2 (`(T_q)` → Full Literal `CH.CaccettaHaggkvistConjecture`):**
Proving `WeightedTq q` for all `q ≥ 2` closes literal `CH.CaccettaHaggkvistConjecture` in 15 lines! -/
theorem literal_CH_of_weighted_Tq
    (hTq : ∀ q : ℕ, 2 ≤ q → WeightedTq q) :
    CH.CaccettaHaggkvistConjecture := by
  intro n r G hn hr hloop hmin
  by_cases hle2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle2
  · by_contra hno
    set q : ℕ := CH.ceilDiv n r
    have hq2 : 2 ≤ q := by
      dsimp [q, CH.ceilDiv]; exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
    have hnq : n ≤ q * r := by
      dsimp [q, CH.ceilDiv]
      have hdiv := Nat.div_add_mod (n + r - 1) r
      rw [mul_comm] at hdiv
      have hmod := Nat.mod_lt (n + r - 1) hr
      omega
    have hfree : IsQFree (chAdj G n) q := ch_noCycle_to_isQFree hloop hno
    obtain ⟨v, hv⟩ := hTq q hq2 n hn (chAdj G n) hfree (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv
    have hnot_v : v ∉ outBall (chAdj G n) q v := by
      intro hmem
      classical
      simp only [outBall, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨k, hk1, hkq, hw⟩ := hmem
      exact hfree k hk1 hkq v hw
    have hsub : outBall (chAdj G n) q v ⊆ Finset.univ.erase v :=
      fun u hu => Finset.mem_erase.mpr ⟨fun heq => hnot_v (heq ▸ hu), Finset.mem_univ u⟩
    have hcard_le : (outBall (chAdj G n) q v).card ≤ n - 1 := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hdeg_ge : r ≤ (outN (chAdj G n) v).card := ch_minOutdeg_to_finset_card hmin v
    have hqr_le : (q : ℝ) * (r : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : (r : ℝ) ≤ ((outN (chAdj G n) v).card : ℝ) := by exact_mod_cast hdeg_ge
      have h2 : ((outBall (chAdj G n) q v).card : ℝ) ≤ (n : ℝ) - 1 := by
        have : ((outBall (chAdj G n) q v).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this; exact this
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hqr_nat : q * r + 1 ≤ n := by
      have : ((q * r : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-! ### Distances in a minimal obstruction -/

private theorem hasWalk_append {V : Type*} {adj : V → V → Prop} {j k : ℕ} {a b c : V}
    (h : hasWalk adj j a b) (h' : hasWalk adj k b c) : hasWalk adj (j + k) a c := by
  induction j generalizing a with
  | zero =>
    change a = b at h
    subst a
    simpa using h'
  | succ j ih =>
    obtain ⟨d, had, hdb⟩ := h
    rw [Nat.succ_add]
    exact ⟨d, had, ih hdb⟩

/-- Redirect the arcs entering `u` to `v`, and remove `u` with its outgoing arcs. -/
private def redirectInto {V : Type*} (adj : V → V → Prop) (u v : V)
    (a b : {i : V // i ≠ u}) : Prop := adj a.1 b.1 ∨ (b.1 = v ∧ adj a.1 u)

private theorem isQFree_redirectInto {V : Type*} {adj : V → V → Prop} {q : ℕ} {u v : V}
    (hfree : IsQFree adj q) (hfar : ∀ k ≤ q, ¬ hasWalk adj k v u) :
    IsQFree (redirectInto adj u v) q := by
  -- Keep the original prefix before the first redirected arc and the suffix after the last.
  have lift : ∀ (k : ℕ) (a b : {i : V // i ≠ u}), hasWalk (redirectInto adj u v) k a b →
      hasWalk adj k a.1 b.1 ∨ ∃ i j : ℕ, 1 ≤ i ∧ i + j ≤ k ∧ hasWalk adj i a.1 u ∧ hasWalk adj j v b.1 := by
    intro k
    induction k with
    | zero =>
      intro a b h
      exact Or.inl (congrArg Subtype.val h)
    | succ k ih =>
      intro a b h
      obtain ⟨c, hac, hcb⟩ := h
      rcases hac with hac | ⟨hcv, hau⟩
      · rcases ih c b hcb with h | ⟨i, j, hi, hij, hcu, hvb⟩
        · exact Or.inl ⟨c.1, hac, h⟩
        · exact Or.inr ⟨i + 1, j, by omega, by omega, ⟨c.1, hac, hcu⟩, hvb⟩
      · have hstep : hasWalk adj 1 a.1 u := ⟨u, hau, rfl⟩
        rcases ih c b hcb with h | ⟨i, j, hi, hij, _, hvb⟩
        · exact Or.inr ⟨1, k, by omega, by omega, hstep, hcv ▸ h⟩
        · exact Or.inr ⟨1, j, by omega, by omega, hstep, hvb⟩
  intro k hk hkq a h
  rcases lift k a a h with horig | ⟨i, j, _, hij, hau, hva⟩
  · exact hfree k hk hkq a.1 horig
  · exact hfar (j + i) (by omega) (hasWalk_append hva hau)

private theorem sum_change_two {V : Type*} [Fintype V] [DecidableEq V] (f g : V → ℝ) {u v : V}
    (hne : u ≠ v) (h : ∀ i, i ≠ u → i ≠ v → f i = g i) :
    ∑ i, f i = (∑ i, g i) + (f u - g u) + (f v - g v) := by
  let S : Finset V := univ.erase u
  have hv : v ∈ S := mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩
  have heq : ∑ i ∈ S.erase v, f i = ∑ i ∈ S.erase v, g i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
  have hf := add_sum_erase S f hv
  have hg := add_sum_erase S g hv
  have hf' : f u + ∑ i ∈ S, f i = ∑ i, f i := add_sum_erase univ f (mem_univ u)
  have hg' : g u + ∑ i ∈ S, g i = ∑ i, g i := add_sum_erase univ g (mem_univ u)
  linarith

/-- Every ordered pair in a minimal fractional obstruction is joined by a walk of length at most `q`. -/
theorem DirectCHObstruction.exists_short_walk {q m : ℕ} (O : DirectCHObstruction q m) (v u : Fin m) :
    ∃ k ≤ q, hasWalk O.adj k v u := by
  classical
  let _ := O.decAdj
  by_contra! hfar
  have huv : u ≠ v := fun h => hfar 0 (Nat.zero_le _) h.symm
  have hm : 3 ≤ m := by have := O.hq; have := O.hm; omega
  -- Move all the weight of u onto v. Average their two columns to preserve every row sum against the weights.
  let A := adjMat O.adj
  let W := O.x u + O.x v
  have hW : 0 < W := add_pos (O.hx_pos _) (O.hx_pos _)
  let z (j : Fin m) := if j = u then 0 else if j = v then W else O.x j
  let B (i j : Fin m) := if j = v then (A i u * O.x u + A i v * O.x v) / W else A i j
  have zu : z u = 0 := by simp [z]
  have zv : z v = W := by simp [z, Ne.symm huv]
  have zo (j : Fin m) (hu : j ≠ u) (hv : j ≠ v) : z j = O.x j := by simp [z, hu, hv]
  have hzsum : ∑ i, z i = 1 := by
    rw [sum_change_two z O.x huv zo, zu, zv, O.hx1]; dsimp [W]; ring
  have hsq : ∑ i, (z i) ^ 2 = (∑ i, (O.x i) ^ 2) + 2 * O.x u * O.x v := by
    rw [sum_change_two (fun i => (z i) ^ 2) (fun i => (O.x i) ^ 2) huv (fun i hu hv => by rw [zo i hu hv])]
    rw [zu, zv]; dsimp [W]; ring
  have hmv (i : Fin m) : matVec B z i = matVec A O.x i := by
    unfold matVec
    rw [sum_change_two (fun j => B i j * z j) (fun j => A i j * O.x j) huv
      (fun j hu hv => by simp [B, hv, zo j hu hv])]
    rw [zu, zv]; simp [B, huv, ne_of_gt hW]
  have hneg : mSubMatForm B q z < 0 := by
    have hstart : mSubMatForm A q O.x < 0 := O.hneg
    unfold mSubMatForm at hstart ⊢
    simp_rw [hmv]
    rw [hzsum, hsq]; rw [O.hx1] at hstart
    nlinarith [mul_pos (O.hx_pos u) (O.hx_pos v)]
  -- The coordinate at u is now zero. Deleting its row and column can only decrease the form.
  let V := {i : Fin m // i ≠ u}
  have hcard : Fintype.card V = m - 1 := by simp [V]
  let D := redirectInto O.adj u v
  let BS (a b : V) := B a.1 b.1
  have hbox : ∀ a b, 0 ≤ BS a b ∧ BS a b ≤ adjMat D a b := by
    intro a b
    have h01 (j : Fin m) : 0 ≤ A a.1 j ∧ A a.1 j ≤ 1 := by dsimp [A, adjMat]; split_ifs <;> norm_num
    by_cases hb : b.1 = v
    · have hnon : 0 ≤ BS a b := by
        dsimp [BS, B]; rw [ite_eq_left hb]
        exact div_nonneg
          (add_nonneg (mul_nonneg (h01 u).1 (O.hx_pos _).le) (mul_nonneg (h01 v).1 (O.hx_pos _).le)) hW.le
      refine ⟨hnon, ?_⟩
      by_cases hd : D a b
      · rw [show adjMat D a b = 1 by simp [adjMat, hd]]
        dsimp [BS, B]; rw [ite_eq_left hb, div_le_one hW]
        exact add_le_add (mul_le_of_le_one_left (O.hx_pos _).le (h01 u).2)
          (mul_le_of_le_one_left (O.hx_pos _).le (h01 v).2)
      · have hu : ¬ O.adj a.1 u := fun h => hd (Or.inr ⟨hb, h⟩)
        have hv : ¬ O.adj a.1 v := fun h => hd (Or.inl (by simpa only [hb] using h))
        simp [BS, B, hb, A, adjMat, hu, hv, hd]
    · have hsame : D a b ↔ O.adj a.1 b.1 := by simp [D, redirectInto, hb]
      by_cases he : O.adj a.1 b.1 <;> simp [BS, B, hb, A, adjMat, hsame, he]
  have hzS : ∑ a : V, z a.1 = 1 := by
    have he : ∑ a : V, z a.1 = ∑ i ∈ univ.erase u, z i :=
      sum_bij (fun a _ => a.1) (fun a _ => mem_erase.mpr ⟨a.2, mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (mem_erase.mp hi).1⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [he, ← hzsum, ← add_sum_erase univ z (mem_univ u), zu, zero_add]
  have hnn := mSubFracCopos_transport (O.hIH_frac (m - 1) (by omega) (by omega)) hcard D
    (isQFree_redirectInto O.hfree hfar) BS hbox (fun a => z a.1)
    (fun a => by
      by_cases ha : a.1 = v
      · rw [ha, zv]; exact hW.le
      · rw [zo a.1 a.property ha]; exact (O.hx_pos _).le) hzS
  exact (not_lt_of_ge hnn) (lt_of_le_of_lt (mSubMatForm_zero_coord_titu B q (by simpa using hm) zu) hneg)

/-- Each arc in the obstruction has a return walk of exactly `q` steps. -/
theorem DirectCHObstruction.arc_return {q m : ℕ} (O : DirectCHObstruction q m)
    {u v : Fin m} (huv : O.adj u v) : hasWalk O.adj q v u := by
  obtain ⟨k, hk, hw⟩ := O.exists_short_walk v u
  have he : k = q := by
    by_contra h
    exact O.hfree (k + 1) (by omega) (by omega) u ⟨v, huv, hw⟩
  exact he ▸ hw

/-- The positive-length ball through radius `q` contains every vertex except its center. -/
theorem DirectCHObstruction.outBall_eq_erase {q m : ℕ} (O : DirectCHObstruction q m) (v : Fin m) :
    outBall O.adj q v = univ.erase v := by
  classical
  ext u
  simp only [outBall, mem_filter, mem_univ, true_and, mem_erase, and_true]
  constructor
  · rintro ⟨k, hk, hkq, hw⟩ rfl
    exact O.hfree k hk hkq _ hw
  · intro h
    obtain ⟨k, hkq, hw⟩ := O.exists_short_walk v u
    cases k with
    | zero => exact (h (Eq.symm hw)).elim
    | succ k => exact ⟨k + 1, by omega, hkq, hw⟩

/-! ### Proper modules in a minimal obstruction -/

private theorem mSubMatForm_scale {V : Type*} [Fintype V] (A : V → V → ℝ) (q : ℕ) (z : V → ℝ) (c : ℝ) :
    mSubMatForm A q (fun i => c * z i) = c ^ 2 * mSubMatForm A q z := by
  have hmv (i : V) : matVec A (fun j => c * z j) i = c * matVec A z i := by
    dsimp [matVec]; rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
  unfold mSubMatForm
  simp_rw [hmv, mul_pow, ← Finset.mul_sum]
  ring

/-- Completing the square exposes the free scalar used when the form is restricted to a block. -/
private theorem mSubMatForm_shift {V : Type*} [Fintype V] (hm : 2 ≤ Fintype.card V)
    (A : V → V → ℝ) (q : ℕ) (z : V → ℝ) (t : ℝ) :
    (∑ i, (t - (q : ℝ) * matVec A z i) ^ 2) - t ^ 2 + (∑ i, z i) ^ 2 - ∑ i, (z i) ^ 2 =
      mSubMatForm A q z + ((Fintype.card V : ℝ) - 1) *
        (t - (q : ℝ) / ((Fintype.card V : ℝ) - 1) * ∑ i, matVec A z i) ^ 2 := by
  have hd : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hm
    linarith
  have hexp (i : V) : (t - (q : ℝ) * matVec A z i) ^ 2 =
      t ^ 2 - (2 * t * q) * matVec A z i + (q : ℝ) ^ 2 * (matVec A z i) ^ 2 := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, mSubMatForm]
  field_simp [hd]; ring

private theorem DirectCHObstruction.subset_shift_nonneg {q m : ℕ} (O : DirectCHObstruction q m)
    (S : Finset (Fin m)) (hS : 2 ≤ S.card) (hsmall : S.card < m)
    (z : Fin m → ℝ) (hz : ∀ i ∈ S, 0 < z i) (t : ℝ) :
    0 ≤ (∑ i ∈ S, (t - (q : ℝ) * ∑ j ∈ S, @adjMat _ O.adj O.decAdj i j * z j) ^ 2) - t ^ 2 +
      (∑ i ∈ S, z i) ^ 2 - ∑ i ∈ S, (z i) ^ 2 := by
  classical
  let _ := O.decAdj
  let AS (a b : S) := adjMat O.adj a.1 b.1
  let D (a b : S) := O.adj a.1 b.1
  let zS (a : S) := z a.1
  let W := ∑ i ∈ S, z i
  have hW : 0 < W := sum_pos hz (card_pos.mp (by omega))
  have hsum : ∑ a : S, zS a = W := Finset.sum_coe_sort S z
  have hbox (a b : S) : 0 ≤ AS a b ∧ AS a b ≤ adjMat D a b := by
    by_cases he : O.adj a.1 b.1 <;> simp [AS, adjMat, D, he]
  have hnorm : ∑ a : S, W⁻¹ * zS a = 1 := by rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hW.ne']
  have hnn := mSubFracCopos_transport (O.hIH_frac _ hS hsmall) (Fintype.card_coe S) D
    (isQFree_subtype O.hfree (fun i => i ∈ S)) AS hbox _ (fun a => mul_nonneg (inv_nonneg.mpr hW.le) (hz a.1 a.2).le) hnorm
  rw [mSubMatForm_scale AS q zS] at hnn
  have hform : 0 ≤ mSubMatForm AS q zS := nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos (inv_pos.mpr hW))
  have hcard : 2 ≤ Fintype.card S := by simpa using hS
  have hd : 0 ≤ (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hcard
    linarith
  have hshift := mSubMatForm_shift hcard AS q zS t
  have hge := add_nonneg hform (mul_nonneg hd (sq_nonneg (t - (q : ℝ) / ((Fintype.card S : ℝ) - 1) * ∑ i, matVec AS zS i)))
  rw [← hshift] at hge
  have hmv (a : S) : matVec AS zS a = ∑ j ∈ S, adjMat O.adj a.1 j * z j :=
    Finset.sum_coe_sort S (fun j => adjMat O.adj a.1 j * z j)
  simp_rw [hmv] at hge
  rw [Finset.sum_coe_sort S (fun i => (t - (q : ℝ) * ∑ j ∈ S, adjMat O.adj i j * z j) ^ 2),
    hsum, show (∑ a : S, (zS a) ^ 2) = ∑ i ∈ S, (z i) ^ 2 from Finset.sum_coe_sort S (fun j => (z j) ^ 2)] at hge
  exact hge

/-- A proper set of at least two vertices in an obstruction cannot be a module:
some outside vertex distinguishes two members by its incoming or outgoing arcs. -/
theorem DirectCHObstruction.no_proper_module {q m : ℕ} (O : DirectCHObstruction q m)
    (S : Finset (Fin m)) (hS : 2 ≤ S.card) (hproper : S.card < m) {u : Fin m} (hu : u ∈ S)
    (hout : ∀ i ∈ S, ∀ j ∉ S, O.adj i j ↔ O.adj u j)
    (hin : ∀ i ∉ S, ∀ j ∈ S, O.adj i j ↔ O.adj i u) : False := by
  classical
  let _ := O.decAdj
  let A := adjMat O.adj
  -- Keep u as the representative of S and give it the total weight of the block.
  let T := Sᶜ
  let R := insert u T
  have huT : u ∉ T := by simp [T, hu]
  have hcard : S.card + T.card = m := by simp [T]
  have hRcard : R.card = T.card + 1 := card_insert_of_notMem huT
  have part (f : Fin m → ℝ) : ∑ i ∈ S, f i + ∑ i ∈ T, f i = ∑ i, f i := S.sum_add_sum_compl f
  have splitR (f : Fin m → ℝ) : ∑ i ∈ R, f i = f u + ∑ i ∈ T, f i := sum_insert huT
  have aout {i j : Fin m} (hi : i ∈ S) (hj : j ∈ T) : A i j = A u j := by
    have h := hout i hi j (mem_compl.mp hj)
    by_cases h' : O.adj u j <;> simp [A, adjMat, h, h']
  have ain {i j : Fin m} (hi : i ∈ T) (hj : j ∈ S) : A i j = A i u := by
    have h := hin i (mem_compl.mp hi) j hj
    by_cases h' : O.adj i u <;> simp [A, adjMat, h, h']
  let W := ∑ j ∈ S, O.x j
  let z (j : Fin m) := if j = u then W else O.x j
  have hW : 0 < W := sum_pos (fun j _ => O.hx_pos j) (card_pos.mp (by omega))
  have zu : z u = W := by simp [z]
  have zT {j : Fin m} (hj : j ∈ T) : z j = O.x j := by
    have hne : j ≠ u := fun he => huT (he ▸ hj)
    simp [z, hne]
  have sumz : ∑ j ∈ R, z j = 1 := by
    rw [splitR, zu, ← O.hx1, ← part]
    exact congrArg (W + ·) (sum_congr rfl fun _ hj => zT hj)
  have sumzsq : ∑ j ∈ R, (z j) ^ 2 = W ^ 2 + ∑ j ∈ T, (O.x j) ^ 2 := by
    rw [splitR, zu]
    exact congrArg (W ^ 2 + ·) (sum_congr rfl fun _ hj => by rw [zT hj])
  let E := ∑ j ∈ T, A u j * O.x j
  let Y := matVec A O.x
  let YR (i : Fin m) := ∑ j ∈ R, A i j * z j
  have YS {i : Fin m} (hi : i ∈ S) : Y i = (∑ j ∈ S, A i j * O.x j) + E := by
    dsimp [Y, matVec]; rw [← part]
    exact congrArg (_ + ·) (sum_congr rfl fun _ hj => by rw [aout hi hj])
  have YT {i : Fin m} (hi : i ∈ T) : YR i = Y i := by
    dsimp [YR, Y, matVec]; rw [splitR, zu, ← part]
    apply congrArg₂ (· + ·)
    · dsimp [W]; rw [Finset.mul_sum]; exact sum_congr rfl fun _ hj => by rw [ain hi hj]
    · exact sum_congr rfl fun _ hj => by rw [zT hj]
  have Yu : YR u = E := by
    have hloop : ¬ O.adj u u := fun h => O.hfree 1 (by omega) (by have := O.hq; omega) u ⟨u, h, rfl⟩
    dsimp [YR]; rw [splitR, show A u u = 0 by simp [A, adjMat, hloop], zero_mul, zero_add]
    exact sum_congr rfl fun _ hj => by rw [zT hj]
  let F (i : Fin m) := (O.G - (q : ℝ) * Y i) ^ 2
  let t := O.G - (q : ℝ) * E
  -- The two smaller forms use different scalar shifts. Their contributions at u cancel.
  have block := O.subset_shift_nonneg S hS hproper O.x (fun j _ => O.hx_pos j) t
  change 0 ≤ (∑ i ∈ S, (t - (q : ℝ) * ∑ j ∈ S, A i j * O.x j) ^ 2) - t ^ 2 + W ^ 2 - ∑ j ∈ S, (O.x j) ^ 2 at block
  have blockSum : (∑ i ∈ S, (t - (q : ℝ) * ∑ j ∈ S, A i j * O.x j) ^ 2) = ∑ i ∈ S, F i := by
    refine sum_congr rfl fun i hi => ?_
    dsimp [F, t]; rw [YS hi]; ring
  rw [blockSum] at block
  have quot := O.subset_shift_nonneg R (by omega) (by omega) z (fun i _ => by
    by_cases hi : i = u
    · simpa only [hi, zu] using hW
    · simpa [z, hi] using O.hx_pos i) O.G
  change 0 ≤ (∑ i ∈ R, (O.G - (q : ℝ) * YR i) ^ 2) - O.G ^ 2 +
    (∑ j ∈ R, z j) ^ 2 - ∑ j ∈ R, (z j) ^ 2 at quot
  have quotSum : (∑ i ∈ R, (O.G - (q : ℝ) * YR i) ^ 2) = t ^ 2 + ∑ i ∈ T, F i := by
    rw [splitR, Yu]
    exact congrArg (t ^ 2 + ·) (sum_congr rfl fun _ hi => by rw [YT hi])
  rw [quotSum, sumz, sumzsq] at quot
  have hshift := mSubMatForm_shift (V := Fin m) (by rw [Fintype.card_fin]; omega) A q O.x O.G
  rw [Fintype.card_fin, O.hx1] at hshift
  have hcenter : O.G - (q : ℝ) / ((m : ℝ) - 1) * ∑ i, matVec A O.x i = 0 := sub_eq_zero.mpr O.hG_def
  rw [hcenter, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hshift
  change (∑ i, F i) - O.G ^ 2 + 1 ^ 2 - ∑ j, (O.x j) ^ 2 = mSubMatForm A q O.x at hshift
  have hneg : mSubMatForm A q O.x < 0 := O.hneg
  linarith [part F, part (fun j => (O.x j) ^ 2)]

/-! ### Paired signed neighborhood bounds -/

private theorem sum_matVec_swap {m : ℕ} (A : Fin m → Fin m → ℝ) (u v : Fin m → ℝ) :
    ∑ i, u i * matVec A v i = ∑ j, v j * matVec (fun i j => A j i) u j := by
  simp only [matVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- Signed vertex weights can be used on the two sides of the stationary equations.
Their residuals, tested on the actual positive minimizer and its dual, have an exact sum. -/
theorem DirectCHObstruction.paired_residual_identity {q m : ℕ} (O : DirectCHObstruction q m)
    (p r : Fin m → ℝ) :
    let A := @adjMat _ O.adj O.decAdj
    (∑ j, O.x j * ((∑ i, r i) - r j - (q : ℝ) * matVec (fun i j => A j i) p j)) +
      (∑ i, O.g i * ((∑ j, p j) - p i - (q : ℝ) * matVec A r i)) =
      mSubMatForm A q O.x * ∑ j, r j := by
  let A := @adjMat _ O.adj O.decAdj
  let At (i j : Fin m) := A j i
  let μ := mSubMatForm A q O.x
  have forward : (∑ i, p i * O.g i) + (q : ℝ) * ∑ i, p i * matVec A O.x i = (∑ i, p i) * O.G := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [O.hg_def i]; change p i * (O.G - q * matVec A O.x i) + q * (p i * matVec A O.x i) = _
    ring
  have reverse : (∑ j, r j * O.x j) + (q : ℝ) * ∑ j, r j * matVec At O.g j = (∑ j, r j) * (1 - μ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have h : (q : ℝ) * matVec At O.g j + O.x j = 1 - μ := O.hKKT j
    rw [← h]; ring
  have swap₁ : (∑ j, O.x j * matVec At p j) = ∑ i, p i * matVec A O.x i := sum_matVec_swap At O.x p
  have swap₂ : (∑ i, O.g i * matVec A r i) = ∑ j, r j * matVec At O.g j := sum_matVec_swap A O.g r
  change (∑ j, O.x j * ((∑ i, r i) - r j - (q : ℝ) * matVec At p j)) +
    (∑ i, O.g i * ((∑ j, p j) - p i - (q : ℝ) * matVec A r i)) = μ * ∑ j, r j
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    mul_left_comm (O.x _) (q : ℝ), mul_left_comm (O.g _) (q : ℝ), ← Finset.mul_sum]
  rw [O.hx1, O.hg_sum, swap₁, swap₂]
  simp_rw [mul_comm (p _) (O.g _)] at forward
  simp_rw [mul_comm (r _) (O.x _)] at reverse
  linarith

/-- A pair of signed weights with positive second total and both neighborhood bounds
excludes a direct obstruction, at every cutoff. -/
theorem DirectCHObstruction.false_of_paired_bounds {q m : ℕ} (O : DirectCHObstruction q m)
    (p r : Fin m → ℝ) (hr : 0 < ∑ j, r j)
    (hin : ∀ j, r j + (q : ℝ) * matVec (fun i j => @adjMat _ O.adj O.decAdj j i) p j ≤ ∑ k, r k)
    (hout : ∀ i, p i + (q : ℝ) * matVec (@adjMat _ O.adj O.decAdj) r i ≤ ∑ k, p k) : False := by
  have h := O.paired_residual_identity p r
  dsimp only at h
  have hleft := sum_nonneg (s := univ) fun j _ => mul_nonneg (O.hx_pos j).le (sub_nonneg.mpr (le_sub_left_of_add_le (hin j)))
  have hright := sum_nonneg (s := univ) fun i _ => mul_nonneg (O.hg_pos i).le (sub_nonneg.mpr (le_sub_left_of_add_le (hout i)))
  exact (not_lt_of_ge (h ▸ add_nonneg hleft hright)) (mul_neg_of_neg_of_pos O.hneg hr)

/-- Signed neighborhood bounds on every q-free graph give the literal conjecture. -/
theorem literal_CH_of_paired_bounds
    (h : ∀ (q m : ℕ), 3 ≤ q → q < m → ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj],
      IsQFree adj q → ∃ p r : Fin m → ℝ, 0 < ∑ j, r j ∧
        (∀ j, r j + (q : ℝ) * matVec (fun i k => adjMat adj k i) p j ≤ ∑ k, r k) ∧
        (∀ i, p i + (q : ℝ) * matVec (adjMat adj) r i ≤ ∑ k, p k)) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_no_directCHObstruction
  rintro q m ⟨O⟩
  let _ := O.decAdj
  obtain ⟨p, r, hr, hin, hout⟩ := h q m O.hq O.hm O.adj O.hfree
  exact O.false_of_paired_bounds p r hr hin hout

/-- On a copositive support the simplex minimum supplies the two weights. The outgoing
bound is equality at every vertex, including vertices of zero minimizing weight. -/
theorem paired_bounds_of_mSubMatForm_nonneg {m q : ℕ} (hm : 2 ≤ m) (A : Fin m → Fin m → ℝ)
    (hc : ∀ r ∈ simplex m, 0 ≤ mSubMatForm A q r) :
    ∃ p r : Fin m → ℝ, r ∈ simplex m ∧
      (∀ j, r j + (q : ℝ) * matVec (fun i k => A k i) p j ≤ 1) ∧
      (∀ i, p i + (q : ℝ) * matVec A r i = ∑ j, p j) := by
  classical
  let e (v i : Fin m) : ℝ := if i = v then 1 else 0
  have he (v : Fin m) : e v ∈ simplex m := ⟨fun i => by dsimp [e]; split <;> norm_num, by simp [e]⟩
  have hcont : Continuous (mSubMatForm A q) := by
    exact Continuous.comp (g := fun z : (Fin m → Fin m → ℝ) × (Fin m → ℝ) => mSubMatForm z.1 q z.2)
      (f := fun x => (A, x)) (continuous_mSubMatForm q) (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hmin⟩ := (isCompact_simplex m).exists_isMinOn (f := mSubMatForm A q) ⟨e ⟨0, by omega⟩, he _⟩ hcont.continuousOn
  let G := (q : ℝ) / ((m : ℝ) - 1) * ∑ w, matVec A r w
  let p (i : Fin m) := G - (q : ℝ) * matVec A r i
  let b (j : Fin m) := (q : ℝ) * matVec (fun i k => A k i) p j + r j
  let μ := mSubMatForm A q r
  have hd : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hp : ∑ i, p i = G := by
    simp only [p, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp [G]; field_simp [hd]; ring
  have havg : ∑ j, b j * r j = 1 - μ := by
    have hs : (∑ j, matVec (fun i k => A k i) p j * r j) = ∑ i, p i * matVec A r i := by
      simpa only [mul_comm (matVec _ _ _) (r _)] using (sum_matVec_swap A p r).symm
    have hpr (i : Fin m) : p i * matVec A r i = G * matVec A r i - (q : ℝ) * (matVec A r i) ^ 2 := by
      dsimp [p]; ring
    simp only [b, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hs]
    simp_rw [hpr, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [μ, mSubMatForm, G]; rw [Fintype.card_fin, hr.2]
    simp_rw [← sq]; ring
  refine ⟨p, r, hr, ?_, fun i => by rw [hp]; dsimp [p]; ring⟩
  intro j
  suffices hj : b j ≤ ∑ k, b k * r k by
    rw [havg] at hj
    have hμ : 0 ≤ μ := hc r hr
    dsimp [b] at hj; linarith
  by_contra! hbad
  let z (i : Fin m) := e j i - r i
  have hz : ∑ i, z i = 0 := by simp [z, Finset.sum_sub_distrib, e, hr.2]
  let L := b j - ∑ k, b k * r k
  have hL : 0 < L := sub_pos.mpr hbad
  have hdot : ∑ k, b k * z k = L := by simp [z, L, e, mul_sub, Finset.sum_sub_distrib]
  let Q := mSubMatForm A q z
  let t := min 1 (L / (|Q| + 1))
  have hden : 0 < |Q| + 1 := by positivity
  have ht : 0 < t := lt_min one_pos (div_pos hL hden)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htQ : t * Q ≤ L :=
    (mul_le_mul_of_nonneg_left (by linarith [le_abs_self Q] : Q ≤ |Q| + 1) ht.le).trans
      ((le_div_iff₀ hden).mp (min_le_right _ _))
  have hzmem : (fun i => r i + t * z i) ∈ simplex m := by
    refine ⟨fun i => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hz, hr.2]⟩
    have heq : r i + t * z i = (1 - t) * r i + t * e j i := by dsimp [z]; ring
    change 0 ≤ r i + t * z i
    rw [heq]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hr.1 i)) (mul_nonneg ht.le ((he j).1 i))
  have hstep : mSubMatForm A q r ≤ mSubMatForm A q (fun i => r i + t * z i) := hmin hzmem
  rw [mSubMatForm_tangent_expand hm A r z hr hz t] at hstep
  change μ ≤ μ - 2 * t * (∑ k, b k * z k) + t ^ 2 * Q at hstep
  rw [hdot] at hstep
  have hnon : 0 ≤ t * (t * Q - 2 * L) := by nlinarith only [hstep]
  have := nonneg_of_mul_nonneg_right hnon ht
  linarith


/-- The induction hypothesis supplies a pair on each smaller q-free graph. -/
theorem DirectCHObstruction.smaller_paired_bounds {q m k : ℕ} (O : DirectCHObstruction q m)
    (hk : 2 ≤ k) (hkm : k < m) (adj : Fin k → Fin k → Prop) [DecidableRel adj] (hf : IsQFree adj q) :
    ∃ p r : Fin k → ℝ, r ∈ simplex k ∧
      (∀ j, r j + (q : ℝ) * matVec (fun i w => adjMat adj w i) p j ≤ 1) ∧
      (∀ i, p i + (q : ℝ) * matVec (adjMat adj) r i = ∑ j, p j) :=
  paired_bounds_of_mSubMatForm_nonneg hk (adjMat adj) (O.hIH_frac k hk hkm adj hf _ (adjMat_mem_matBox adj))

/-! ### Product corrections on weighted cycles -/

/-- On an s-cycle, charge edge i by s*b_i minus the full product of the b's.
The same mass on its tail in the first distribution and its head in the second
distribution satisfies both corrected neighborhood bounds. -/
theorem cycle_product_paired_weights {s : ℕ} (hs : 0 < s) (b : Fin s → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ z ∈ simplex s, ∀ i, (1 + (s : ℝ) * b i - ∏ j, b j) * z i ≤ 1 := by
  classical
  let C := ∏ j, b j
  let d (i : Fin s) := 1 + (s : ℝ) * b i - C
  have hC : 0 ≤ C := prod_nonneg fun i _ => hb i
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  by_cases hsmall : ∃ i, d i ≤ 1
  · obtain ⟨i, hi⟩ := hsmall
    let z (j : Fin s) : ℝ := if j = i then 1 else 0
    refine ⟨z, ⟨fun j => by dsimp [z]; split <;> norm_num, by simp [z]⟩, ?_⟩
    intro j
    change d j * z j ≤ 1
    by_cases h : j = i
    · simpa [z, h] using hi
    · simp [z, h]
  push Not at hsmall
  have hd (i : Fin s) : 0 < d i := lt_trans zero_lt_one (hsmall i)
  have hbpos (i : Fin s) : 0 < b i := by
    have hi := hsmall i
    dsimp [d] at hi
    exact pos_of_mul_pos_right (by linarith : 0 < (s : ℝ) * b i) hs'.le
  let y (i : Fin s) := (d i)⁻¹
  have hy (i : Fin s) : 0 < y i := inv_pos.mpr (hd i)
  have hdy (i : Fin s) : d i * y i = 1 := mul_inv_cancel₀ (hd i).ne'
  let Z := ∑ i, y i
  have hZ : 1 ≤ Z := by
    by_contra! hlt
    let G := (C * ∏ j, y j) ^ ((s : ℝ)⁻¹)
    have hbase : 0 < C * ∏ j, y j := mul_pos (prod_pos fun i _ => hbpos i) (prod_pos fun i _ => hy i)
    have hG : 0 < G := Real.rpow_pos_of_pos hbase _
    have hGpow : G ^ s = C * ∏ j, y j := Real.rpow_inv_natCast_pow hbase.le hs.ne'
    have hless (i : Fin s) : G < b i * y i := by
      let f (j : Fin s) := (if j = i then C else 1) * y j
      have hprod : ∏ j, f j = C * ∏ j, y j := by
        dsimp only [f]; rw [prod_mul_distrib]; simp
      have hsum : ∑ j, f j = C * y i + (Z - y i) := by
        have hoff : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, y j :=
          sum_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]
        have hyall := add_sum_erase univ y (mem_univ i)
        rw [← add_sum_erase univ f (mem_univ i), hoff]
        rw [show f i = C * y i by simp [f]]; dsimp [Z]; linarith
      have hCpos : 0 < C := prod_pos fun j _ => hbpos j
      have hf (j : Fin s) : 0 < f j := by
        dsimp [f]; split <;> exact mul_pos (by positivity) (hy j)
      have hunit : (∏ j, f j / G) = 1 := by
        rw [prod_div_distrib, hprod, prod_const, card_univ, Fintype.card_fin, hGpow, div_self hbase.ne']
      have hlog := sum_le_sum (s := univ) fun j _ => Real.log_le_sub_one_of_pos (div_pos (hf j) hG)
      rw [← Real.log_prod (fun j _ => (div_pos (hf j) hG).ne'), hunit, Real.log_one,
        sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlog
      have hbound := (le_div_iff₀ hG).mp (sub_nonneg.mp hlog)
      rw [hsum] at hbound
      have he := hdy i
      dsimp only [d] at he
      exact lt_of_mul_lt_mul_left (by nlinarith only [hbound, hlt, he] : (s : ℝ) * G < s * (b i * y i)) hs'.le
    have hprod := prod_lt_prod_of_nonempty₀ (s := univ) (fun (_ : Fin s) _ => hG)
      (fun i _ => hless i) ⟨⟨0, hs⟩, mem_univ _⟩
    simp [C, prod_mul_distrib, hGpow] at hprod
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  refine ⟨fun i => y i / Z, ⟨fun i => div_nonneg (hy i).le hZpos.le, ?_⟩, ?_⟩
  · rw [← sum_div]; exact div_self hZpos.ne'
  · intro i
    change d i * (y i / Z) ≤ 1
    rw [← mul_div_assoc, hdy, div_le_one hZpos]; exact hZ

/-! ### Continuous removal of short return walks -/

private theorem hasWalk_mono {V : Type*} {D E : V → V → Prop}
    (h : ∀ i j, D i j → E i j) {k : ℕ} {a b : V} (w : hasWalk D k a b) : hasWalk E k a b := by
  induction k generalizing a with
  | zero => exact w
  | succ k ih =>
    obtain ⟨c, hac, hcb⟩ := w
    exact ⟨c, h a c hac, ih hcb⟩

/-- Split a nonempty walk at one of its lightest arcs. -/
private theorem split_at_lightest_arc {V : Type*} (A : V → V → ℝ) {D : V → V → Prop}
    {k : ℕ} {a b : V} (hk : 0 < k) (w : hasWalk D k a b) :
    ∃ u v l r, l + r + 1 = k ∧ D u v ∧
      hasWalk (fun i j => A u v ≤ A i j) l a u ∧ hasWalk (fun i j => A u v ≤ A i j) r v b := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    obtain ⟨c, hac, hcb⟩ := w
    by_cases hzero : k = 0
    · subst k
      exact ⟨a, c, 0, 0, rfl, hac, rfl, hcb⟩
    obtain ⟨u, v, l, r, hlen, huv, hpre, hsuf⟩ := ih (by omega) hcb
    by_cases hle : A a c ≤ A u v
    · refine ⟨a, c, 0, k, by omega, hac, rfl, ?_⟩
      have h1 := hasWalk_mono (fun _ _ h => le_trans hle h) hpre
      have h2 := hasWalk_mono (fun _ _ h => le_trans hle h) hsuf
      have h3 : hasWalk (fun i j => A a c ≤ A i j) (r + 1) u b := ⟨v, hle, h2⟩
      exact (show l + (r + 1) = k by omega) ▸ hasWalk_append h1 h3
    · exact ⟨u, v, l + 1, r, by omega, huv, ⟨c, le_of_not_ge hle, hpre⟩, hsuf⟩

/-- Thresholds attained by the edge and an entire return walk that closes within q steps. -/
private def shortReturnLevels {m : ℕ} (q : ℕ) (A : Fin m → Fin m → ℝ) (i j : Fin m) : Finset ℝ := by
  classical
  exact insert 0 (((univ : Finset (Fin m × Fin m)).image (fun e => A e.1 e.2)).filter fun t =>
    t ≤ A i j ∧ ∃ k < q, hasWalk (fun u v => t ≤ A u v) k j i)

private theorem zero_mem_shortReturnLevels {m : ℕ} (q : ℕ) (A : Fin m → Fin m → ℝ) (i j : Fin m) :
    0 ∈ shortReturnLevels q A i j := by classical unfold shortReturnLevels; exact mem_insert_self ..

/-- Subtract the largest bottleneck of a short closed walk through each arc. -/
def shortReturnTrim {m : ℕ} (q : ℕ) (A : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  A i j - (shortReturnLevels q A i j).max' ⟨0, zero_mem_shortReturnLevels q A i j⟩

private theorem shortReturnTrim_le_sub {m q k : ℕ} (A : Fin m → Fin m → ℝ) {i j : Fin m} {t : ℝ}
    (hk : k < q) (he : t ≤ A i j) (hw : hasWalk (fun x y => t ≤ A x y) k j i) :
    shortReturnTrim q A i j ≤ A i j - t := by
  classical
  let vals := ((univ : Finset (Fin m × Fin m)).image (fun e => A e.1 e.2)).filter (fun x => t ≤ x)
  have mem_vals {x y : Fin m} (h : t ≤ A x y) : A x y ∈ vals :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(x,y), mem_univ _, rfl⟩, h⟩
  let v := vals.min' ⟨_, mem_vals he⟩
  have hv : v ∈ vals := min'_mem _ _
  have hlev : v ∈ shortReturnLevels q A i j :=
    mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hv).1, min'_le _ _ (mem_vals he), k, hk,
      hasWalk_mono (fun _ _ h => min'_le _ _ (mem_vals h)) hw⟩)
  exact sub_le_sub_left (le_trans (mem_filter.mp hv).2 (le_max' _ _ hlev)) _

private theorem trim_floor_perturb {m : ℕ} (q : ℕ) (A B : Fin m → Fin m → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i j, A i j - δ ≤ B i j) (i j : Fin m) :
    A i j - shortReturnTrim q A i j ≤ B i j - shortReturnTrim q B i j + δ := by
  classical
  let t := (shortReturnLevels q A i j).max' ⟨0, zero_mem_shortReturnLevels q A i j⟩
  have ht : t ∈ shortReturnLevels q A i j := max'_mem _ _
  change A i j - (A i j - t) ≤ _
  rcases mem_insert.mp ht with ht | ht
  · have hB := le_max' _ 0 (zero_mem_shortReturnLevels q B i j)
    rw [ht]; unfold shortReturnTrim; linarith
  obtain ⟨he, k, hk, hw⟩ := (mem_filter.mp ht).2
  have himp (x y : Fin m) (hxy : t ≤ A x y) : t - δ ≤ B x y := (sub_le_sub_right hxy δ).trans (h x y)
  have hb := shortReturnTrim_le_sub B hk (himp i j he) (hasWalk_mono himp hw)
  linarith

/-- The short-return correction is 2-Lipschitz in the maximum entry distance. -/
theorem shortReturnTrim_lipschitz {m : ℕ} (q : ℕ) : LipschitzWith 2 (@shortReturnTrim m q) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  let δ := dist A B
  have hδ : 0 ≤ δ := dist_nonneg
  have hd (i j : Fin m) : |A i j - B i j| ≤ δ := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (A i) (B i) j).trans (dist_le_pi_dist A B i)
  have hab (i j : Fin m) : A i j - δ ≤ B i j := by linarith [(abs_le.mp (hd i j)).2]
  have hba (i j : Fin m) : B i j - δ ≤ A i j := by linarith [(abs_le.mp (hd i j)).1]
  change dist (shortReturnTrim q A) (shortReturnTrim q B) ≤ 2 * δ
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  rw [Real.dist_eq, abs_le]
  have h1 := trim_floor_perturb q A B hδ hab i j
  have h2 := trim_floor_perturb q B A hδ hba i j
  constructor <;> linarith [hab i j, hba i j]

theorem shortReturnTrim_bounds {m : ℕ} (q : ℕ) (A : Fin m → Fin m → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (i j : Fin m) : 0 ≤ shortReturnTrim q A i j ∧ shortReturnTrim q A i j ≤ A i j := by
  classical
  unfold shortReturnTrim
  constructor
  · apply sub_nonneg.mpr
    apply max'_le
    intro t ht
    rcases mem_insert.mp ht with h | h
    · simpa only [h] using hA i j
    · exact (mem_filter.mp h).2.1
  · exact sub_le_self _ (le_max' _ 0 (zero_mem_shortReturnLevels q A i j))

theorem shortReturnTrim_isQFree {m : ℕ} (q : ℕ) (A : Fin m → Fin m → ℝ) :
    IsQFree (fun i j => 0 < shortReturnTrim q A i j) q := by
  classical
  intro k hk hkq a w
  obtain ⟨u, v, l, r, hlen, huv, hpre, hsuf⟩ := split_at_lightest_arc A hk w
  have hmem : A u v ∈ shortReturnLevels q A u v := by
    apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(u,v), mem_univ _, rfl⟩, le_rfl,
      r + l, by omega, hasWalk_append hsuf hpre⟩
  exact (not_lt_of_ge (le_max' _ _ hmem)) (sub_pos.mp huv)

theorem shortReturnTrim_eq_of_isQFree {m : ℕ} (q : ℕ) (A : Fin m → Fin m → ℝ)
    (hf : IsQFree (fun i j => 0 < A i j) q) : shortReturnTrim q A = A := by
  classical
  funext i j
  unfold shortReturnTrim
  suffices h : (shortReturnLevels q A i j).max' ⟨0, zero_mem_shortReturnLevels q A i j⟩ = 0 by rw [h, sub_zero]
  apply le_antisymm _ (le_max' _ _ (zero_mem_shortReturnLevels q A i j))
  apply max'_le
  intro t ht
  rcases mem_insert.mp ht with ht | ht
  · exact ht.le
  obtain ⟨hle, k, hk, hw⟩ := (mem_filter.mp ht).2
  by_contra! hpos
  exact hf (k+1) (by omega) (by omega) i ⟨j, hpos.trans_le hle, hasWalk_mono (fun _ _ h => hpos.trans_le h) hw⟩

/-- The symmetric paired linear feasibility problem, with both weights in the simplex. -/
def SimplexPairedBounds {m : ℕ} (W : Fin m → Fin m → ℝ) : Prop :=
  ∃ u ∈ simplex m, ∃ v ∈ simplex m,
    (∀ j, matVec (fun i k => W k i) u j + v j ≤ 1) ∧ (∀ i, matVec W v i + u i ≤ 1)

theorem SimplexPairedBounds.mono {m : ℕ} {B W : Fin m → Fin m → ℝ} (h : SimplexPairedBounds W)
    (hle : ∀ i j, B i j ≤ W i j) : SimplexPairedBounds B := by
  obtain ⟨u, hu, v, hv, hx, hy⟩ := h
  exact ⟨u, hu, v, hv, fun j => (add_le_add_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hle i j) (hu.1 i)) _).trans (hx j),
    fun i => (add_le_add_left (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hle i j) (hv.1 j)) _).trans (hy i)⟩

/-- The continuous trimmed statement and the binary q-free statement are equivalent. -/
theorem shortReturnTrim_paired_iff (q m : ℕ) :
    (∀ A : Fin m → Fin m → ℝ, (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      SimplexPairedBounds (fun i j => (q : ℝ) * shortReturnTrim q A i j)) ↔
    (∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
      SimplexPairedBounds (fun i j => (q : ℝ) * adjMat D i j)) := by
  classical
  constructor
  · intro h D _ hf
    have hpos : (fun i j => 0 < adjMat D i j) = D := by
      funext i j; apply propext; by_cases hd : D i j <;> simp [adjMat, hd]
    have hfix := shortReturnTrim_eq_of_isQFree q (adjMat D) (by rw [hpos]; exact hf)
    simpa only [hfix] using h (adjMat D) (fun i j => by unfold adjMat; split <;> norm_num)
  · intro h A hA
    let D (i j : Fin m) := 0 < shortReturnTrim q A i j
    apply (h D (shortReturnTrim_isQFree q A)).mono
    intro i j
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    have hb := shortReturnTrim_bounds q A (fun i j => (hA i j).1) i j
    by_cases hd : D i j
    · simpa [adjMat, hd] using hb.2.trans (hA i j).2
    · have hz : shortReturnTrim q A i j = 0 := le_antisymm (le_of_not_gt hd) hb.1
      simp [adjMat, hd, hz]

/-- Through order q the trimmed LP is unconditional for every nonnegative matrix. -/
theorem shortReturnTrim_paired_of_order_le {q m : ℕ} (hm : 0 < m) (hmq : m ≤ q)
    (A : Fin m → Fin m → ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    SimplexPairedBounds (fun i j => (q : ℝ) * shortReturnTrim q A i j) := by
  classical
  have hf := shortReturnTrim_isQFree q A
  obtain ⟨sink, hsink⟩ := exists_sink_of_isQFree hm hmq hf
  obtain ⟨src, hsrc⟩ := exists_sink_of_isQFree hm hmq (isQFree_revAdj hf)
  have hs (j : Fin m) : shortReturnTrim q A sink j = 0 :=
    le_antisymm (le_of_not_gt (hsink j)) (shortReturnTrim_bounds q A hA sink j).1
  have ht (i : Fin m) : shortReturnTrim q A i src = 0 :=
    le_antisymm (le_of_not_gt (hsrc i)) (shortReturnTrim_bounds q A hA i src).1
  let e (i j : Fin m) : ℝ := if j = i then 1 else 0
  have he (i : Fin m) : e i ∈ simplex m := ⟨fun j => by dsimp [e]; split <;> norm_num, by simp [e]⟩
  refine ⟨e sink, he _, e src, he _, ?_, ?_⟩
  · intro j
    by_cases hj : j = src <;> simp [matVec, e, hs, hj]
  · intro i
    by_cases hi : i = sink <;> simp [matVec, e, ht, hi]

/-- Universal feasibility of the trimmed continuous LP suffices for literal CH. -/
theorem literal_CH_of_shortReturnTrim_paired
    (h : ∀ q m : ℕ, 3 ≤ q → q < m → ∀ A : Fin m → Fin m → ℝ, (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      SimplexPairedBounds (fun i j => (q : ℝ) * shortReturnTrim q A i j)) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_paired_bounds
  intro q m hq hm D _ hf
  obtain ⟨u, hu, v, hv, hin, hout⟩ := (shortReturnTrim_paired_iff q m).mp (h q m hq hm) D hf
  refine ⟨u, v, by rw [hv.2]; exact zero_lt_one, ?_, ?_⟩
  · intro j
    rw [hv.2, add_comm]
    simpa only [matVec, mul_assoc, ← Finset.mul_sum] using hin j
  · intro i
    rw [hu.2, add_comm]
    simpa only [matVec, mul_assoc, ← Finset.mul_sum] using hout i

/-- On a binary support the one-sided inequality tests the incoming load of one probability vector. -/
def OneSidedBounds {m : ℕ} (q : ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D] : Prop :=
  ∃ u ∈ simplex m, ∀ j, u j + (q : ℝ) * matVec (fun j i => adjMat D i j) u j ≤ 1

/-- Summing the one-sided certificate forces strict slack in the minimum-degree bound. -/
theorem short_cycle_of_oneSided {n r q : ℕ} {G : CH.Digraph}
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r) (hnq : n ≤ q * r)
    (h : IsQFree (chAdj G n) q → OneSidedBounds q (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n q := by
  classical
  by_contra hno
  obtain ⟨u, hu, hc⟩ := h (ch_noCycle_to_isQFree hloop hno)
  let D := chAdj G n
  have hsum : (∑ j, matVec (fun j i => adjMat D i j) u j) =
      ∑ i, ((outN D i).card : ℝ) * u i := by
    simp only [matVec]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    congr 1
    dsimp [adjMat]; rw [Finset.sum_boole]; rfl
  have hdeg : (r : ℝ) ≤ ∑ i, ((outN D i).card : ℝ) * u i := calc
    (r : ℝ) = ∑ i, (r : ℝ) * u i := by rw [← Finset.mul_sum, hu.2, mul_one]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast ch_minOutdeg_to_finset_card hmin i) (hu.1 i)
  have hs := Finset.sum_le_sum (s := univ) (fun j _ => hc j)
  change (∑ j, (u j + (q : ℝ) * matVec (fun j i => adjMat D i j) u j)) ≤ ∑ _ : Fin n, (1 : ℝ) at hs
  rw [sum_add_distrib, ← Finset.mul_sum, hu.2, hsum] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hnq' : (n : ℝ) ≤ (q : ℝ) * r := by exact_mod_cast hnq
  linarith [mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

theorem literal_CH_of_oneSidedBounds
    (h : ∀ q m : ℕ, 3 ≤ q → 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D q → OneSidedBounds q D) : CH.CaccettaHaggkvistConjecture := by
  intro n r G hn hr hloop hmin
  by_cases hle : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle
  have hq : 3 ≤ CH.ceilDiv n r := by
    dsimp [CH.ceilDiv]; exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hnq : n ≤ CH.ceilDiv n r * r := by
    dsimp [CH.ceilDiv]
    have hdiv := Nat.div_add_mod (n + r - 1) r
    rw [mul_comm] at hdiv
    have hmod := Nat.mod_lt (n + r - 1) hr
    omega
  exact short_cycle_of_oneSided hloop hmin hnq (h _ _ hq hn _)

/-- Replace vertex i by a cyclic block of order q wᵢ. Outgoing arcs reach whole successor blocks
and the next wᵢ − 1 positions in the same block. Blocks of weight zero are empty. -/
def cyclicBlockOut {m : ℕ} (q : ℕ) (w : Fin m → ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D]
    (v : Σ i, Fin (q * w i)) : Finset (Σ i, Fin (q * w i)) :=
  (outN D v.1).sigma (fun _ => univ) ∪
    (range (w v.1 - 1)).image (fun s => ⟨v.1, ⟨(v.2.val + (s + 1)) % (q * w v.1),
      Nat.mod_lt _ (Nat.zero_lt_of_lt v.2.isLt)⟩⟩)

theorem cyclicBlockOut_card {m q : ℕ} (w : Fin m → ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D]
    (v : Σ i, Fin (q * w i)) (hloop : ¬ D v.1 v.1) :
    (cyclicBlockOut q w D v).card = q * (∑ i ∈ outN D v.1, w i) + (w v.1 - 1) := by
  classical
  obtain ⟨i, a⟩ := v
  have hp : 0 < q * w i := Nat.zero_lt_of_lt a.isLt
  have hw : w i ≤ q * w i := by
    have : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hp
    simpa using Nat.mul_le_mul_right (w i) this
  unfold cyclicBlockOut
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_sigma, Finset.card_image_of_injOn]
    · simp [Finset.mul_sum]
    · intro s hs t ht heq
      simp only [mem_coe, mem_range] at hs ht
      have hst := congrArg (fun z : Σ j, Fin (q * w j) => z.2.val) heq
      change (a.val + (s + 1)) % (q * w i) = (a.val + (t + 1)) % (q * w i) at hst
      have he := (Nat.ModEq.add_left_cancel' a.val hst).eq_of_lt_of_lt (by omega) (by omega)
      omega
  · refine Finset.disjoint_left.mpr ?_
    intro z hz1 hz2
    obtain ⟨s, _, rfl⟩ := mem_image.mp hz2
    exact hloop (mem_outN.mp (mem_sigma.mp hz1).1)

/-- A lifted walk either projects to a nonempty base walk or stays in one block.
In the latter case L counts its total forward displacement. -/
private theorem cyclicBlock_walk {m q : ℕ} (w : Fin m → ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D]
    {k : ℕ} {v z : Σ i, Fin (q * w i)}
    (h : hasWalk (fun a b => b ∈ cyclicBlockOut q w D a) k v z) :
    (∃ l, 1 ≤ l ∧ l ≤ k ∧ hasWalk D l v.1 z.1) ∨
    (v.1 = z.1 ∧ ∃ L, k ≤ L ∧ L ≤ k * (w v.1 - 1) ∧ v.2.val + L ≡ z.2.val [MOD q * w v.1]) := by
  induction k generalizing v with
  | zero =>
    change v = z at h
    subst v
    exact Or.inr ⟨rfl, 0, by simp, by simp, by simp [Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨b, hfirst, hrest⟩ := h
    rcases mem_union.mp hfirst with hext | hint
    · have he := mem_outN.mp (mem_sigma.mp hext).1
      rcases ih hrest with ⟨l, _, hl, hp⟩ | ⟨hb, _⟩
      · exact Or.inl ⟨l + 1, by omega, by omega, b.1, he, hp⟩
      · exact Or.inl ⟨1, by omega, by omega, b.1, he, hb⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hint
      simp only [mem_range] at hs
      rcases ih hrest with ⟨l, hl, hk, hp⟩ | ⟨hb, L, hk, hL, hp⟩
      · exact Or.inl ⟨l, hl, by omega, hp⟩
      · refine Or.inr ⟨hb, s + 1 + L, by omega, ?_, ?_⟩
        · rw [Nat.succ_mul]
          dsimp only at hL
          omega
        · have hh := ((Nat.mod_modEq (v.2.val + (s + 1)) (q * w v.1)).symm.add_right L).trans hp
          simpa only [Nat.add_assoc] using hh

theorem cyclicBlock_isQFree {m q : ℕ} (w : Fin m → ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D]
    (hf : IsQFree D q) : IsQFree (fun a b => b ∈ cyclicBlockOut q w D a) q := by
  intro k hk hkq v h
  rcases cyclicBlock_walk w D h with ⟨l, hl, hlk, hw⟩ | ⟨_, L, hkL, hL, hmod⟩
  · exact hf l hl (hlk.trans hkq) v.1 hw
  · have hp : 0 < q * w v.1 := Nat.zero_lt_of_lt v.2.isLt
    have hq : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hp
    have hw : 0 < w v.1 := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hp
    have heq : w v.1 - 1 + 1 = w v.1 := by omega
    have hlt : L < q * w v.1 := calc
      L ≤ q * (w v.1 - 1) := hL.trans (Nat.mul_le_mul_right _ hkq)
      _ < q * w v.1 := Nat.mul_lt_mul_of_pos_left (by omega) hq
    have hz : L ≡ 0 [MOD q * w v.1] := Nat.ModEq.add_left_cancel' v.2.val (by simpa using hmod)
    have := hz.eq_of_lt_of_lt hlt hp
    omega


private theorem walk_of_cycle_edges {V : Type*} (D : V → V → Prop) (G : CH.Digraph) (f : ℕ → V)
    (he : ∀ i j, G i j = true → D (f i) (f j)) (rest : List ℕ) (prev target : ℕ)
    (hp : CH.EdgesFrom G prev rest) (hc : G (rest.getLastD prev) target = true) :
    hasWalk D (rest.length + 1) (f prev) (f target) := by
  induction rest generalizing prev with
  | nil => exact ⟨f target, he _ _ hc, rfl⟩
  | cons b rest ih =>
    exact ⟨f b, he _ _ hp.1, ih b hp.2 (by simpa only [List.getLastD_cons] using hc)⟩

/-- On any finite vertex type a q-free graph of order qr and minimum outdegree r
gives a counterexample to literal CH. -/
private theorem not_CH_of_free_regular_threshold {V : Type*} [Fintype V] (D : V → V → Prop)
    [DecidableRel D] {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : Fintype.card V = q * r)
    (hf : IsQFree D q) (hdeg : ∀ v, r ≤ (outN D v).card) : ¬ CH.CaccettaHaggkvistConjecture := by
  classical
  intro ch
  let n := Fintype.card V
  have hn : 0 < n := by change 0 < Fintype.card V; rw [hc]; exact Nat.mul_pos hq hr
  let e := Fintype.equivFin V
  let f (i : ℕ) := e.symm (if h : i < n then ⟨i, h⟩ else ⟨0, hn⟩)
  let G : CH.Digraph := fun i j => decide (D (f i) (f j))
  have he (i j) : G i j = true → D (f i) (f j) := of_decide_eq_true
  have hloop : CH.Loopless G n := by
    intro i _
    have hne : ¬ D (f i) (f i) := fun h => hf 1 (by decide) hq (f i) ⟨f i, h, rfl⟩
    simp [G, hne]
  have hmin : CH.MinOutdegreeAtLeast G n r := by
    intro i _
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (hdeg (f i))
    let heads := s.image (fun v => (e v).val)
    refine ⟨heads.toList, ?_, heads.nodup_toList, ?_⟩
    · rw [Finset.length_toList, show heads = s.image (fun v => (e v).val) from rfl, Finset.card_image_of_injective _
        (show Function.Injective (fun v => (e v).val) from Fin.val_injective.comp e.injective)]; exact hcard
    · intro j hj
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hj)
      have hb : (e v).val < n := (e v).isLt
      have hfv : f (e v).val = v := by simp [f, hb]
      refine ⟨hb, decide_eq_true ?_⟩
      rw [hfv]; exact mem_outN.mp (hs hv)
  obtain ⟨cycle, hh, hlen⟩ := ch n r G hn hr hloop hmin
  have hq' : CH.ceilDiv n r ≤ q := by
    apply (Nat.div_le_iff_le_mul_add_pred hr).mpr
    change Fintype.card V + r - 1 ≤ r * q + (r - 1)
    rw [hc, Nat.mul_comm r q]; omega
  cases cycle with
  | nil => exact hh.elim
  | cons a rest =>
    exact hf (rest.length + 1) (by omega) (hlen.trans hq') (f a)
      (walk_of_cycle_edges D G f he rest a a hh.2.2.2.1 hh.2.2.2.2)

/-- Integer weights violating the one-sided dual on every positive block disprove literal CH. -/
theorem not_literal_CH_of_oneSided_integer_dual {m q : ℕ} (hq : 0 < q)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (hf : IsQFree D q)
    (w : Fin m → ℕ) (hS : 0 < ∑ i, w i)
    (hbad : ∀ i, 0 < w i → (∑ j, w j) < w i + q * ∑ j ∈ outN D i, w j) :
    ¬ CH.CaccettaHaggkvistConjecture := by
  classical
  let E (a b : Σ i, Fin (q * w i)) := b ∈ cyclicBlockOut q w D a
  apply not_CH_of_free_regular_threshold E hq hS
  · simp [Fintype.card_sigma, Finset.mul_sum]
  · exact cyclicBlock_isQFree w D hf
  · intro v
    have hset : outN E v = cyclicBlockOut q w D v := by ext b; simp [mem_outN, E]
    have hloop : ¬ D v.1 v.1 := fun h => hf 1 (by decide) hq v.1 ⟨v.1, h, rfl⟩
    rw [hset, cyclicBlockOut_card w D v hloop]
    have hp : 0 < w v.1 := by
      by_contra! hz
      have ha := v.2.isLt
      simp [Nat.eq_zero_of_le_zero hz] at ha
    have := hbad v.1 hp
    omega

/-- Literal CH is equivalent to the integer one-sided inequality on the positive support.
For the converse, unit weights on an ordinary counterexample already violate it. -/
theorem literal_CH_iff_oneSided_integer :
    CH.CaccettaHaggkvistConjecture ↔ ∀ q m : ℕ, 3 ≤ q →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
      ∀ w : Fin m → ℕ, 0 < ∑ i, w i → ∃ i, 0 < w i ∧
        w i + q * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  constructor
  · intro h q m hq D _ hf w hS
    by_contra! hbad
    exact not_literal_CH_of_oneSided_integer_dual (by omega) D hf w hS hbad h
  · intro h n r G hn hr hloop hmin
    by_cases hle : n ≤ 2 * r
    · exact ch_q_le_two hn hr hloop hmin hle
    by_contra hno
    let q := CH.ceilDiv n r
    have hq : 3 ≤ q := by
      dsimp [q, CH.ceilDiv]; exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
    have hnq : n ≤ q * r := by
      dsimp [q, CH.ceilDiv]
      have hdiv := Nat.div_add_mod (n + r - 1) r
      rw [mul_comm] at hdiv
      have hmod := Nat.mod_lt (n + r - 1) hr
      omega
    obtain ⟨i, _, hi⟩ := h q n hq (chAdj G n) (ch_noCycle_to_isQFree hloop hno)
      (fun _ => 1) (by simpa using hn)
    change 1 + q * (∑ _j ∈ outN (chAdj G n) i, (1 : ℕ)) ≤ ∑ _ : Fin n, (1 : ℕ) at hi
    simp at hi
    have := Nat.mul_le_mul_left q (ch_minOutdeg_to_finset_card hmin i)
    omega


/-- The outgoing load from i into a specified vertex set. -/
def headWeight {m : ℕ} (D : Fin m → Fin m → Prop) [DecidableRel D]
    (w : Fin m → ℕ) (i : Fin m) (U : Finset (Fin m)) : ℕ :=
  ∑ j ∈ U, if D i j then w j else 0

/-- A child that pays each retained vertex's own outgoing load across the cut
transports its one-sided witness at the same vertex. -/
theorem lift_oneSided_vertex_of_cut {m q : ℕ} (D : Fin m → Fin m → Prop) [DecidableRel D]
    (w : Fin m → ℕ) {S U : Finset (Fin m)} (hSU : S ⊆ U) (i : Fin m)
    (hchild : w i + q * headWeight D w i S ≤ ∑ j ∈ S, w j)
    (hexit : q * headWeight D w i (U \ S) ≤ ∑ j ∈ U \ S, w j) :
    w i + q * headWeight D w i U ≤ ∑ j ∈ U, w j := by
  have hheads := Finset.sum_sdiff (f := fun j => if D i j then w j else 0) hSU
  have hmass := Finset.sum_sdiff (f := w) hSU
  unfold headWeight at *
  rw [← hheads, Nat.mul_add, ← hmass]
  omega

/-- Each positive weighted induced graph of order at least two contains a proper child
whose removed mass covers all retained vertices' exit loads. -/
def HasOneSidedCut (q : ℕ) : Prop :=
  ∀ (m : ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
  ∀ (w : Fin m → ℕ) (U : Finset (Fin m)), (∀ i ∈ U, 0 < w i) → 1 < U.card →
    ∃ S ⊂ U, S.Nonempty ∧ ∀ i ∈ S, q * headWeight D w i (U \ S) ≤ ∑ j ∈ U \ S, w j

theorem oneSided_vertex_of_exitCuts {q m : ℕ} (hq : 0 < q) (h : HasOneSidedCut q)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (hf : IsQFree D q) (w : Fin m → ℕ)
    (U : Finset (Fin m)) (hn : U.Nonempty) (hp : ∀ i ∈ U, 0 < w i) :
    ∃ i ∈ U, w i + q * headWeight D w i U ≤ ∑ j ∈ U, w j := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hcard : 1 < U.card
    · obtain ⟨S, hs, hne, hb⟩ := h m D hf w U hp hcard
      obtain ⟨i, hi, hv⟩ := ih S hs hne (fun i hi => hp i (hs.le hi))
      exact ⟨i, hs.le hi, lift_oneSided_vertex_of_cut D w hs.le i hv (hb i hi)⟩
    · have hpos := Finset.card_pos.mpr hn
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
      have hloop : ¬ D u u := fun he => hf 1 (by decide) hq u ⟨u, he, rfl⟩
      exact ⟨u, by simp, by simp [headWeight, hloop]⟩

theorem literal_CH_iff_exitCuts :
    CH.CaccettaHaggkvistConjecture ↔ ∀ q : ℕ, 3 ≤ q → HasOneSidedCut q := by
  classical
  rw [literal_CH_iff_oneSided_integer]
  constructor
  · intro h q hq m D _ hf w U hp hc
    let wr (i : Fin m) := if i ∈ U then w i else 0
    have hmass : ∑ i, wr i = ∑ i ∈ U, w i := by simp [wr]
    have hpos : 0 < ∑ i, wr i := by
      rw [hmass]; exact Finset.sum_pos (fun i hi => hp i hi) (Finset.card_pos.mp (by omega))
    obtain ⟨i, hi, hv⟩ := h q m hq D hf wr hpos
    have hiU : i ∈ U := by by_contra hn; simp [wr, hn] at hi
    have hloop : ¬ D i i := fun he => hf 1 (by decide) (by omega) i ⟨i, he, rfl⟩
    have hrow : (∑ j ∈ outN D i, wr j) = headWeight D w i (U \ {i}) := by
      unfold headWeight
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, mem_outN, mem_sdiff, mem_singleton]
      by_cases hji : j = i
      · subst j; simp [hloop]
      · tauto
    have hsum := Finset.sum_sdiff (f := w) (show {i} ⊆ U by simpa using hiU)
    rw [hmass, hrow] at hv
    simp [wr, hiU] at hv
    refine ⟨{i}, Finset.ssubset_iff_subset_ne.mpr ⟨by simpa using hiU, ?_⟩, by simp, ?_⟩
    · intro heq; have := congrArg Finset.card heq; simp at this; omega
    · intro j hj; obtain rfl := mem_singleton.mp hj
      simp only [sum_singleton] at hsum
      omega
  · intro h q m hq D _ hf w htotal
    let U := univ.filter (fun i => 0 < w i)
    have hmass : ∑ i ∈ U, w i = ∑ i, w i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_contra! hp; exact hi (by simp [U, Nat.pos_of_ne_zero hp])
    have hne : U.Nonempty := by
      by_contra! he
      simp [he] at hmass
      omega
    obtain ⟨i, hi, hb⟩ := oneSided_vertex_of_exitCuts (by omega) (h q hq) D hf w U hne
      (fun j hj => (Finset.mem_filter.mp hj).2)
    have hr : headWeight D w i U = ∑ j ∈ outN D i, w j := by
      unfold headWeight
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro j hj; exact mem_outN.mpr (Finset.mem_filter.mp hj).2
      · intro j hj hex
        by_contra! hp
        exact hex (Finset.mem_filter.mpr ⟨by simp [U, Nat.pos_of_ne_zero hp], mem_outN.mp hj⟩)
    exact ⟨i, (Finset.mem_filter.mp hi).2, hmass ▸ hr ▸ hb⟩

/-- A directed separator pays the cut when the vertices hidden from the child
carry at least q − 1 times the weight of the separating vertices. -/
theorem exit_bound_of_separator {m q : ℕ} (hq : 0 < q)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℕ)
    {S U Y : Finset (Fin m)} (hy : Y ⊆ U \ S) (i : Fin m)
    (hmiss : ∀ j ∈ Y, ¬ D i j)
    (hprice : (q - 1) * (∑ j ∈ (U \ S) \ Y, w j) ≤ ∑ j ∈ Y, w j) :
    q * headWeight D w i (U \ S) ≤ ∑ j ∈ U \ S, w j := by
  classical
  have hrow : headWeight D w i (U \ S) ≤ ∑ j ∈ (U \ S) \ Y, w j := by
    unfold headWeight
    rw [← Finset.sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨h₁, fun h => hmiss j h h₂⟩
    · intro j _ _; exact Nat.zero_le _
  have hsum := Finset.sum_sdiff (f := w) hy
  calc q * headWeight D w i (U \ S) ≤ q * ∑ j ∈ (U \ S) \ Y, w j := Nat.mul_le_mul_left _ hrow
    _ = (q - 1) * (∑ j ∈ (U \ S) \ Y, w j) + (∑ j ∈ (U \ S) \ Y, w j) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    _ ≤ ∑ j ∈ U \ S, w j := by omega

/-- A supply of directed separators on induced sets suffices at every cutoff. -/
theorem literal_CH_of_weighted_separators
    (h : ∀ q m : ℕ, 3 ≤ q → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
      ∀ (w : Fin m → ℕ) (U : Finset (Fin m)), (∀ i ∈ U, 0 < w i) → 1 < U.card →
        ∃ S ⊂ U, S.Nonempty ∧ ∃ Y ⊆ U \ S, (∀ i ∈ S, ∀ j ∈ Y, ¬ D i j) ∧
          (q - 1) * (∑ j ∈ (U \ S) \ Y, w j) ≤ ∑ j ∈ Y, w j) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_iff_exitCuts.mpr
  intro q hq m D _ hf w U hp hc
  obtain ⟨S, hs, hn, Y, hy, hm, hb⟩ := h q m hq D hf w U hp hc
  exact ⟨S, hs, hn, fun i hi => exit_bound_of_separator (by omega) D w hy i (hm i hi) hb⟩


/-- Union of layers 2 through t+1. The supplied sequence starts at the second layer. -/
def laterLayerUnion {V : Type*} [DecidableEq V] (layers : ℕ → Finset V) : ℕ → Finset V
  | 0 => ∅
  | t + 1 => laterLayerUnion layers t ∪ layers t

/-- Expanding the two opposite coordinates by complementary prefix lengths leaves an
exact credit from first-layer vertices that no later layer has yet reached. -/
theorem layer_prefix_accounting {V : Type*} [DecidableEq V] (first : Finset V)
    (layers : ℕ → Finset V) (t : ℕ) :
    (∑ j ∈ range t, (((laterLayerUnion layers (j + 1)).card : ℤ) -
      (first ∪ laterLayerUnion layers j).card)) +
    (∑ j ∈ range t, ((first \ laterLayerUnion layers (j + 1)).card : ℤ)) =
      ((first ∪ laterLayerUnion layers t).card : ℤ) - first.card := by
  induction t with
  | zero => simp [laterLayerUnion]
  | succ t ih =>
    rw [sum_range_succ, sum_range_succ]
    let L := laterLayerUnion layers (t + 1)
    have heq : (first \ L) ∪ L = first ∪ L := by ext i; simp
    have hd : Disjoint (first \ L) L := Finset.disjoint_sdiff.symm
    have hc := Finset.card_union_of_disjoint hd
    rw [heq] at hc
    change _ = ((first ∪ L).card : ℤ) - first.card
    change (∑ j ∈ range t, _) + ((L.card : ℤ) - _) +
      ((∑ j ∈ range t, _) + ((first \ L).card : ℤ)) = _
    omega

/-- Sorting two compatible selections by intersection and union preserves compatibility
for every symmetric conflict relation, including all positive path splits up to q. -/
theorem uncross_compatible {α : Type*} [DecidableEq α] (C : α → α → Prop)
    (hs : ∀ a b, C a b → C b a) (P Q : Finset α)
    (hc : ∀ a ∈ P, ∀ b ∈ Q, ¬ C a b) :
    ∀ a ∈ P ∩ Q, ∀ b ∈ P ∪ Q, ¬ C a b := by
  intro a ha b hb hab
  rcases mem_union.mp hb with hp | hq
  · exact hc b hp a (mem_inter.mp ha).2 (hs a b hab)
  · exact hc a (mem_inter.mp ha).1 b hq hab

/-- The saved first-image cost is exactly the number of common heads reached
on both sides without a supplier in the intersection. -/
theorem uncross_image_accounting {V W : Type*} [DecidableEq V] [DecidableEq W]
    (heads : V → Finset W) (P Q : Finset V) :
    ((P ∩ Q).biUnion heads).card + ((P ∪ Q).biUnion heads).card +
      (((P.biUnion heads) ∩ (Q.biUnion heads)) \ ((P ∩ Q).biUnion heads)).card =
      (P.biUnion heads).card + (Q.biUnion heads).card := by
  have hu : (P ∪ Q).biUnion heads = (P.biUnion heads) ∪ (Q.biUnion heads) := by
    ext i
    simp only [mem_biUnion, mem_union]
    grind
  have hsub : (P ∩ Q).biUnion heads ⊆ P.biUnion heads ∩ Q.biUnion heads := by
    intro i hi
    obtain ⟨v, hv, he⟩ := mem_biUnion.mp hi
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, he⟩,
      mem_biUnion.mpr ⟨v, (mem_inter.mp hv).2, he⟩⟩
  rw [hu]
  have hc := card_sdiff_add_card_eq_card hsub
  have hi := card_union_add_card_inter (P.biUnion heads) (Q.biUnion heads)
  omega

private theorem lift_positive_base_walk {m q : ℕ} (w : Fin m → ℕ)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (p : ∀ i, Fin (q * w i))
    {k : ℕ} {a b : Σ i, Fin (q * w i)} (hk : 0 < k) (h : hasWalk D k a.1 b.1) :
    hasWalk (fun x y => y ∈ cyclicBlockOut q w D x) k a b := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    obtain ⟨z, haz, hzb⟩ := h
    cases k with
    | zero =>
      change z = b.1 at hzb
      exact ⟨b, mem_union_left _ (mem_sigma.mpr ⟨mem_outN.mpr (hzb ▸ haz), mem_univ _⟩), rfl⟩
    | succ k =>
      let c : Σ i, Fin (q * w i) := ⟨z, p z⟩
      exact ⟨c, mem_union_left _ (mem_sigma.mpr ⟨mem_outN.mpr haz, mem_univ _⟩),
        ih (a := c) (by omega) hzb⟩

/-- The opposite diagonal excludes every foreign block from an eligible line
when the base has directed diameter at most q. -/
theorem cyclicBlock_eligible_same_fiber {m q : ℕ} (hq : 2 ≤ q) (w : Fin m → ℕ)
    (hw : ∀ i, 2 ≤ w i) (D : Fin m → Fin m → Prop) [DecidableRel D]
    (hd : ∀ i j, ∃ k ≤ q, hasWalk D k i j) (a b : Σ i, Fin (q * w i))
    (he : ∀ k, 2 ≤ k → k ≤ q → ¬ hasWalk (fun x y => y ∈ cyclicBlockOut q w D x) k a b) :
    a.1 = b.1 := by
  by_contra hn
  let p (i : Fin m) : Fin (q * w i) := ⟨0, Nat.mul_pos (by omega) (by have := hw i; omega)⟩
  obtain ⟨k, hk, path⟩ := hd a.1 b.1
  cases k with
  | zero => exact hn path
  | succ k =>
    by_cases h : 0 < k
    · exact he _ (by omega) hk (lift_positive_base_walk w D p (by omega) path)
    · obtain rfl : k = 0 := by omega
      let c : Σ i, Fin (q * w i) := ⟨a.1, ⟨(a.2.val + (0 + 1)) % (q * w a.1),
        Nat.mod_lt _ (Nat.zero_lt_of_lt a.2.isLt)⟩⟩
      have hac : c ∈ cyclicBlockOut q w D a := by
        apply mem_union_right
        exact mem_image.mpr ⟨0, mem_range.mpr (by have := hw a.1; omega), rfl⟩
      exact he 2 (by omega) hq ⟨c, hac, lift_positive_base_walk w D p (a := c) (b := b) (by decide : 0 < 1) path⟩

section
open Fin.NatCast

private def nextSpan {b : ℕ} [NeZero b] (S : Finset (Fin b)) : ℕ → Finset (Fin b)
  | 0 => S
  | k + 1 => nextSpan S k ∪ (nextSpan S k).image (· + 1)

private theorem span_size {b : ℕ} [NeZero b] (S : Finset (Fin b)) (hn : S.Nonempty) (k : ℕ) :
    min b (S.card + k) ≤ (nextSpan S k).card := by
  induction k with
  | zero => simp [nextSpan]
  | succ k ih =>
    let T := nextSpan S k
    have hpos : 0 < T.card := lt_of_lt_of_le (lt_min (NeZero.pos b) (by have := card_pos.mpr hn; omega)) ih
    have hsub : T ⊆ nextSpan S (k + 1) := subset_union_left
    by_cases ht : T = univ
    · have hc : T.card = b := by rw [ht]; simp
      exact (min_le_left ..).trans (hc.ge.trans (card_le_card hsub))
    have grow : T ⊂ nextSpan S (k + 1) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro eqn
      have step (i : Fin b) (hi : i ∈ T) : i + 1 ∈ T := by
        rw [eqn]
        exact mem_union_right _ (mem_image.mpr ⟨i, hi, rfl⟩)
      obtain ⟨a,ha⟩ := card_pos.mp hpos
      have allSteps (d : ℕ) : a + (d : Fin b) ∈ T := by
        induction d with
        | zero => simpa using ha
        | succ d ih => simpa only [Nat.cast_succ, ← add_assoc] using step _ ih
      apply ht
      apply eq_univ_of_forall
      intro v
      simpa using allSteps (v - a).val
    have lt := card_lt_card grow
    change min b (S.card + k) ≤ T.card at ih
    omega

private theorem in_span {b : ℕ} [NeZero b] (S : Finset (Fin b)) {k : ℕ} {v : Fin b}
    (hv : v ∈ nextSpan S k) : ∃ a ∈ S, ∃ t ≤ k, v = a + (t : Fin b) := by
  induction k generalizing v with
  | zero => exact ⟨v, hv, 0, by omega, by simp⟩
  | succ k ih =>
    rcases mem_union.mp hv with h | h
    · obtain ⟨a, ha, t, ht, he⟩ := ih h
      exact ⟨a, ha, t, by omega, he⟩
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      obtain ⟨a, ha, t, ht, rfl⟩ := ih hz
      exact ⟨a, ha, t+1, by omega, by simp [add_assoc]⟩

/-- A nonempty set in a cyclic block reaches at least min(b, |S| + d - 1)
positions using the positive steps through d. -/
theorem cyclicInterval_image_card {b d : ℕ} [NeZero b] (hd : 0 < d)
    (S : Finset (Fin b)) (hn : S.Nonempty) :
    min b (S.card + (d-1)) ≤
    (S.biUnion (fun a => (range d).image (fun t => a + ((t+1 : ℕ) : Fin b)))).card := by
  let T := nextSpan S (d-1)
  have sub : T.image (· + 1) ⊆
      S.biUnion (fun a => (range d).image (fun t => a + ((t+1 : ℕ) : Fin b))) := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    obtain ⟨a,ha,t,ht,rfl⟩ := in_span S hz
    exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨t, mem_range.mpr (by omega), by simp [add_assoc]⟩⟩
  have eqc : (T.image (· + 1)).card = T.card := card_image_of_injective _ (add_left_injective 1)
  exact (span_size S hn _).trans (eqc ▸ card_le_card sub)

/-- On a lift of a diameter-q base, every eligible rooted line has score
at most the singleton root's score. The statement cancels the common order n. -/
theorem cyclicBlock_line_le_singleton {m q : ℕ} (hq : 2 ≤ q) (w : Fin m → ℕ)
    (hw : ∀ i, 2 ≤ w i) (D : Fin m → Fin m → Prop) [DecidableRel D]
    (hf : IsQFree D q) (hd : ∀ i j, ∃ k ≤ q, hasWalk D k i j)
    (b : Σ i, Fin (q * w i)) (S : Finset (Σ i, Fin (q * w i))) (hb : b ∈ S)
    (he : ∀ a ∈ S, ∀ k, 2 ≤ k → k ≤ q →
      ¬ hasWalk (fun x y => y ∈ cyclicBlockOut q w D x) k a b) :
    (q - 1) * S.card + q * (cyclicBlockOut q w D b).card ≤
      (q - 1) + q * (S.biUnion (cyclicBlockOut q w D)).card := by
  classical
  obtain ⟨i, z⟩ := b
  have hi := hw i
  have hp : 0 < q * w i := Nat.mul_pos (by omega) (by omega)
  let _ : NeZero (q * w i) := ⟨hp.ne'⟩
  let inc : Fin (q * w i) → Σ j, Fin (q * w j) := fun a => ⟨i,a⟩
  have hinj : Function.Injective inc := fun _ _ h => by simpa [inc] using h
  let T := univ.filter (fun a => inc a ∈ S)
  have ht (a) : a ∈ T ↔ inc a ∈ S := by simp [T]
  have hT : T.Nonempty := ⟨z, (ht z).mpr hb⟩
  have hsz : S = T.image inc := by
    ext a
    constructor
    · intro ha
      obtain ⟨j,y⟩ := a
      have hh : j = i := cyclicBlock_eligible_same_fiber hq w hw D hd ⟨j,y⟩ ⟨i,z⟩ (he _ ha)
      subst j
      exact mem_image.mpr ⟨y, (ht y).mpr ha, rfl⟩
    · intro ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact (ht j).mp hj
  let X := (outN D i).sigma (fun j => (univ : Finset (Fin (q * w j))))
  let H := T.biUnion (fun a => (range (w i - 1)).image (fun t => a + ((t+1 : ℕ) : Fin (q * w i))))
  have hloop : ¬ D i i := fun h => hf 1 (by omega) (by omega) i ⟨i, h, rfl⟩
  have hdis : Disjoint X (H.image inc) := by
    apply disjoint_left.mpr
    intro a hx ha
    obtain ⟨_, _, rfl⟩ := mem_image.mp ha
    exact hloop (mem_outN.mp (mem_sigma.mp hx).1)
  have hsub : X ∪ H.image inc ⊆ S.biUnion (cyclicBlockOut q w D) := by
    intro a ha
    rcases mem_union.mp ha with hx | hh
    · exact mem_biUnion.mpr ⟨⟨i,z⟩,hb,mem_union_left _ hx⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
      obtain ⟨a,hTail,hv⟩ := mem_biUnion.mp hv
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hv
      apply mem_biUnion.mpr
      refine ⟨inc a,(ht a).mp hTail,mem_union_right _ (mem_image.mpr ⟨t, ht', ?_⟩)⟩
      apply congrArg inc
      apply Fin.ext
      simp [inc, Fin.val_add, Nat.add_mod_mod]
  have hX : X.card = q * ∑ j ∈ outN D i, w j := by simp [X, card_sigma, mul_sum]
  have size := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injective _ hinj, hX] at size
  have hs : S.card = T.card := by rw [hsz, card_image_of_injective _ hinj]
  rw [hs, cyclicBlockOut_card w D ⟨i,z⟩ hloop]
  have lower : min (q * w i) (T.card + ((w i - 1) - 1)) ≤ H.card :=
    cyclicInterval_image_card (by omega) T hT
  have htub : T.card ≤ q * w i := by simpa using T.card_le_univ
  have htpos := card_pos.mpr hT
  have hq' : q - 1 + 1 = q := by omega
  have hw' : w i - 1 + 1 = w i := by omega
  have hw'' : (w i - 1) - 1 + 1 = w i - 1 := by omega
  have localBound : (q - 1) * T.card + q * (w i - 1) ≤ q - 1 + q * H.card := by
    rcases le_total (q * w i) (T.card + ((w i - 1) - 1)) with h | h
    · rw [min_eq_left h] at lower
      have hmul := Nat.mul_le_mul_left q lower
      have hcap := Nat.mul_le_mul_left (q - 1) htub
      nlinarith [congrArg (fun x => x * (q * w i)) hq', congrArg (fun x => q * x) hw']
    · rw [min_eq_right h] at lower
      have hmul := Nat.mul_le_mul_left q lower
      nlinarith [congrArg (fun x => x * T.card) hq', congrArg (fun x => q * x) hw'']
  change (q - 1) * T.card + q * (q * (∑ j ∈ outN D i, w j) + (w i - 1)) ≤ _
  nlinarith [Nat.mul_le_mul_left q size]

end

/-- Keeping one representative per child vertex transports its incoming probability
bounds whenever each old head's incoming arcs are covered by the assigned child head. -/
theorem rootMeasure_of_head_fold {V W : Type*} [Fintype V] [Fintype W] {q : ℕ}
    (D : V → V → Prop) [DecidableRel D] (E : W → W → Prop) [DecidableRel E]
    (s : W → V) (f : V → W) (hs : ∀ a, f (s a) = a)
    (cover : ∀ a j, D (s a) j → E a (f j)) (r : W → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hm : ∑ a, r a = 1)
    (hc : ∀ j, r j + q * (∑ a, if E a j then r a else 0) ≤ 1) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ j, p j + q * (∑ i, if D i j then p i else 0) ≤ 1 := by
  classical
  let p (i : V) := ∑ a, if s a = i then r a else 0
  refine ⟨p, fun i => sum_nonneg (fun a _ => by split_ifs <;> simp [hr]), ?_, ?_⟩
  · simp only [p]
    rw [sum_comm]
    simpa using hm
  intro j
  have hp : p j ≤ r (f j) := calc
    p j ≤ ∑ a, if a = f j then r a else 0 := by
      apply sum_le_sum
      intro a _
      by_cases h : s a = j
      · have h' : a = f j := (hs a).symm.trans (congrArg f h)
        rw [ite_eq_left h, ite_eq_left h']
      · rw [ite_eq_right h]; split_ifs <;> simp [hr]
    _ = _ := by simp
  have heads : (∑ i, if D i j then p i else 0) = ∑ a, if D (s a) j then r a else 0 := calc
    _ = ∑ i, ∑ a, if s a = i then (if D i j then r a else 0) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : D i j <;> simp [p,h]
    _ = _ := by rw [sum_comm]; simp
  have leHead : (∑ a, if D (s a) j then r a else 0) ≤ ∑ a, if E a (f j) then r a else 0 := by
    apply sum_le_sum
    intro a _
    by_cases h : D (s a) j
    · simp [h, cover a j h]
    · rw [ite_eq_right h]; split_ifs <;> simp [hr]
  rw [heads]
  exact (add_le_add hp (mul_le_mul_of_nonneg_left leHead (Nat.cast_nonneg q))).trans (hc _)

/-- To close literal CH by root probabilities it suffices to construct them on
q-free bases of directed diameter at most q. Far pairs fold without losing a head bound. -/
theorem literal_CH_of_diameter_oneSidedBounds
    (h : ∀ q m : ℕ, 3 ≤ q → 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D q → (∀ i j, ∃ k ≤ q, hasWalk D k i j) → OneSidedBounds q D) :
    CH.CaccettaHaggkvistConjecture := by
  classical
  apply literal_CH_of_oneSidedBounds
  intro q m hq hm D _ hf
  have generic (n : ℕ) : ∀ (V : Type) [Fintype V], Fintype.card V = n → 0 < n →
      ∀ (R : V → V → Prop) [DecidableRel R], IsQFree R q →
      ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∀ j, p j + q * (∑ i, if R i j then p i else 0) ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ hcard hpos R _ hfree
      by_cases diam : ∀ i j, ∃ k ≤ q, hasWalk R k i j
      · let e := Fintype.equivFin V
        let E (i j : Fin (Fintype.card V)) := R (e.symm i) (e.symm j)
        have lift (k : ℕ) (i j : V) (hw : hasWalk R k i j) : hasWalk E k (e i) (e j) := by
          induction k generalizing i with
          | zero => exact congrArg e hw
          | succ k ih =>
            obtain ⟨a, ha, hw⟩ := hw
            exact ⟨e a, by simpa [E] using ha, ih _ hw⟩
        have ediam (i j : Fin (Fintype.card V)) : ∃ k ≤ q, hasWalk E k i j := by
          obtain ⟨k,hk,hw⟩ := diam (e.symm i) (e.symm j)
          exact ⟨k,hk,by simpa using lift k _ _ hw⟩
        obtain ⟨r,hr,hc⟩ := h q _ hq (hcard ▸ hpos) E (isQFree_transport e hfree) ediam
        refine rootMeasure_of_head_fold R E e.symm e e.apply_symm_apply
          (fun a j ha => by simpa [E] using ha) r hr.1 hr.2 ?_
        intro j
        simpa [matVec, adjMat, ite_mul] using hc j
      · push Not at diam
        obtain ⟨v,u,far⟩ := diam
        have ne : v ≠ u := fun eqn => far 0 (Nat.zero_le _) eqn
        let W := {a : V // a ≠ u}
        let v' : W := ⟨v,ne⟩
        let E := redirectInto R u v
        let f (j : V) : W := if hj : j ≠ u then ⟨j,hj⟩ else v'
        have hc : Fintype.card W = n-1 := by simp [W,hcard]
        have hnon : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v'⟩
        obtain ⟨r,hr,hm,hbounds⟩ := ih _ (by omega : Fintype.card W < n) W rfl hnon E
          (isQFree_redirectInto hfree far)
        refine rootMeasure_of_head_fold R E Subtype.val f (fun a => by simp [f, a.property]) ?_ r hr hm hbounds
        intro a j ha
        by_cases hj : j = u
        · subst j; exact Or.inr ⟨by simp [f,v'], ha⟩
        · exact Or.inl (by simpa [f,hj] using ha)
  obtain ⟨p,hp,hs,hb⟩ := generic m (Fin m) (Fintype.card_fin m) hm D hf
  exact ⟨p,⟨hp,hs⟩,fun j => by simpa [adjMat, matVec, ite_mul] using hb j⟩

/-- Cancel a restored-head deficit against the spare at that head in every
other candidate. If the smaller problem overloads, propagate strict overload back. -/
private theorem eliminate_integer_deficits {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (hn : S.Nonempty) (P : (V → ℤ) → Prop)
    (mix : ∀ x y, P x → P y → ∀ d t : ℕ, 0 < d → P (fun j => (d : ℤ) * x j + t * y j))
    (cols : ∀ u ∈ S, ∃ z, P z ∧ ∀ j, j ≠ u → 0 ≤ z j) :
    (∃ z, P z ∧ ∀ j, 0 ≤ z j) ∨ (∃ z, P z ∧ ∀ j ∈ S, z j < 0) := by
  classical
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    obtain ⟨u,hu⟩ := hn
    obtain ⟨y,hy,off⟩ := cols u hu
    by_cases good : 0 ≤ y u
    · exact Or.inl ⟨y,hy,fun j => by by_cases hj : j = u; exact hj ▸ good; exact off j hj⟩
    by_cases rest : (S.erase u).Nonempty
    · let Q (z : V → ℤ) := P z ∧ z u = 0
      have qmix (x y : V → ℤ) (hx : Q x) (hy : Q y) (d t : ℕ) (hd : 0 < d) :
          Q (fun j => (d : ℤ) * x j + t * y j) :=
        ⟨mix x y hx.1 hy.1 d t hd, by simp [hx.2,hy.2]⟩
      have newCols (v : V) (hv : v ∈ S.erase u) : ∃ z, Q z ∧ ∀ j, j ≠ v → 0 ≤ z j := by
        obtain ⟨hv',hvS⟩ := mem_erase.mp hv
        obtain ⟨x,hx,xoff⟩ := cols v hvS
        have xd := xoff u (Ne.symm hv')
        let d := (-y u).toNat
        let t := (x u).toNat
        have ed : (d : ℤ) = -y u := Int.toNat_of_nonneg (by omega)
        have et : (t : ℤ) = x u := Int.toNat_of_nonneg xd
        have hzero : (d : ℤ) * x u + t * y u = 0 := by rw [ed,et]; ring
        refine ⟨_, ⟨mix x y hx hy d t (by omega), hzero⟩, ?_⟩
        intro j hj
        by_cases hju : j = u
        · simpa only [hju, hzero] using (le_refl (0 : ℤ))
        · exact add_nonneg (mul_nonneg (by positivity) (xoff j hj)) (mul_nonneg (by positivity) (off j hju))
      rcases ih (S.erase u) (erase_ssubset hu) rest Q qmix newCols with ⟨z,hz,hgood⟩ | ⟨z,hz,hbad⟩
      · exact Or.inl ⟨z,hz.1,hgood⟩
      · let K := S.sup (fun j => (y j).toNat) + 1
        have kpos : 0 < K := Nat.succ_pos _
        refine Or.inr ⟨_,mix z y hz.1 hy K 1 kpos, ?_⟩
        intro j hj
        by_cases hju : j = u
        · simpa [hju,hz.2] using (lt_of_not_ge good)
        · have negative := hbad j (mem_erase.mpr ⟨hju,hj⟩)
          have bound := Finset.le_sup (f := fun j => (y j).toNat) hj
          have price : y j < (K : ℤ) := by dsimp [K]; omega
          have prod := mul_le_mul_of_nonneg_left (by omega : z j ≤ -1) (Nat.cast_nonneg K : (0 : ℤ) ≤ K)
          dsimp
          nlinarith
    · right
      refine ⟨y,hy,fun j hj => ?_⟩
      have hju : j = u := by by_contra h; exact rest ⟨j,mem_erase.mpr ⟨h,hj⟩⟩
      exact hju ▸ lt_of_not_ge good

/-- Integer spare capacity at one head of an unnormalized root measure. -/
def integerIncomingSlack {m : ℕ} (q : ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D]
    (p : Fin m → ℕ) (j : Fin m) : ℤ :=
  (↑(∑ i, p i) : ℤ) - ↑(p j + q * ∑ i ∈ inN D j, p i)

private theorem integerIncomingSlack_mix {m q : ℕ} (D : Fin m → Fin m → Prop) [DecidableRel D]
    (a b : Fin m → ℕ) (d t : ℕ) (j : Fin m) :
    integerIncomingSlack q D (fun i => d * a i + t * b i) j =
      (d : ℤ) * integerIncomingSlack q D a j + t * integerIncomingSlack q D b j := by
  simp only [integerIncomingSlack, sum_add_distrib, ← mul_sum, Nat.cast_add, Nat.cast_mul]
  ring

/-- Restoring one head per candidate yields either a measure paying every head
or a measure overloading every active head. Both outputs have positive integer mass. -/
theorem deletion_slack_alternative {m q : ℕ} (D : Fin m → Fin m → Prop) [DecidableRel D]
    (S : Finset (Fin m)) (hs : S.Nonempty) (cand : Fin m → Fin m → ℕ)
    (hm : ∀ u ∈ S, 0 < ∑ i, cand u i)
    (hoff : ∀ u ∈ S, ∀ j, j ≠ u → 0 ≤ integerIncomingSlack q D (cand u) j) :
    (∃ p : Fin m → ℕ, 0 < ∑ i, p i ∧ ∀ j, 0 ≤ integerIncomingSlack q D p j) ∨
    (∃ p : Fin m → ℕ, 0 < ∑ i, p i ∧ ∀ j ∈ S, integerIncomingSlack q D p j < 0) := by
  classical
  let P (z : Fin m → ℤ) := ∃ p : Fin m → ℕ, 0 < ∑ i, p i ∧ ∀ j, z j = integerIncomingSlack q D p j
  have mix (x y) (hx : P x) (hy : P y) (d t : ℕ) (hd : 0 < d) :
      P (fun j => (d : ℤ) * x j + t * y j) := by
    obtain ⟨a,ha,hxa⟩ := hx
    obtain ⟨b,hb,hyb⟩ := hy
    refine ⟨fun i => d * a i + t * b i, ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact Nat.add_pos_left (Nat.mul_pos hd ha) _
    · intro j
      change (d : ℤ) * x j + t * y j = _
      rw [hxa,hyb,integerIncomingSlack_mix]
  rcases eliminate_integer_deficits S hs P mix (fun u hu =>
    ⟨_,⟨cand u,hm u hu,fun _ => rfl⟩,hoff u hu⟩) with ⟨z,⟨p,hp,he⟩,h⟩ | ⟨z,⟨p,hp,he⟩,h⟩
  · exact Or.inl ⟨p,hp,fun j => he j ▸ h j⟩
  · exact Or.inr ⟨p,hp,fun j hj => he j ▸ h j hj⟩

/-- If all candidates have nonnegative total slack at the same positive head prices,
only the root-certificate branch can occur. Prices are needed just on the active heads. -/
theorem integer_root_of_deletion_budget {m q : ℕ} (D : Fin m → Fin m → Prop) [DecidableRel D]
    (S : Finset (Fin m)) (hs : S.Nonempty) (price : Fin m → ℤ) (hp : ∀ j ∈ S, 0 < price j)
    (cand : Fin m → Fin m → ℕ) (hm : ∀ u ∈ S, 0 < ∑ i, cand u i)
    (hoff : ∀ u ∈ S, ∀ j, j ≠ u → 0 ≤ integerIncomingSlack q D (cand u) j)
    (hbudget : ∀ u ∈ S, 0 ≤ ∑ j ∈ S, price j * integerIncomingSlack q D (cand u) j) :
    ∃ p : Fin m → ℕ, 0 < ∑ i, p i ∧ ∀ j, 0 ≤ integerIncomingSlack q D p j := by
  classical
  let P (z : Fin m → ℤ) := (0 ≤ ∑ j ∈ S, price j * z j) ∧
    ∃ p : Fin m → ℕ, 0 < ∑ i, p i ∧ ∀ j, z j = integerIncomingSlack q D p j
  have mix (x y) (hx : P x) (hy : P y) (d t : ℕ) (hd : 0 < d) :
      P (fun j => (d : ℤ) * x j + t * y j) := by
    obtain ⟨px,a,ha,hxa⟩ := hx
    obtain ⟨py,b,hb,hyb⟩ := hy
    constructor
    · have expand (j) : price j * ((d : ℤ) * x j + t * y j) =
          d * (price j * x j) + t * (price j * y j) := by ring
      simp only [expand,sum_add_distrib, ← mul_sum]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) px) (mul_nonneg (Nat.cast_nonneg _) py)
    · refine ⟨fun i => d * a i + t * b i, ?_, ?_⟩
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_pos_left (Nat.mul_pos hd ha) _
      · intro j
        change (d : ℤ) * x j + t * y j = _
        rw [hxa,hyb,integerIncomingSlack_mix]
  rcases eliminate_integer_deficits S hs P mix (fun u hu =>
    ⟨_,⟨hbudget u hu,cand u,hm u hu,fun _ => rfl⟩,hoff u hu⟩) with
    ⟨z,⟨_,p,mass,he⟩,good⟩ | ⟨z,⟨hcost,_⟩,bad⟩
  · exact ⟨p,mass,fun j => he j ▸ good j⟩
  · exact (not_lt_of_ge hcost (sum_neg (fun j hj => mul_neg_of_pos_of_neg (hp j hj) (bad j hj)) hs)).elim

/-- Normalize a positive-mass integer certificate for the incoming head bounds. -/
theorem oneSidedBounds_of_integer_slack {m q : ℕ} (D : Fin m → Fin m → Prop) [DecidableRel D]
    (p : Fin m → ℕ) (hp : 0 < ∑ i, p i) (good : ∀ j, 0 ≤ integerIncomingSlack q D p j) :
    OneSidedBounds q D := by
  let M : ℝ := (∑ i, p i : ℕ)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hp
  refine ⟨fun i => (p i : ℝ) / M, ⟨fun i => div_nonneg (Nat.cast_nonneg _) hM.le, ?_⟩, ?_⟩
  · rw [← sum_div, ← Nat.cast_sum]; exact div_self hM.ne'
  · intro j
    have natBound : p j + q * (∑ i ∈ inN D j, p i) ≤ ∑ i, p i := by
      have h := good j; unfold integerIncomingSlack at h; omega
    have row : (∑ i, adjMat D i j * (p i : ℝ)) = ↑(∑ i ∈ inN D j, p i) := by
      simp [adjMat,inN,ite_mul,Finset.sum_filter]
    simp only [matVec, ← mul_div_assoc, ← sum_div, ← add_div, row]
    apply (div_le_iff₀ hM).mpr
    rw [one_mul]; dsimp [M]; exact_mod_cast natBound

/-- An incoming overload on its own positive support gives a literal counterexample
by taking cyclic blocks on the reverse digraph. -/
theorem not_literal_CH_of_supported_incoming_overload {m q : ℕ} (hq : 0 < q)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (hf : IsQFree D q)
    (p : Fin m → ℕ) (hp : 0 < ∑ i, p i) (bad : ∀ j, 0 < p j → integerIncomingSlack q D p j < 0) :
    ¬ CH.CaccettaHaggkvistConjecture := by
  apply not_literal_CH_of_oneSided_integer_dual hq (revAdj D) (isQFree_revAdj hf) p hp
  intro j hj
  have neg := bad j hj
  change (↑(∑ i, p i) : ℤ) - ↑(p j + q * ∑ i ∈ inN D j, p i) < 0 at neg
  change (∑ i, p i) < p j + q * ∑ i ∈ inN D j, p i
  omega

/-- If every deletion supplies an integer candidate on a q-free graph, a negative
outcome of the elimination gives an ordinary counterexample on a reverse cyclic lift. -/
theorem oneSided_or_not_literal_CH_of_deletions {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (hf : IsQFree D q)
    (cand : Fin m → Fin m → ℕ) (hpos : ∀ u, 0 < ∑ i, cand u i)
    (hoff : ∀ u j, j ≠ u → 0 ≤ integerIncomingSlack q D (cand u) j) :
    OneSidedBounds q D ∨ ¬ CH.CaccettaHaggkvistConjecture := by
  classical
  rcases deletion_slack_alternative D univ ⟨⟨0,hm⟩,mem_univ _⟩ cand
    (fun u _ => hpos u) (fun u _ => hoff u) with ⟨p,hp,good⟩ | ⟨p,hp,bad⟩
  · exact Or.inl (oneSidedBounds_of_integer_slack D p hp good)
  · exact Or.inr (not_literal_CH_of_supported_incoming_overload hq D hf p hp (fun j _ => bad j (mem_univ j)))

/-- Starting with the arcs alone, integer deletion and restoration produces a full
root certificate or a strict overload on the positive support of its own weights. -/
theorem integer_root_or_supported_overload {m : ℕ} (q : ℕ) (hm : 0 < m)
    (D : Fin m → Fin m → Prop) [DecidableRel D] :
    (∃ p : Fin m → ℕ, 0 < ∑ i, p i ∧ ∀ j, 0 ≤ integerIncomingSlack q D p j) ∨
    (∃ p : Fin m → ℕ, 0 < ∑ i, p i ∧ ∀ j, 0 < p j → integerIncomingSlack q D p j < 0) := by
  classical
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hsmall : n = 0
    · subst n
      let p : Fin 1 → ℕ := fun _ => 1
      have mass : 0 < ∑ i, p i := by simp [p]
      by_cases h : 0 ≤ integerIncomingSlack q D p 0
      · exact Or.inl ⟨p,mass,fun j => (show j = 0 by omega) ▸ h⟩
      · exact Or.inr ⟨p,mass,fun j _ => (show j = 0 by omega) ▸ lt_of_not_ge h⟩
    by_cases bad : ∃ p : Fin (n+1) → ℕ, 0 < ∑ i, p i ∧
        ∀ j, 0 < p j → integerIncomingSlack q D p j < 0
    · exact Or.inr bad
    have child (u : Fin (n+1)) : ∃ a : Fin (n+1) → ℕ, 0 < ∑ i, a i ∧
        ∀ j, j ≠ u → 0 ≤ integerIncomingSlack q D a j := by
      let E (i j : Fin n) := D (u.succAbove i) (u.succAbove j)
      let extend (p : Fin n → ℕ) : Fin (n+1) → ℕ := u.insertNth 0 p
      have mass (p : Fin n → ℕ) : ∑ i, extend p i = ∑ i, p i := by
        rw [Fin.sum_univ_succAbove _ u]
        simp [extend]
      have load (p : Fin n → ℕ) (i : Fin n) :
          integerIncomingSlack q D (extend p) (u.succAbove i) = integerIncomingSlack q E p i := by
        simp only [integerIncomingSlack,mass,extend,Fin.insertNth_apply_succAbove]
        have eqn : (∑ k ∈ inN D (u.succAbove i), u.insertNth (α := fun _ => ℕ) 0 p k) =
            ∑ a ∈ inN E i, p a := by
          simp only [inN,sum_filter]
          rw [Fin.sum_univ_succAbove _ u]
          simp [E]
        rw [eqn]
      rcases ih (by omega) E with ⟨p,hp,good⟩ | ⟨p,hp,surplus⟩
      · refine ⟨extend p, (mass p).symm ▸ hp, ?_⟩
        intro j hj
        obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
        rw [load]; exact good i
      · exfalso
        apply bad
        refine ⟨extend p,(mass p).symm ▸ hp,?_⟩
        intro j hj
        have ne : j ≠ u := by intro he; subst j; simp [extend] at hj
        obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
        rw [load]
        exact surplus i (by simpa [extend] using hj)
    choose cand hp hc using child
    rcases deletion_slack_alternative D univ ⟨⟨0,hm⟩, mem_univ _⟩ cand
      (fun u _ => hp u) (fun u _ => hc u) with good | ⟨p,hp,surplus⟩
    · exact Or.inl good
    · exact Or.inr ⟨p,hp,fun j _ => surplus j (mem_univ j)⟩

/-- Exact integer root certificates on the bounded-diameter bases are equivalent to
literal CH. The necessity uses deletion and integer elimination without an LP oracle. -/
theorem literal_CH_iff_diameter_integer_roots :
    CH.CaccettaHaggkvistConjecture ↔ ∀ q m : ℕ, 3 ≤ q → 0 < m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
      (∀ i j, ∃ k ≤ q, hasWalk D k i j) →
      ∃ p : Fin m → ℕ, 0 < ∑ i, p i ∧ ∀ j, 0 ≤ integerIncomingSlack q D p j := by
  constructor
  · intro ch q m hq hm D _ hf _
    rcases integer_root_or_supported_overload q hm D with good | ⟨p,hp,bad⟩
    · exact good
    · exact (not_literal_CH_of_supported_incoming_overload (by omega) D hf p hp bad ch).elim
  · intro roots
    apply literal_CH_of_diameter_oneSidedBounds
    intro q m hq hm D _ hf hd
    obtain ⟨p,hp,good⟩ := roots q m hq hm D hf hd
    exact oneSidedBounds_of_integer_slack D p hp good

/-- All these positive fiber sizes allow the external outgoing loads to be raised
to a common degree by adding short forward arcs inside each cyclic fiber. -/
def DegreeWindow {m : ℕ} (q : ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D]
    (w : Fin m → ℕ) : Prop :=
  ∀ i j, q * (∑ k ∈ outN D i, w k) < w j + q * (∑ k ∈ outN D j, w k)

/-- A directed arc whose tail also sees every successor of its head rules out
every degree window at a positive cutoff. -/
theorem not_degreeWindow_of_absorption {m q : ℕ} (hq : 0 < q)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℕ) {i j : Fin m}
    (hloop : ¬ D j j) (hij : D i j) (hsub : outN D j ⊆ outN D i) :
    ¬ DegreeWindow q D w := by
  classical
  intro hw
  have hset : insert j (outN D j) ⊆ outN D i :=
    insert_subset (mem_outN.mpr hij) hsub
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hset
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (fun hj => hloop (mem_outN.mp hj))] at hle
  have hmul := Nat.mul_le_mul_left q hle
  rw [Nat.mul_add] at hmul
  have hself : w j ≤ q * w j := by simpa using Nat.mul_le_mul_right (w j) hq
  have := hw i j
  omega

/-- Test the neighborhood sum only on weights in the degree window. On a q-free
support the two parts of the union are disjoint and both omit the root. -/
def DegreeWindowNeighborhoodSum (q : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
    IsQFree D q → ∀ w : Fin m → ℕ, DegreeWindow q D w → ∃ i,
      q * (∑ j ∈ outN D i, w j) ≤ ∑ j ∈ outBall D (q - 1) i ∪ inN D i, w j

theorem short_cycle_of_degreeWindowNeighborhoodSum {n r q : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hq : 0 < q) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnq : n ≤ q * r)
    (law : DegreeWindowNeighborhoodSum q) : CH.HasDirectedCycleAtMost G n q := by
  classical
  by_contra hno
  have hf := ch_noCycle_to_isQFree hloop hno
  choose rows sub size using fun i : Fin n =>
    Finset.exists_subset_card_eq (ch_minOutdeg_to_finset_card hmin i)
  let D : Fin n → Fin n → Prop := fun i j => j ∈ rows i
  have free : IsQFree D q := isQFree_mono (fun i _ h => mem_outN.mp (sub i h)) hf
  have degree (i : Fin n) : (outN D i).card = r := by
    have heq : outN D i = rows i := by ext j; simp [outN, D]
    rw [heq, size]
  obtain ⟨i, hi⟩ := law n hn D free (fun _ => 1) (by
    intro u v
    simp [degree])
  have root_absent : i ∉ outBall D (q - 1) i ∪ inN D i := by
    intro hi
    rcases mem_union.mp hi with hb | ha
    · obtain ⟨k, hk, hle, walk⟩ := (mem_filter.mp hb).2
      exact free k hk (by omega) i walk
    · exact free 1 (by decide) hq i ⟨i, mem_inN.mp ha, rfl⟩
  have card := Finset.card_lt_univ_of_notMem root_absent
  simp [degree] at hi
  rw [Fintype.card_fin] at card
  omega

theorem literal_CH_of_degreeWindowNeighborhoodSum
    (law : ∀ q : ℕ, 3 ≤ q → DegreeWindowNeighborhoodSum q) :
    CH.CaccettaHaggkvistConjecture := by
  intro n r G hn hr hloop hmin
  by_cases hle : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle
  have hq : 3 ≤ CH.ceilDiv n r := by
    dsimp [CH.ceilDiv]; exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  apply short_cycle_of_degreeWindowNeighborhoodSum hn (by omega) hloop hmin _ (law _ hq)
  dsimp [CH.ceilDiv]
  have hdiv := Nat.div_add_mod (n + r - 1) r
  rw [mul_comm] at hdiv
  have hmod := Nat.mod_lt (n + r - 1) hr
  omega

/-- Every missing reverse arc already has a return walk short enough to forbid its insertion. -/
def ShortReturnComplete {V : Type*} (D : V → V → Prop) (q : ℕ) : Prop :=
  ∀ i j, D j i ∨ ∃ k < q, hasWalk D k i j

private def addArc {V : Type*} (D : V → V → Prop) (a b i j : V) : Prop :=
  D i j ∨ (i = a ∧ j = b)

private theorem split_first_added_arc {V : Type*} {D : V → V → Prop} {a b i j : V}
    {k : ℕ} (hw : hasWalk (addArc D a b) k i j) :
    hasWalk D k i j ∨ ∃ s t, s + t + 1 = k ∧
      hasWalk D s i a ∧ hasWalk (addArc D a b) t b j := by
  induction k generalizing i with
  | zero => exact Or.inl hw
  | succ k ih =>
    obtain ⟨v, head, tail⟩ := hw
    rcases head with old | ⟨rfl, rfl⟩
    · rcases ih tail with path | ⟨s, t, hlen, pre, post⟩
      · exact Or.inl ⟨v, old, path⟩
      · exact Or.inr ⟨s + 1, t, by omega, ⟨v, old, pre⟩, post⟩
    · exact Or.inr ⟨0, k, by omega, rfl, tail⟩

private theorem isQFree_addArc {V : Type*} {D : V → V → Prop} {a b : V} {q : ℕ}
    (hf : IsQFree D q) (hfar : ¬ ∃ k < q, hasWalk D k b a) : IsQFree (addArc D a b) q := by
  intro k hk hq i hw
  rcases split_first_added_arc hw with old | ⟨s,t,hlen,pre,post⟩
  · exact hf k hk hq i old
  · have back := hasWalk_append post (hasWalk_mono (fun _ _ h => Or.inl h : ∀ x y, D x y →
        addArc D a b x y) pre)
    rcases split_first_added_arc back with path | ⟨u,v,hshort,path,_⟩
    · exact hfar ⟨t+s, by omega, path⟩
    · exact hfar ⟨u, by omega, path⟩

/-- Complete a finite q-free support on its original vertices. A short walk persists when
later arcs are inserted, so a single pass over all ordered pairs suffices. -/
theorem exists_shortReturnComplete {V : Type*} [Fintype V] {q : ℕ} (D : V → V → Prop)
    (hf : IsQFree D q) : ∃ E : V → V → Prop, (∀ i j, D i j → E i j) ∧
      IsQFree E q ∧ ShortReturnComplete E q := by
  classical
  have fill (S : Finset (V × V)) : ∃ E : V → V → Prop, (∀ i j, D i j → E i j) ∧
      IsQFree E q ∧ ∀ z ∈ S, E z.2 z.1 ∨ ∃ k < q, hasWalk E k z.1 z.2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨D, fun _ _ h => h, hf, by simp⟩
    | @insert z S _ ih =>
      obtain ⟨E, extD, free, doneS⟩ := ih
      by_cases covered : E z.2 z.1 ∨ ∃ k < q, hasWalk E k z.1 z.2
      · exact ⟨E, extD, free, fun y hy => (mem_insert.mp hy).elim
          (fun h => h ▸ covered) (doneS y)⟩
      · let F := addArc E z.2 z.1
        have extE (i j : V) (h : E i j) : F i j := Or.inl h
        refine ⟨F, fun i j h => extE i j (extD i j h),
          isQFree_addArc free (fun h => covered (Or.inr h)), ?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact Or.inl (Or.inr ⟨rfl,rfl⟩)
        · rcases doneS y hy with arc | ⟨k,hk,walk⟩
          · exact Or.inl (extE _ _ arc)
          · exact Or.inr ⟨k,hk,hasWalk_mono extE walk⟩
  obtain ⟨E, extD, free, doneE⟩ := fill univ
  exact ⟨E, extD, free, fun i j => doneE (i,j) (mem_univ _)⟩

theorem neighborhood_eq_erase_of_shortReturnComplete {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 0 < q) (D : V → V → Prop) [DecidableRel D]
    (hf : IsQFree D q) (hc : ShortReturnComplete D q) (i : V) :
    outBall D (q - 1) i ∪ inN D i = univ.erase i := by
  ext j
  simp only [mem_union, outBall, mem_filter, mem_univ, true_and, mem_inN, mem_erase, and_true]
  constructor
  · rintro (⟨k, hk, hle, walk⟩ | arc) heq <;> subst j
    · exact hf k hk (by omega) i walk
    · exact hf 1 (by decide) hq i ⟨i, arc, rfl⟩
  · intro hne
    rcases hc i j with arc | ⟨k,hk,walk⟩
    · exact Or.inr arc
    · cases k with
      | zero => exact (hne (Eq.symm (show i = j from walk))).elim
      | succ k => exact Or.inl ⟨k+1, by omega, by omega, walk⟩

/-- The unrestricted weighted neighborhood row test on completed supports is exactly literal CH. -/
theorem literal_CH_iff_shortReturnComplete_neighborhood :
    CH.CaccettaHaggkvistConjecture ↔ ∀ q m : ℕ, 3 ≤ q →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → ShortReturnComplete D q →
      ∀ w : Fin m → ℕ, 0 < ∑ i, w i → ∃ i, 0 < w i ∧
        q * (∑ j ∈ outN D i, w j) ≤ ∑ j ∈ outBall D (q - 1) i ∪ inN D i, w j := by
  rw [literal_CH_iff_oneSided_integer]
  constructor
  · intro root q m hq D _ hf hc w hw
    obtain ⟨i,hi,good⟩ := root q m hq D hf w hw
    refine ⟨i,hi,?_⟩
    rw [neighborhood_eq_erase_of_shortReturnComplete (by omega) D hf hc]
    have := Finset.sum_erase_add univ w (mem_univ i)
    omega
  · intro root q m hq D _ hf w hw
    classical
    obtain ⟨E,extD,free,complete⟩ := exists_shortReturnComplete D hf
    obtain ⟨i,hi,good⟩ := root q m hq E free complete w hw
    rw [neighborhood_eq_erase_of_shortReturnComplete (by omega) E free complete] at good
    have sub : outN D i ⊆ outN E i := fun _ hj => mem_outN.mpr (extD _ _ (mem_outN.mp hj))
    have load := Nat.mul_le_mul_left q (Finset.sum_le_sum_of_subset_of_nonneg (f := w) sub
      (fun _ _ _ => Nat.zero_le _))
    have := Finset.sum_erase_add univ w (mem_univ i)
    exact ⟨i,hi,by omega⟩

/-- A coupling of the masses `w i * d i` can transport successor degrees into layer
weights. Equal marginals cancel the logarithms, even when the degrees differ. -/
theorem weighted_layer_of_transport {V : Type*} [Fintype V]
    (w d b : V → ℝ) (F : V → V → ℝ) (hd : ∀ i, 0 < d i)
    (hF : ∀ i j, 0 ≤ F i j) (row : ∀ i, ∑ j, F i j = w i * d i)
    (col : ∀ j, ∑ i, F i j = w j * d j) (fits : ∀ i j, 0 < F i j → d j ≤ b i) :
    ∑ i, w i * d i ≤ ∑ i, w i * b i := by
  classical
  have each (i j : V) :
      F i j * (1 + Real.log (d j) - Real.log (d i)) ≤ F i j * (b i / d i) := by
    rcases (hF i j).eq_or_lt with hz | hp
    · simp [← hz]
    · apply mul_le_mul_of_nonneg_left _ hp.le
      have hl := Real.log_le_sub_one_of_pos (div_pos (hd j) (hd i))
      rw [Real.log_div (hd j).ne' (hd i).ne'] at hl
      linarith [div_le_div_of_nonneg_right (fits i j hp) (hd i).le]
  have sumle := Finset.sum_le_sum (s := univ) (fun i _ =>
    Finset.sum_le_sum (s := univ) (fun j _ => each i j))
  have balance : (∑ i, ∑ j, F i j * Real.log (d j)) = ∑ i, ∑ j, F i j * Real.log (d i) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, row, col]
  have rowb (i : V) : (∑ j, F i j * (b i / d i)) = w i * b i := by
    rw [← Finset.sum_mul, row]
    field_simp [(hd i).ne']
  simp_rw [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib, rowb] at sumle
  simp_rw [row] at sumle
  linarith

/-- Some occupied arc pays the square of the degree at its tail. The row and column
weights may differ; no Eulerian hypothesis is used. -/
theorem exists_arc_degree_product {V : Type*} [Fintype V] [Nonempty V]
    (w d e : V → ℝ) (F : V → V → ℝ) (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 < d i)
    (hF : ∀ i j, 0 ≤ F i j) (row : ∀ i, ∑ j, F i j = w i * d i)
    (col : ∀ j, ∑ i, F i j = w j * e j) :
    ∃ i j, 0 < F i j ∧ d i ^ 2 ≤ e i * d j := by
  classical
  by_contra! bad
  have strict (i j : V) (hp : 0 < F i j) :
      F i j * (e i / d i ^ 2) < F i j * (1 / d j) := by
    apply mul_lt_mul_of_pos_left _ hp
    apply (div_lt_div_iff₀ (sq_pos_of_pos (hd i)) (hd j)).mpr
    simpa using bad i j hp
  have grow (i : V) : (∑ j, F i j * (e i / d i ^ 2)) < ∑ j, F i j * (1 / d j) := by
    have pos : 0 < ∑ j, F i j := (row i) ▸ mul_pos (hw i) (hd i)
    obtain ⟨j, hj, hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hF i j)).mp pos
    apply Finset.sum_lt_sum _ ⟨j, hj, strict i j hp⟩
    intro k _
    rcases (hF i k).eq_or_lt with h | h
    · simp [← h]
    · exact (strict i k h).le
  have total := Finset.sum_lt_sum_of_nonempty (s := univ) Finset.univ_nonempty (fun i _ => grow i)
  have lhs (i : V) : (∑ j, F i j * (e i / d i ^ 2)) = w i * e i / d i := by
    rw [← Finset.sum_mul, row]
    field_simp [(hd i).ne']
  have rhs (j : V) : (∑ i, F i j * (1 / d j)) = w j * e j / d j := by
    rw [← Finset.sum_mul, col]
    ring
  simp_rw [lhs] at total
  rw [Finset.sum_comm (f := fun i j => F i j * (1 / d j))] at total
  simp_rw [rhs] at total
  exact (lt_irrefl _ total)

/-- Vertices at directed distance exactly two. -/
noncomputable def exactSecondN {V : Type*} [Fintype V] (D : V → V → Prop) (i : V) : Finset V := by
  classical
  exact univ.filter (fun k => k ≠ i ∧ ¬ D i k ∧ ∃ j, D i j ∧ D j k)

/-- Weighted vertex Seymour–Fisher sum when the digraph has no transitive triangle.
Weights are positive on the vertex set; zero weights can be removed by taking support. -/
theorem vertex_sum_of_no_transitive_triangle {V : Type*} [Fintype V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ i j k, D i j → D j k → ¬ D i k) (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ i, 2 * (∑ j ∈ outN D i, w j) ≤ (∑ j ∈ inN D i, w j) + ∑ j ∈ exactSecondN D i, w j := by
  classical
  let d := fun i => ∑ j ∈ outN D i, w j
  let e := fun i => ∑ j ∈ inN D i, w j
  by_cases hd : ∀ i, 0 < d i
  · let F := fun i j => if D i j then w i * w j else 0
    have hn (i j : V) : 0 ≤ F i j := by
      dsimp [F]
      split
      · exact (mul_pos (hw i) (hw j)).le
      · exact le_rfl
    have row (i : V) : (∑ j, F i j) = w i * d i := by
      simp [F, d, outN, Finset.sum_filter, Finset.mul_sum, mul_ite]
    have col (j : V) : (∑ i, F i j) = w j * e j := by
      simp [F, e, inN, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_comm]
    obtain ⟨i,j,hij,hpay⟩ := exists_arc_degree_product w d e F hw hd hn row col
    have arc : D i j := by by_contra h; simp [F,h] at hij
    have sub : outN D j ⊆ exactSecondN D i := by
      intro k hk
      have step := mem_outN.mp hk
      simp only [exactSecondN, mem_filter, mem_univ, true_and]
      refine ⟨?_, ht i j k arc step, j, arc, step⟩
      intro hki
      subst k
      exact hf 2 (by decide) (by decide) i ⟨j,arc,i,step,rfl⟩
    have cover : d j ≤ ∑ k ∈ exactSecondN D i, w k :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => (hw k).le)
    refine ⟨i,?_⟩
    change 2 * d i ≤ e i + _
    by_contra! hbad
    have hlt : e i < 2 * d i - d j := by linarith
    nlinarith [mul_lt_mul_of_pos_right hlt (hd j), sq_nonneg (d i - d j)]
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    refine ⟨i,?_⟩
    change 2 * d i ≤ _ + _
    linarith [Finset.sum_nonneg (s := inN D i) (fun j _ => (hw j).le),
      Finset.sum_nonneg (s := exactSecondN D i) (fun j _ => (hw j).le)]

/-- Number of marked rows whose head set contains j, allowing repeated root labels. -/
def markedHeadCount {I V : Type*} [Fintype I] [DecidableEq V] (sets : I → Finset V) (j : V) : ℕ :=
  ∑ i, if j ∈ sets i then 1 else 0

private theorem markedHeadCount_sum {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (sets : I → Finset V) (w : V → ℕ) :
    (∑ j, markedHeadCount sets j * w j) = ∑ i, ∑ j ∈ sets i, w j := by
  classical
  unfold markedHeadCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Integer dual measures represented by a list of root labels and paired transfers.
Each receiver copies the donor's outgoing penalty and incurs one unit at its own head. -/
def MarkedWindowBounds {m : ℕ} (q : ℕ) (D : Fin m → Fin m → Prop) [DecidableRel D] : Prop :=
  ∃ k l : ℕ, 0 < k+l ∧ ∃ (roots : Fin k → Fin m) (donor recv : Fin l → Fin m), ∀ j,
    q * markedHeadCount (fun s => outN D (roots s)) j +
      q * markedHeadCount (fun s => outN D (recv s)) j + markedHeadCount (fun s => {recv s}) j ≤
    markedHeadCount (fun s => outBall D (q-1) (roots s) ∪ inN D (roots s)) j +
      q * markedHeadCount (fun s => outN D (donor s)) j

theorem neighborhood_row_of_markedWindowBounds {m q : ℕ} (D : Fin m → Fin m → Prop)
    [DecidableRel D] (cert : MarkedWindowBounds q D) (w : Fin m → ℕ) (hw : DegreeWindow q D w) :
    ∃ i, q * (∑ j ∈ outN D i, w j) ≤ ∑ j ∈ outBall D (q-1) i ∪ inN D i, w j := by
  classical
  obtain ⟨k,l,nonempty,roots,donor,recv,head⟩ := cert
  by_contra! bad
  have columns := Finset.sum_le_sum (s := univ) (fun j _ => Nat.mul_le_mul_right (w j) (head j))
  simp_rw [Nat.add_mul, Nat.mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    markedHeadCount_sum] at columns
  simp only [Finset.sum_singleton] at columns
  have rootRows := Finset.sum_le_sum (s := univ) (fun s _ => Nat.succ_le_of_lt (bad (roots s)))
  have moves := Finset.sum_le_sum (s := univ) (fun s _ => Nat.succ_le_of_lt (hw (donor s) (recv s)))
  simp only [Nat.succ_eq_add_one, Finset.sum_add_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum] at rootRows moves
  omega

theorem literal_CH_of_markedWindowBounds
    (supply : ∀ q m : ℕ, 3 ≤ q → 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D q → MarkedWindowBounds q D) : CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_degreeWindowNeighborhoodSum
  intro q hq m hm D _ hf w hw
  exact neighborhood_row_of_markedWindowBounds D (supply q m hq hm D hf) w hw

/-! ### Part 8: All-`q` `α(D) ≤ 2` Closure, Strengthened Exact Equivalence,
    Least-Order Literal Counterexample, and All-`q` Structural Reductions -/

/-- A digraph has an independent triple (`α(D) ≥ 3`) if three distinct vertices are pairwise
nonadjacent. -/
def HasIndepTriple {V : Type*} (D : V → V → Prop) : Prop :=
  ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ¬ D a b ∧ ¬ D b a ∧ ¬ D a c ∧ ¬ D c a ∧ ¬ D b c ∧ ¬ D c b

/-- A digraph is strongly connected if every vertex can reach every vertex by a directed walk. -/
def StronglyConnected {V : Type*} (D : V → V → Prop) : Prop :=
  ∀ u v : V, ∃ k : ℕ, hasWalk D k u v

private lemma isQFree_irrefl {V : Type*} {D : V → V → Prop} {q : ℕ} (hq : 1 ≤ q)
    (hf : IsQFree D q) (u : V) : ¬ D u u :=
  fun h => hf 1 le_rfl hq u ⟨u, h, rfl⟩

private lemma isQFree_asym {V : Type*} {D : V → V → Prop} {q : ℕ} (hq : 2 ≤ q)
    (hf : IsQFree D q) {u v : V} (huv : D u v) : ¬ D v u :=
  fun hvu => hf 2 (by omega) hq u ⟨v, huv, u, hvu, rfl⟩

private lemma isQFree_no_tri {V : Type*} {D : V → V → Prop} {q : ℕ} (hq : 3 ≤ q)
    (hf : IsQFree D q) {u v w : V} (huv : D u v) (hvw : D v w) : ¬ D w u :=
  fun hwu => hf 3 (by omega) hq u ⟨v, huv, w, hvw, u, hwu, rfl⟩

/-- Every nonempty finite 3-free tournament has a universal sink. -/
private lemma exists_univ_sink_of_tournament {V : Type*} [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q) (W : Finset V) (hW : W.Nonempty)
    (htourn : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → D x y ∨ D y x) :
    ∃ z ∈ W, ∀ y ∈ W, y ≠ z → D y z := by
  obtain ⟨z, hzW, hmax⟩ :=
    Finset.exists_max_image W (fun v => (W.filter (fun u => D u v)).card) hW
  refine ⟨z, hzW, fun y hyW hyz => ?_⟩
  by_contra hnyz
  have hzy : D z y := (htourn y hyW z hzW hyz).resolve_left hnyz
  have hsub : insert z (W.filter (fun u => D u z)) ⊆ W.filter (fun u => D u y) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_filter.mpr ⟨hzW, hzy⟩
    · obtain ⟨huW, huz⟩ := Finset.mem_filter.mp hu'
      have huy_ne : u ≠ y := fun h => isQFree_asym (by omega) hf hzy (h ▸ huz)
      have hnyu : ¬ D y u := fun hyu => isQFree_no_tri hq hf hzy hyu huz
      exact Finset.mem_filter.mpr ⟨huW, (htourn u huW y hyW huy_ne).resolve_right hnyu⟩
  have hz_not : z ∉ W.filter (fun u => D u z) := by
    simp [isQFree_irrefl (by omega) hf z]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hz_not] at hcard
  have hle := hmax y hyW
  omega

/-- The set of vertices nonadjacent to `u` (and distinct from `u`). -/
def nonAdj {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (u : V) : Finset V :=
  Finset.univ.filter (fun z => z ≠ u ∧ ¬ D u z ∧ ¬ D z u)

private lemma nonAdj_tournament {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] (hno : ¬ HasIndepTriple D) (u : V) :
    ∀ x ∈ nonAdj D u, ∀ y ∈ nonAdj D u, x ≠ y → D x y ∨ D y x := by
  intro x hx y hy hxy
  obtain ⟨_, hxu, hnux, hnxu⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hyu, hnuy, hnyu⟩ := Finset.mem_filter.mp hy
  by_contra h
  push Not at h
  exact hno ⟨u, x, y, hxu.symm, hyu.symm, hxy, hnux, hnxu, hnuy, hnyu, h.1, h.2⟩

/-- `v` has a universal sink in its out-neighborhood `N⁺(v)`. -/
def HasUnivOutSink {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D] (v : V) : Prop :=
  ∃ w ∈ outN D v, ∀ y ∈ outN D v, y ≠ w → D y w

private lemma hasUnivOutSink_of_disjoint {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q) (hno : ¬ HasIndepTriple D)
    {x v : V} (hxv : D x v) (hne : (outN D v).Nonempty)
    (hdisj : Disjoint (outN D v) (outN D x)) : HasUnivOutSink D v := by
  have hsub : outN D v ⊆ nonAdj D x := by
    intro y hy
    have hvy : D v y := mem_outN.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_, ?_, ?_⟩
    · intro rfl; exact isQFree_asym (by omega) hf hxv hvy
    · intro hxy; exact Finset.disjoint_left.mp hdisj hy (mem_outN.mpr hxy)
    · exact isQFree_no_tri hq hf hxv hvy
  exact exists_univ_sink_of_tournament hq hf (outN D v) hne
    (fun a ha b hb => nonAdj_tournament hno x a (hsub ha) b (hsub hb))

private lemma hasUnivOutSink_step {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q) (hno : ¬ HasIndepTriple D)
    (hnosink : ∀ u : V, (outN D u).Nonempty) {v w : V}
    (hvw : w ∈ outN D v) (hsink : ∀ y ∈ outN D v, y ≠ w → D y w) :
    HasUnivOutSink D w := by
  have hdisj : Disjoint (outN D w) (outN D v) := by
    rw [Finset.disjoint_left]
    intro y hyw hyv
    by_cases heq : y = w
    · subst heq; exact isQFree_irrefl (by omega) hf y (mem_outN.mp hyw)
    · exact isQFree_asym (by omega) hf (hsink y hyv heq) (mem_outN.mp hyw)
  exact hasUnivOutSink_of_disjoint hq hf hno (mem_outN.mp hvw) (hnosink w) hdisj

private lemma exists_hasUnivOutSink {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (hno : ¬ HasIndepTriple D) (hnosink : ∀ u : V, (outN D u).Nonempty) :
    ∃ v : V, HasUnivOutSink D v := by
  obtain ⟨u, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun x => (outN D x).card)
    Finset.univ_nonempty
  by_cases hcase : ∃ v ∈ outN D u, Disjoint (outN D v) (outN D u)
  · obtain ⟨v, hv, hdisj⟩ := hcase
    exact ⟨v, hasUnivOutSink_of_disjoint hq hf hno (mem_outN.mp hv) (hnosink v) hdisj⟩
  · let F := (outN D u).powerset.filter
      (fun S => S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ outN D u, D x y → y ∈ S)
    have hFne : F.Nonempty := ⟨outN D u, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Subset.rfl, hnosink u, fun _ _ y hy _ => hy⟩⟩
    obtain ⟨S, hSF, _⟩ := Finset.exists_min_image F Finset.card hFne
    have h1 := Finset.mem_filter.mp hSF
    have hSsub : S ⊆ outN D u := Finset.mem_powerset.mp h1.1
    have hSne : S.Nonempty := h1.2.1
    have hSclosed : ∀ x ∈ S, ∀ y ∈ outN D u, D x y → y ∈ S := h1.2.2
    have hmem_or : ∀ x ∈ S, ∀ y ∈ outN D x, y ∈ S ∨ y ∈ nonAdj D u := by
      intro x hxS y hyx
      have hux : D u x := mem_outN.mp (hSsub hxS)
      have hxy : D x y := mem_outN.mp hyx
      by_cases huy : D u y
      · exact Or.inl (hSclosed x hxS y (mem_outN.mpr huy) hxy)
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_, huy, ?_⟩)
        · intro rfl; exact isQFree_asym (by omega) hf hux hxy
        · exact isQFree_no_tri hq hf hux hxy
    have hSext : ∀ x ∈ S, (outN D x ∩ nonAdj D u).Nonempty := by
      intro x hxS
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : outN D x ⊆ S.erase x := by
        intro y hy
        have hne : y ≠ x := fun h =>
          isQFree_irrefl (by omega) hf x (by subst h; exact mem_outN.mp hy)
        have hyS : y ∈ S := (hmem_or x hxS y hy).resolve_right fun hna => by
          have : y ∈ outN D x ∩ nonAdj D u := Finset.mem_inter.mpr ⟨hy, hna⟩
          simp [hempty] at this
        exact Finset.mem_erase.mpr ⟨hne, hyS⟩
      have hc1 : (outN D x).card ≤ (S.erase x).card := Finset.card_le_card hsub
      have hc2 : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hxS
      have hc3 : S.card ≤ (outN D u).card := Finset.card_le_card hSsub
      have hc4 : (outN D u).card ≤ (outN D x).card := hmin x (Finset.mem_univ x)
      omega
    let W := S.biUnion (fun x => outN D x ∩ nonAdj D u)
    have hWne : W.Nonempty := by
      obtain ⟨x, hxS⟩ := hSne
      obtain ⟨w, hw⟩ := hSext x hxS
      exact ⟨w, Finset.mem_biUnion.mpr ⟨x, hxS, hw⟩⟩
    have hWsub : W ⊆ nonAdj D u := by
      intro w hw
      obtain ⟨x, _, hwx⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_inter.mp hwx).2
    obtain ⟨z, hzW, hzsink⟩ := exists_univ_sink_of_tournament hq hf W hWne
      (fun a ha b hb => nonAdj_tournament hno u a (hWsub ha) b (hWsub hb))
    obtain ⟨a, haS, haz_inter⟩ := Finset.mem_biUnion.mp hzW
    have haz : D a z := mem_outN.mp (Finset.mem_inter.mp haz_inter).1
    have hdisj : Disjoint (outN D z) (outN D a) := by
      rw [Finset.disjoint_left]
      intro y hyz hya
      have hzy : D z y := mem_outN.mp hyz
      rcases hmem_or a haS y hya with hyS | hyna
      · obtain ⟨w, hwy_inter⟩ := hSext y hyS
        have hwW : w ∈ W := Finset.mem_biUnion.mpr ⟨y, hyS, hwy_inter⟩
        have hyw : D y w := mem_outN.mp (Finset.mem_inter.mp hwy_inter).1
        by_cases hwz : w = z
        · subst hwz; exact isQFree_asym (by omega) hf hzy hyw
        · exact isQFree_no_tri hq hf hzy hyw (hzsink w hwW hwz)
      · have hyW : y ∈ W :=
          Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_inter.mpr ⟨hya, hyna⟩⟩
        by_cases hyz_eq : y = z
        · subst hyz_eq; exact isQFree_irrefl (by omega) hf y hzy
        · exact isQFree_asym (by omega) hf (hzsink y hyW hyz_eq) hzy
    exact ⟨z, hasUnivOutSink_of_disjoint hq hf hno haz (hnosink z) hdisj⟩

private def cycDist {L : ℕ} (i j : Fin L) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else j.val + L - i.val

private lemma cycDist_lt {L : ℕ} (i j : Fin L) : cycDist i j < L := by
  dsimp [cycDist]; have hi := i.isLt; have hj := j.isLt; split_ifs <;> omega

private lemma cycDist_pos_of_ne {L : ℕ} {i j : Fin L} (h : i ≠ j) : 1 ≤ cycDist i j := by
  dsimp [cycDist]; have hne := Fin.val_ne_of_ne h; have hi := i.isLt; have hj := j.isLt
  split_ifs <;> omega

private lemma cycDist_add_mod {L : ℕ} (i j : Fin L) : (i.val + cycDist i j) % L = j.val := by
  dsimp [cycDist]; have hi := i.isLt; have hj := j.isLt
  split_ifs with h
  · rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · rw [show i.val + (j.val + L - i.val) = j.val + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]

private lemma cycDist_symm_add {L : ℕ} {i j : Fin L} (h : i ≠ j) :
    cycDist i j + cycDist j i = L := by
  dsimp [cycDist]; have hne := Fin.val_ne_of_ne h; have hi := i.isLt; have hj := j.isLt
  split_ifs <;> omega

/-- Extract a simple universal-sink orbit cycle when `α(D) ≤ 2` and `D` has no sink. -/
theorem exists_orbit_cycle_of_not_indepTriple {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (hno : ¬ HasIndepTriple D) (hnosink : ∀ u : V, (outN D u).Nonempty) :
    ∃ (L : ℕ) (_ : q + 1 ≤ L) (cyc : Fin L → V),
      Function.Injective cyc ∧
      (∀ i : Fin L, D (cyc i) (cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ (i : Fin L) (y : V), D (cyc i) y →
        y ≠ cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ →
        D y (cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) := by
  classical
  obtain ⟨v0, hv0⟩ := exists_hasUnivOutSink hq hf hno hnosink
  let step : V → V := fun v =>
    if hv : HasUnivOutSink D v then Classical.choose hv else v
  have hstep_spec : ∀ v, HasUnivOutSink D v →
      step v ∈ outN D v ∧ (∀ y ∈ outN D v, y ≠ step v → D y (step v)) ∧
      HasUnivOutSink D (step v) := by
    intro v hv
    have hdef : step v = Classical.choose hv := by simp [step, hv]
    have hc := Classical.choose_spec hv
    rw [hdef]
    exact ⟨hc.1, hc.2, hasUnivOutSink_step hq hf hno hnosink hc.1 hc.2⟩
  have hiter_ok : ∀ k, HasUnivOutSink D (step^[k] v0) := by
    intro k
    induction k with
    | zero => simpa using hv0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep_spec _ ih).2.2
  have hex_per : ∃ L, 1 ≤ L ∧ ∃ a, step^[a + L] v0 = step^[a] v0 := by
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card V + 1) => step^[k.val] v0) (by simp)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.val - i.val, by omega, i.val, by rw [Nat.add_sub_of_le hlt.le]; exact heq.symm⟩
    · exact ⟨i.val - j.val, by omega, j.val, by rw [Nat.add_sub_of_le hgt.le]; exact heq⟩
  let L := Nat.find hex_per
  have hL_spec := Nat.find_spec hex_per
  have hL_pos : 1 ≤ L := hL_spec.1
  obtain ⟨a, ha⟩ := hL_spec.2
  let cyc : Fin L → V := fun i => step^[a + i.val] v0
  have hinj : Function.Injective cyc := by
    intro i j heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hltL : j.val - i.val < L := by omega
      exact Nat.find_min hex_per hltL ⟨by omega, a + i.val, by
        rw [show a + i.val + (j.val - i.val) = a + j.val by omega]; exact heq.symm⟩
    · have hltL : i.val - j.val < L := by omega
      exact Nat.find_min hex_per hltL ⟨by omega, a + j.val, by
        rw [show a + j.val + (i.val - j.val) = a + i.val by omega]; exact heq⟩
  have hcyc_next : ∀ i : Fin L,
      cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = step (cyc i) := by
    intro i
    dsimp [cyc]
    rw [← Function.iterate_succ_apply' step (a + i.val) v0]
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]; rfl
    · have heq : i.val + 1 = L := by omega
      rw [heq, Nat.mod_self, Nat.add_zero, ← ha]
      congr 1; omega
  have hedge : ∀ i : Fin L, D (cyc i) (cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro i; rw [hcyc_next i]; exact mem_outN.mp (hstep_spec _ (hiter_ok (a + i.val))).1
  have hdom : ∀ (i : Fin L) (y : V), D (cyc i) y →
      y ≠ cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ →
      D y (cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro i y hiy hne
    rw [hcyc_next i] at hne ⊢
    exact (hstep_spec _ (hiter_ok (a + i.val))).2.1 y (mem_outN.mpr hiy) hne
  have hwalk_cyc : ∀ (d : ℕ) (i : Fin L),
      hasWalk D d (cyc i) (cyc ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro d
    induction d with
    | zero =>
      intro i; change cyc i = cyc ⟨(i.val + 0) % L, _⟩
      congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
    | succ d ih =>
      intro i
      let nxt : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      refine ⟨cyc nxt, hedge i, ?_⟩
      have hfin : (⟨(nxt.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (d + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp [nxt]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]
      rw [← hfin]; exact ih nxt
  have hLq : q + 1 ≤ L := by
    by_contra hle
    have hw := hwalk_cyc L ⟨0, by omega⟩
    have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by ext; simp
    rw [h0] at hw
    exact hf L hL_pos (by omega) (cyc ⟨0, by omega⟩) hw
  exact ⟨L, hLq, cyc, hinj, hedge, hdom⟩

/-- **Integer Orbit Lemma (all `q ≥ 3`):** on a universal-sink orbit cycle `C` of length `L ≥ q + 1`,
every head `h` satisfies `1_{h ∈ C} + q * |N⁻(h) ∩ C| ≤ L`. -/
theorem orbit_head_bound {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q L : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q) (hL : q + 1 ≤ L) (cyc : Fin L → V)
    (hinj : Function.Injective cyc)
    (hedge : ∀ i : Fin L, D (cyc i) (cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hdom : ∀ (i : Fin L) (y : V), D (cyc i) y →
      y ≠ cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ →
      D y (cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    let C := Finset.univ.image cyc
    ∀ h : V, (if h ∈ C then 1 else 0) + q * (C.filter (fun u => D u h)).card ≤ L := by
  intro C h
  have hLpos : 0 < L := by omega
  have hwalk_cyc : ∀ (d : ℕ) (i : Fin L),
      hasWalk D d (cyc i) (cyc ⟨(i.val + d) % L, Nat.mod_lt _ hLpos⟩) := by
    intro d
    induction d with
    | zero =>
      intro i; change cyc i = cyc ⟨(i.val + 0) % L, _⟩
      congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
    | succ d ih =>
      intro i
      let nxt : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩
      refine ⟨cyc nxt, hedge i, ?_⟩
      have hfin : (⟨(nxt.val + d) % L, Nat.mod_lt _ hLpos⟩ : Fin L) =
          ⟨(i.val + (d + 1)) % L, Nat.mod_lt _ hLpos⟩ := by
        ext; dsimp [nxt]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]
      rw [← hfin]; exact ih nxt
  let J : Finset (Fin L) := Finset.univ.filter (fun i => D (cyc i) h)
  have hcardJ : (C.filter (fun u => D u h)).card = J.card := by
    have heq : C.filter (fun u => D u h) = J.image cyc := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, C, J]
      constructor
      · rintro ⟨⟨i, rfl⟩, hih⟩; exact ⟨i, hih, rfl⟩
      · rintro ⟨i, hih, rfl⟩; exact ⟨⟨i, rfl⟩, hih⟩
    rw [heq, Finset.card_image_of_injective _ hinj]
  rw [hcardJ]
  have hgap_q : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      h ≠ cyc ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ → q ≤ cycDist i j := by
    intro i hi j hj hij hne_next
    have hih : D (cyc i) h := (Finset.mem_filter.mp hi).2
    have hjh : D (cyc j) h := (Finset.mem_filter.mp hj).2
    let i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩
    have hhi1 : D h (cyc i1) := hdom i h hih hne_next
    have hd_pos : 1 ≤ cycDist i j := cycDist_pos_of_ne hij
    have hd_ge2 : 2 ≤ cycDist i j := by
      by_contra hlt
      have hd1 : cycDist i j = 1 := by omega
      have hji1 : j = i1 := by
        ext; dsimp [i1]
        have := cycDist_add_mod i j
        rw [hd1] at this; exact this.symm
      subst hji1
      exact isQFree_asym (by omega) hf hjh hhi1
    have hreach : (i1.val + (cycDist i j - 1)) % L = j.val := by
      dsimp [i1]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + 1 + (cycDist i j - 1) = i.val + cycDist i j by omega]
      exact cycDist_add_mod i j
    have hw1 : hasWalk D (cycDist i j - 1) (cyc i1) (cyc j) := by
      have hw := hwalk_cyc (cycDist i j - 1) i1
      rwa [show (⟨(i1.val + (cycDist i j - 1)) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = j
        from Fin.ext hreach] at hw
    have hw_closed : hasWalk D (cycDist i j + 1) (cyc i1) (cyc i1) := by
      have hw2 : hasWalk D 2 (cyc j) (cyc i1) := ⟨h, hjh, cyc i1, hhi1, rfl⟩
      have := hasWalk_append hw1 hw2
      rwa [show cycDist i j - 1 + 2 = cycDist i j + 1 by omega] at this
    by_contra hltq
    exact hf (cycDist i j + 1) (by omega) (by omega) (cyc i1) hw_closed
  let block (len : Fin L → ℕ) (i : Fin L) : Finset (Fin L) :=
    (Finset.range (len i)).image (fun t => ⟨(i.val + t) % L, Nat.mod_lt _ hLpos⟩)
  have hblock_card : ∀ (len : Fin L → ℕ) (i : Fin L), len i ≤ L →
      (block len i).card = len i := by
    intro len i hle
    dsimp [block]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro t1 ht1 t2 ht2 heq
    have h1 := Finset.mem_range.mp ht1; have h2 := Finset.mem_range.mp ht2
    have hval : (i.val + t1) % L = (i.val + t2) % L := congrArg Fin.val heq
    have hi' := i.isLt
    by_cases c1 : i.val + t1 < L <;> by_cases c2 : i.val + t2 < L
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt c2] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hblock_disj : ∀ (len : Fin L → ℕ) (i j : Fin L), i ≠ j →
      len i ≤ cycDist i j → len j ≤ cycDist j i →
      Disjoint (block len i) (block len j) := by
    intro len i j hij hli hlj
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨t1, ht1, hx1⟩ := Finset.mem_image.mp hxi
    obtain ⟨t2, ht2, hx2⟩ := Finset.mem_image.mp hxj
    have ht1' : t1 < cycDist i j := lt_of_lt_of_le (Finset.mem_range.mp ht1) hli
    have ht2' : t2 < cycDist j i := lt_of_lt_of_le (Finset.mem_range.mp ht2) hlj
    have hval : (i.val + t1) % L = (j.val + t2) % L := by
      have h1 : (i.val + t1) % L = x.val := congrArg Fin.val hx1
      have h2 : (j.val + t2) % L = x.val := congrArg Fin.val hx2
      omega
    have hi' := i.isLt; have hj' := j.isLt; have hne := Fin.val_ne_of_ne hij
    dsimp [cycDist] at ht1' ht2'
    by_cases hlt : i.val < j.val
    · have hc1 : i.val ≤ j.val := by omega
      have hc2 : ¬ j.val ≤ i.val := by omega
      simp only [hc1, hc2, ↓reduceIte] at ht1' ht2'
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      by_cases c2 : j.val + t2 < L
      · rw [Nat.mod_eq_of_lt c2] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have hgt : j.val < i.val := by omega
      have hc1 : ¬ i.val ≤ j.val := by omega
      have hc2 : j.val ≤ i.val := by omega
      simp only [hc1, hc2, ↓reduceIte] at ht1' ht2'
      rw [Nat.mod_eq_of_lt (show j.val + t2 < L by omega)] at hval
      by_cases c1 : i.val + t1 < L
      · rw [Nat.mod_eq_of_lt c1] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  by_cases hhC : h ∈ C
  · simp only [hhC, ↓reduceIte]
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hhC
    let kprev : Fin L := ⟨(k.val + L - 1) % L, Nat.mod_lt _ hLpos⟩
    have hkprev_val : kprev.val = if k.val = 0 then L - 1 else k.val - 1 := by
      dsimp [kprev]; have hk' := k.isLt
      split_ifs with hk0
      · simp [hk0, Nat.mod_eq_of_lt (show L - 1 < L by omega)]
      · rw [show k.val + L - 1 = L + (k.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
    have hkprev_next : (⟨(kprev.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = k := by
      ext; dsimp; rw [hkprev_val]; have hk' := k.isLt
      split_ifs with hk0
      · simp [hk0, show L - 1 + 1 = L by omega]
      · rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hk']
    have hkprev_mem : kprev ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have := hedge kprev; rwa [hkprev_next] at this
    let len : Fin L → ℕ := fun i => if i = kprev then q + 1 else q
    have hdisj_all : Set.PairwiseDisjoint (J : Set (Fin L)) (block len) := by
      intro i hi j hj hij
      have hne_next_of_ne : ∀ x : Fin L, x ≠ kprev →
          cyc k ≠ cyc ⟨(x.val + 1) % L, Nat.mod_lt _ hLpos⟩ := by
        intro x hxk heq
        have hval : k.val = (x.val + 1) % L := congrArg Fin.val (hinj heq)
        apply hxk; ext; rw [hkprev_val]
        have hx' := x.isLt; have hk' := k.isLt
        by_cases hxL : x.val + 1 < L
        · rw [Nat.mod_eq_of_lt hxL] at hval
          split_ifs <;> omega
        · rw [show x.val + 1 = L by omega, Nat.mod_self] at hval
          split_ifs
          omega
      have hgap_kprev : ∀ x ∈ J, x ≠ kprev → q + 1 ≤ cycDist kprev x := by
        intro x hx hxk
        have hxk_arc : D (cyc x) (cyc k) := (Finset.mem_filter.mp hx).2
        have hx_ne_k : x ≠ k := fun h => isQFree_irrefl (by omega) hf (cyc k) (h ▸ hxk_arc)
        have hdkx_pos : 1 ≤ cycDist k x := cycDist_pos_of_ne hx_ne_k.symm
        have hw1 : hasWalk D (cycDist k x) (cyc k) (cyc x) := by
          have hw := hwalk_cyc (cycDist k x) k
          rwa [show (⟨(k.val + cycDist k x) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = x
            from Fin.ext (cycDist_add_mod k x)] at hw
        have hw_closed : hasWalk D (cycDist k x + 1) (cyc k) (cyc k) :=
          hasWalk_append hw1 ⟨cyc k, hxk_arc, rfl⟩
        have hdkx_q : q ≤ cycDist k x := by
          by_contra hlt
          exact hf (cycDist k x + 1) (by omega) (by omega) (cyc k) hw_closed
        have hrel : cycDist kprev x = cycDist k x + 1 := by
          dsimp [cycDist]; rw [hkprev_val]
          have hx' := x.isLt; have hk' := k.isLt
          have hxk_val : x.val ≠ kprev.val := Fin.val_ne_of_ne hxk
          rw [hkprev_val] at hxk_val
          have hx_ne_k_val : x.val ≠ k.val := Fin.val_ne_of_ne hx_ne_k
          split_ifs at hxk_val ⊢ <;> omega
        omega
      refine hblock_disj len i j hij ?_ ?_
      · dsimp [len]
        split_ifs with hik
        · subst hik; exact hgap_kprev j hj hij.symm
        · exact hgap_q i hi j hj hij (hne_next_of_ne i hik)
      · dsimp [len]
        split_ifs with hjk
        · subst hjk; exact hgap_kprev i hi hij
        · exact hgap_q j hj i hi hij.symm (hne_next_of_ne j hjk)
    have hsum_card : (J.biUnion (block len)).card = 1 + q * J.card := by
      rw [Finset.card_biUnion hdisj_all]
      have h1 : ∑ i ∈ J, (block len i).card = ∑ i ∈ J, len i :=
        Finset.sum_congr rfl fun i _ => hblock_card len i (by dsimp [len]; split_ifs <;> omega)
      rw [h1]
      have h2 : ∑ i ∈ J, len i = (q + 1) + ∑ _i ∈ J.erase kprev, q := by
        rw [← Finset.add_sum_erase J len hkprev_mem]
        simp only [len, ↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hkprev_mem]
      have hJpos : 1 ≤ J.card := Finset.card_pos.mpr ⟨kprev, hkprev_mem⟩
      calc (q + 1) + (J.card - 1) * q = 1 + (1 + (J.card - 1)) * q := by ring
        _ = 1 + J.card * q := by rw [Nat.add_sub_of_le hJpos]
        _ = 1 + q * J.card := by rw [Nat.mul_comm]
    have hle : (J.biUnion (block len)).card ≤ L := by
      calc (J.biUnion (block len)).card ≤ (Finset.univ : Finset (Fin L)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = L := by simp
    omega
  · simp only [hhC, ↓reduceIte, Nat.zero_add]
    let len : Fin L → ℕ := fun _ => q
    have hdisj_all : Set.PairwiseDisjoint (J : Set (Fin L)) (block len) := by
      intro i hi j hj hij
      refine hblock_disj len i j hij ?_ ?_
      · exact hgap_q i hi j hj hij fun heq =>
          hhC (heq ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
      · exact hgap_q j hj i hi hij.symm fun heq =>
          hhC (heq ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ _))
    have hsum_card : (J.biUnion (block len)).card = q * J.card := by
      rw [Finset.card_biUnion hdisj_all]
      have h1 : ∑ i ∈ J, (block len i).card = ∑ _i ∈ J, q :=
        Finset.sum_congr rfl fun i _ => hblock_card len i (by dsimp [len]; omega)
      rw [h1, Finset.sum_const, smul_eq_mul, mul_comm]
    have hle : (J.biUnion (block len)).card ≤ L := by
      calc (J.biUnion (block len)).card ≤ (Finset.univ : Finset (Fin L)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = L := by simp
    omega

/-- **Unconditional all-`q` (`q ≥ 3`) weighted CH closure whenever `α(D) ≤ 2` (`¬ HasIndepTriple D`):**
Restricting to the positive support `S = {i | 0 < w i}` preserves `q`-freeness and `α ≤ 2`,
yielding either a sink in `S` or a universal-sink orbit cycle paying every head. -/
theorem oneSided_integer_of_not_indepTriple {m q : ℕ} (hq : 3 ≤ q)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (hf : IsQFree D q) (hno : ¬ HasIndepTriple D)
    (w : Fin m → ℕ) (hS : 0 < ∑ i, w i) :
    ∃ i : Fin m, 0 < w i ∧ w i + q * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  classical
  let S := Finset.univ.filter (fun i : Fin m => 0 < w i)
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ i : Fin m, w i = 0 := Finset.sum_eq_zero fun i _ => by
      by_contra hpos
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hpos⟩
      simp [hempty] at this
    omega
  have : Nonempty {i : Fin m // i ∈ S} := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  let Ds : {i : Fin m // i ∈ S} → {i : Fin m // i ∈ S} → Prop := fun a b => D a.1 b.1
  have hfs : IsQFree Ds q := isQFree_subtype hf (fun i => i ∈ S)
  have hnos : ¬ HasIndepTriple Ds := by
    rintro ⟨a, b, c, hab, hac, hbc, h1, h2, h3, h4, h5, h6⟩
    exact hno ⟨a.1, b.1, c.1, Subtype.coe_ne_coe.mpr hab, Subtype.coe_ne_coe.mpr hac,
      Subtype.coe_ne_coe.mpr hbc, h1, h2, h3, h4, h5, h6⟩
  have hsum_eq : ∀ u : Fin m,
      ∑ j ∈ outN D u, w j = ∑ j : {i : Fin m // i ∈ S}, if D u j.1 then w j.1 else 0 := by
    intro u
    have h1 : ∑ j ∈ outN D u, w j = ∑ j ∈ S, if D u j then w j else 0 := by
      rw [← Finset.sum_filter,
        show S.filter (fun j => D u j) = (outN D u).filter (fun j => 0 < w j) by
          ext j; simp [S, outN, and_comm]]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      have : ¬ 0 < w j := fun hp => hnot (Finset.mem_filter.mpr ⟨hj, hp⟩)
      omega
    rw [h1, ← Finset.sum_attach S (fun j => if D u j then w j else 0)]
    rfl
  have htot_eq : ∑ j : Fin m, w j = ∑ j : {i : Fin m // i ∈ S}, w j.1 := by
    have h1 : ∑ j : Fin m, w j = ∑ j ∈ S, w j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have : ¬ 0 < w j := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
      omega
    rw [h1, ← Finset.sum_attach S w]
    rfl
  by_cases hsink : ∃ x : {i : Fin m // i ∈ S}, ¬ (outN Ds x).Nonempty
  · obtain ⟨x, hx⟩ := hsink
    rw [Finset.not_nonempty_iff_eq_empty] at hx
    refine ⟨x.1, (Finset.mem_filter.mp x.2).2, ?_⟩
    have hout0 : ∑ j ∈ outN D x.1, w j = 0 := by
      rw [hsum_eq x.1]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnj : ¬ D x.1 j.1 := fun h => by
        have : j ∈ outN Ds x := mem_outN.mpr h
        simp [hx] at this
      simp [hnj]
    rw [hout0, Nat.mul_zero, Nat.add_zero]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1)
  · push Not at hsink
    obtain ⟨L, hLq, cyc, hinj, hedge, hdom⟩ :=
      exists_orbit_cycle_of_not_indepTriple hq hfs hnos hsink
    have hbound := orbit_head_bound hq hfs hLq cyc hinj hedge hdom
    let C := Finset.univ.image cyc
    have hCcard : C.card = L := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_le : ∑ i ∈ C, (w i.1 + q * ∑ j ∈ outN D i.1, w j) ≤ C.card * ∑ j : Fin m, w j := by
      have hswap : ∑ i ∈ C, (w i.1 + q * ∑ j ∈ outN D i.1, w j) =
          ∑ h : {i : Fin m // i ∈ S}, w h.1 *
            ((if h ∈ C then 1 else 0) + q * (C.filter (fun u => Ds u h)).card) := by
        simp_rw [Finset.sum_add_distrib, hsum_eq, Finset.mul_sum]
        have ha : ∑ i ∈ C, w i.1 =
            ∑ h : {i : Fin m // i ∈ S}, w h.1 * (if h ∈ C then 1 else 0) := by
          have hfilter : ∑ h : {i : Fin m // i ∈ S}, w h.1 * (if h ∈ C then 1 else 0) =
              ∑ h ∈ Finset.univ.filter (fun h => h ∈ C), w h.1 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
          rw [hfilter, show Finset.univ.filter (fun h => h ∈ C) = C by ext h; simp]
        have hb : ∑ i ∈ C, ∑ j : {i : Fin m // i ∈ S}, q * (if D i.1 j.1 then w j.1 else 0) =
            ∑ h : {i : Fin m // i ∈ S}, w h.1 * (q * (C.filter (fun u => Ds u h)).card) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          have hinner : ∑ i ∈ C, q * (if D i.1 h.1 then w h.1 else 0) =
              ∑ i ∈ C.filter (fun u => Ds u h), q * w h.1 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by dsimp [Ds]; split_ifs <;> ring
          rw [hinner, Finset.sum_const, smul_eq_mul]; ring
        rw [ha, hb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [hswap, hCcard, htot_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      rw [mul_comm L (w h.1)]
      exact Nat.mul_le_mul_left (w h.1) (hbound h)
    by_contra! hbad
    have hgt : C.card * ∑ j : Fin m, w j < ∑ i ∈ C, (w i.1 + q * ∑ j ∈ outN D i.1, w j) := by
      have := Finset.sum_lt_sum_of_nonempty hCne fun i _ => hbad i.1 (Finset.mem_filter.mp i.2).2
      simpa [Finset.sum_const, smul_eq_mul] using this
    omega

/-- **Strengthened Exact Equivalence for Literal `CH` (all `q ≥ 3`):**
Literal `CH.CaccettaHaggkvistConjecture` is equivalent to the weighted neighborhood inequality
restricted to **strongly connected**, **`ShortReturnComplete`**, **`α(D) ≥ 3`** (`HasIndepTriple`)
`q`-free supports with **strictly positive** integer weights. -/
theorem literal_CH_iff_strong_indepTriple_completed :
    CH.CaccettaHaggkvistConjecture ↔ ∀ q m : ℕ, 3 ≤ q → 0 < m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
        IsQFree D q → ShortReturnComplete D q → StronglyConnected D → HasIndepTriple D →
        ∀ w : Fin m → ℕ, (∀ i, 0 < w i) →
          ∃ i, q * (∑ j ∈ outN D i, w j) ≤ ∑ j ∈ outBall D (q - 1) i ∪ inN D i, w j := by
  constructor
  · intro hCH q m hq hm D _ hf hc _ _ w hw
    have hsum_pos : 0 < ∑ i : Fin m, w i :=
      lt_of_lt_of_le (hw ⟨0, hm⟩)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
    obtain ⟨i, _, hi⟩ :=
      (literal_CH_iff_shortReturnComplete_neighborhood.mp hCH) q m hq D hf hc w hsum_pos
    exact ⟨i, hi⟩
  · intro hmain
    rw [literal_CH_iff_oneSided_integer]
    intro q m hq D _ hf w hS
    classical
    let S0 : Finset (Fin m) := Finset.univ.filter (fun i => 0 < w i)
    have hS0ne : S0.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ i : Fin m, w i = 0 := Finset.sum_eq_zero fun i _ => by
        by_contra hpos
        have : i ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hpos⟩
        simp [hempty] at this
      omega
    obtain ⟨E0, hE0ext, hE0f, hE0c⟩ :=
      exists_shortReturnComplete (fun a b : {i : Fin m // i ∈ S0} => D a.1 b.1)
        (isQFree_subtype hf (· ∈ S0))
    let F := (Finset.univ : Finset {i : Fin m // i ∈ S0}).powerset.filter
      (fun A => A.Nonempty ∧ ∀ x ∈ A, ∀ y, E0 x y → y ∈ A)
    have hFne : F.Nonempty := by
      refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, ?_,
        fun _ _ y _ => Finset.mem_univ y⟩⟩
      exact ⟨⟨hS0ne.choose, hS0ne.choose_spec⟩, Finset.mem_univ _⟩
    obtain ⟨T, hTF, hTmin⟩ := Finset.exists_min_image F Finset.card hFne
    have hTF' := Finset.mem_filter.mp hTF
    have hTne : T.Nonempty := hTF'.2.1
    have hTclosed : ∀ x ∈ T, ∀ y, E0 x y → y ∈ T := hTF'.2.2
    let ET : {x : {i : Fin m // i ∈ S0} // x ∈ T} →
        {x : {i : Fin m // i ∈ S0} // x ∈ T} → Prop := fun a b => E0 a.1 b.1
    have hETwalk_stay : ∀ (k : ℕ) (a b : {x : {i : Fin m // i ∈ S0} // x ∈ T}),
        hasWalk E0 k a.1 b.1 → hasWalk ET k a b := by
      intro k
      induction k with
      | zero => intro a b h; exact Subtype.ext h
      | succ k ih =>
        intro a b ⟨c, hac, hcb⟩
        have hcT : c ∈ T := hTclosed a.1 a.2 c hac
        exact ⟨⟨c, hcT⟩, hac, ih ⟨c, hcT⟩ b hcb⟩
    have hETf : IsQFree ET q := isQFree_subtype hE0f (· ∈ T)
    have hETc : ShortReturnComplete ET q := fun a b => by
      rcases hE0c a.1 b.1 with hba | ⟨k, hkq, hw⟩
      · exact Or.inl hba
      · exact Or.inr ⟨k, hkq, hETwalk_stay k a b hw⟩
    have hETsc : StronglyConnected ET := by
      intro a b
      let R : Finset {i : Fin m // i ∈ S0} :=
        T.filter (fun y => ∃ k, hasWalk E0 k a.1 y)
      have hRsub : R ⊆ T := Finset.filter_subset _ _
      have hRmemF : R ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
        · exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, 0, rfl⟩⟩
        · intro x hx y hxy
          obtain ⟨hxT, k, hax⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr
            ⟨hTclosed x hxT y hxy, k + 1, hasWalk_append hax ⟨y, hxy, rfl⟩⟩
      have hReq : R = T := Finset.eq_of_subset_of_card_le hRsub (hTmin R hRmemF)
      have hbR : b.1 ∈ R := by rw [hReq]; exact b.2
      obtain ⟨_, k, hw⟩ := Finset.mem_filter.mp hbR
      exact ⟨k, hETwalk_stay k a b hw⟩
    let e : Fin T.card ≃ {x : {i : Fin m // i ∈ S0} // x ∈ T} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let Efin : Fin T.card → Fin T.card → Prop := fun u v => ET (e u) (e v)
    let wfin : Fin T.card → ℕ := fun u => w (e u).1.1
    have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
    have hwfin_pos : ∀ u : Fin T.card, 0 < wfin u :=
      fun u => (Finset.mem_filter.mp (e u).1.2).2
    have hEfin_f : IsQFree Efin q := by
      simpa [Efin] using isQFree_transport e.symm hETf
    have hEfin_walk : ∀ (k : ℕ) (u v : Fin T.card),
        hasWalk ET k (e u) (e v) → hasWalk Efin k u v := by
      intro k
      induction k with
      | zero => intro u v h; exact e.injective h
      | succ k ih =>
        intro u v ⟨c, huc, hcv⟩
        refine ⟨e.symm c, ?_, ih (e.symm c) v (by simpa using hcv)⟩
        simpa [Efin] using huc
    have hEfin_c : ShortReturnComplete Efin q := fun u v => by
      rcases hETc (e u) (e v) with hvu | ⟨k, hkq, hw⟩
      · exact Or.inl hvu
      · exact Or.inr ⟨k, hkq, hEfin_walk k u v hw⟩
    have hEfin_sc : StronglyConnected Efin := fun u v => by
      obtain ⟨k, hw⟩ := hETsc (e u) (e v)
      exact ⟨k, hEfin_walk k u v hw⟩
    have hex_u : ∃ u : Fin T.card,
        wfin u + q * (∑ v ∈ outN Efin u, wfin v) ≤ ∑ v : Fin T.card, wfin v := by
      by_cases htri : HasIndepTriple Efin
      · obtain ⟨u, hu⟩ :=
          hmain q T.card hq hTpos Efin hEfin_f hEfin_c hEfin_sc htri wfin hwfin_pos
        rw [neighborhood_eq_erase_of_shortReturnComplete (by omega) Efin hEfin_f hEfin_c] at hu
        have hsum_er := Finset.sum_erase_add (Finset.univ : Finset (Fin T.card)) wfin
          (Finset.mem_univ u)
        exact ⟨u, by omega⟩
      · have hsum_pos : 0 < ∑ v : Fin T.card, wfin v :=
          lt_of_lt_of_le (hwfin_pos ⟨0, hTpos⟩)
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ (⟨0, hTpos⟩ : Fin T.card)))
        obtain ⟨u, _, hu⟩ := oneSided_integer_of_not_indepTriple hq Efin hEfin_f htri wfin hsum_pos
        exact ⟨u, hu⟩
    obtain ⟨u, hu⟩ := hex_u
    let i : Fin m := (e u).1.1
    refine ⟨i, hwfin_pos u, ?_⟩
    have hinj_proj : Function.Injective (fun v : Fin T.card => (e v).1.1) := fun a b hab =>
      e.injective (Subtype.ext (Subtype.ext hab))
    have htot_le : ∑ v : Fin T.card, wfin v ≤ ∑ j : Fin m, w j := by
      have h1 : ∑ v : Fin T.card, wfin v =
          ∑ j ∈ Finset.univ.image (fun v : Fin T.card => (e v).1.1), w j := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj_proj hab)]
      rw [h1]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hout_le : ∑ j ∈ outN D i, w j ≤ ∑ v ∈ outN Efin u, wfin v := by
      have hsub_img : (outN D i).filter (fun j => 0 < w j) ⊆
          (outN Efin u).image (fun v : Fin T.card => (e v).1.1) := by
        intro j hj
        obtain ⟨hjout, hjpos⟩ := Finset.mem_filter.mp hj
        have hjS0 : j ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩
        have hE0ij : E0 (e u).1 ⟨j, hjS0⟩ := hE0ext (e u).1 ⟨j, hjS0⟩ (mem_outN.mp hjout)
        have hjT : ⟨j, hjS0⟩ ∈ T := hTclosed (e u).1 (e u).2 ⟨j, hjS0⟩ hE0ij
        let v : Fin T.card := e.symm ⟨⟨j, hjS0⟩, hjT⟩
        refine Finset.mem_image.mpr ⟨v, ?_, by simp [v]⟩
        exact mem_outN.mpr (by simpa [Efin, ET, v] using hE0ij)
      have hfilt_eq : ∑ j ∈ outN D i, w j = ∑ j ∈ (outN D i).filter (fun j => 0 < w j), w j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
        have : ¬ 0 < w j := fun hp => hnot (Finset.mem_filter.mpr ⟨hj, hp⟩)
        omega
      rw [hfilt_eq]
      calc ∑ j ∈ (outN D i).filter (fun j => 0 < w j), w j
          ≤ ∑ j ∈ (outN Efin u).image (fun v : Fin T.card => (e v).1.1), w j :=
            Finset.sum_le_sum_of_subset hsub_img
        _ = ∑ v ∈ outN Efin u, wfin v :=
            Finset.sum_image (fun a _ b _ hab => hinj_proj hab)
    have hqmul := Nat.mul_le_mul_left q hout_le
    change w i + q * (∑ v ∈ outN Efin u, wfin v) ≤ ∑ v : Fin T.card, wfin v at hu
    omega

/-- Helper: lift a literal `CH.EdgesFrom` chain on `Nat` vertices `< m` to a `hasWalk` on `Fin m`. -/
private lemma hasWalk_of_edgesFrom {G : CH.Digraph} {m : ℕ} :
    ∀ (rest : List ℕ) (u : Fin m),
      (∀ v ∈ rest, v < m) → CH.EdgesFrom G u.val rest →
      ∃ hlast : rest.getLastD u.val < m,
        hasWalk (fun a b : Fin m => G a.val b.val = true) rest.length u
          ⟨rest.getLastD u.val, hlast⟩
  | [], u, _, _ => ⟨u.isLt, rfl⟩
  | nxt :: tl, u, hbnd, hedges => by
    have hnxt : nxt < m := hbnd nxt List.mem_cons_self
    have htl : ∀ v ∈ tl, v < m := fun v hv => hbnd v (List.mem_cons_of_mem _ hv)
    obtain ⟨hlast, hw⟩ := hasWalk_of_edgesFrom tl ⟨nxt, hnxt⟩ htl hedges.2
    have hgl : (nxt :: tl).getLastD u.val = tl.getLastD nxt := List.getLastD_cons
    refine ⟨hgl ▸ hlast, ?_⟩
    have hstep : hasWalk (fun a b : Fin m => G a.val b.val = true) (tl.length + 1) u
        ⟨tl.getLastD nxt, hlast⟩ := ⟨⟨nxt, hnxt⟩, hedges.1, hw⟩
    have hfin : (⟨(nxt :: tl).getLastD u.val, hgl ▸ hlast⟩ : Fin m) =
        ⟨tl.getLastD nxt, hlast⟩ := Fin.ext hgl
    rw [List.length_cons, hfin]
    exact hstep

/-- A `q`-free relation `E` on `Fin m` yields a literal `CH.Digraph` with no directed cycle of
length at most `q`. -/
theorem noDirectedCycle_of_isQFree {m q : ℕ} (hq : 1 ≤ q)
    (E : Fin m → Fin m → Prop) [DecidableRel E] (hf : IsQFree E q) :
    let G : CH.Digraph := fun a b =>
      if ha : a < m then if hb : b < m then decide (E ⟨a, ha⟩ ⟨b, hb⟩) else false else false
    CH.Loopless G m ∧ ¬ CH.HasDirectedCycleAtMost G m q := by
  intro G
  have hG_iff : ∀ a b : Fin m, G a.val b.val = true ↔ E a b := by
    intro a b; simp [G, a.isLt, b.isLt]
  refine ⟨fun v hv => by
    have hnirr := isQFree_irrefl hq hf ⟨v, hv⟩
    simp [G, hv, hnirr], ?_⟩
  rintro ⟨verts, hcyc, hlen⟩
  cases verts with
  | nil => exact hcyc
  | cons first rest =>
    obtain ⟨_, _, hbnd, hedges, hclose⟩ := hcyc
    have hfirst : first < m := hbnd first List.mem_cons_self
    have hrest : ∀ v ∈ rest, v < m := fun v hv => hbnd v (List.mem_cons_of_mem _ hv)
    obtain ⟨hlast, hw⟩ := hasWalk_of_edgesFrom rest ⟨first, hfirst⟩ hrest hedges
    have hwalkE : ∀ (k : ℕ) (a b : Fin m),
        hasWalk (fun x y : Fin m => G x.val y.val = true) k a b → hasWalk E k a b := by
      intro k; induction k with
      | zero => intro a b h; exact h
      | succ k ih => intro a b ⟨c, hac, hcb⟩; exact ⟨c, (hG_iff a c).mp hac, ih c b hcb⟩
    have hwE := hwalkE rest.length ⟨first, hfirst⟩ ⟨rest.getLastD first, hlast⟩ hw
    have hback : E ⟨rest.getLastD first, hlast⟩ ⟨first, hfirst⟩ :=
      (hG_iff ⟨rest.getLastD first, hlast⟩ ⟨first, hfirst⟩).mp hclose
    have hclosed : hasWalk E (rest.length + 1) ⟨first, hfirst⟩ ⟨first, hfirst⟩ :=
      hasWalk_append hwE ⟨⟨first, hfirst⟩, hback, rfl⟩
    have hlen' : rest.length + 1 ≤ q := by simpa using hlen
    exact hf (rest.length + 1) (by omega) hlen' ⟨first, hfirst⟩ hclosed

/-- **Least-order counterexample to literal `CH.CaccettaHaggkvistConjecture` (`q ≥ 3`).**
Packs BOTH the `r`-out-regular trimmed graph `adjTrim` and its arc-maximal `ShortReturnComplete`
completion `adj`, plus `α(adj) ≥ 3` (`HasIndepTriple adj`) and universal hereditary proper-child
`CH(q)` in both orientations on every `q`-free relation on `Fin n`. -/
structure LeastLiteralCHCounterexample (q r n : ℕ) where
  hq : 3 ≤ q
  hr : 0 < r
  hn : 0 < n
  hnq : n ≤ q * r
  hn_gt : (q - 1) * r < n
  adjTrim : Fin n → Fin n → Prop
  decTrim : DecidableRel adjTrim
  adj : Fin n → Fin n → Prop
  decAdj : DecidableRel adj
  hsub : ∀ u v, adjTrim u v → adj u v
  hfree : IsQFree adj q
  hcomplete : ShortReturnComplete adj q
  hreg_trim : ∀ v : Fin n, (outN adjTrim v).card = r
  hdeg : ∀ v : Fin n, r ≤ (outN adj v).card
  hindep : HasIndepTriple adj
  hchild_fwd : ∀ (E : Fin n → Fin n → Prop) [DecidableRel E], IsQFree E q →
    ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
      ∃ x ∈ S, q * (outN E x ∩ S).card < S.card
  hchild_rev : ∀ (E : Fin n → Fin n → Prop) [DecidableRel E], IsQFree E q →
    ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
      ∃ x ∈ S, q * (inN E x ∩ S).card < S.card

attribute [instance] LeastLiteralCHCounterexample.decTrim LeastLiteralCHCounterexample.decAdj

/-- **MASTER LITERAL-CH REDUCTION TO LEAST-ORDER COUNTEREXAMPLES:**
Refuting `LeastLiteralCHCounterexample q r n` for all `q, r, n` proves literal
`CH.CaccettaHaggkvistConjecture` for ALL `q ≥ 2` and ALL `r ≥ 1`. -/
theorem literal_CH_of_no_leastCounterexample
    (hno : ∀ q r n : ℕ, ¬ Nonempty (LeastLiteralCHCounterexample q r n)) :
    CH.CaccettaHaggkvistConjecture := by
  classical
  by_contra hnotCH
  let badOrder : ℕ → Prop := fun n =>
    ∃ r : ℕ, ∃ G : CH.Digraph,
      0 < n ∧ 0 < r ∧ CH.Loopless G n ∧ CH.MinOutdegreeAtLeast G n r ∧
      ¬ CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r)
  have hex : ∃ n, badOrder n := by
    unfold CH.CaccettaHaggkvistConjecture at hnotCH
    push Not at hnotCH
    obtain ⟨n, r, G, hn, hr, hloop, hmin, hnocyc⟩ := hnotCH
    exact ⟨n, r, G, hn, hr, hloop, hmin, hnocyc⟩
  let n : ℕ := Nat.find hex
  have hn_spec : badOrder n := Nat.find_spec hex
  have hn_min : ∀ m < n, ¬ badOrder m := fun m hm => Nat.find_min hex hm
  obtain ⟨r, G, hn, hr, hloop, hmin, hnocyc⟩ := hn_spec
  let q : ℕ := CH.ceilDiv n r
  have hgt2r : ¬ n ≤ 2 * r := fun hle => hnocyc (ch_q_le_two hn hr hloop hmin hle)
  have hq3 : 3 ≤ q := by
    dsimp [q, CH.ceilDiv]; exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hnq : n ≤ q * r := by
    dsimp [q, CH.ceilDiv]
    have hdiv := Nat.div_add_mod (n + r - 1) r
    rw [mul_comm] at hdiv
    have hmod := Nat.mod_lt (n + r - 1) hr
    omega
  have hn_gt : (q - 1) * r < n := by
    have hle : q * r ≤ n + r - 1 := by
      dsimp [q, CH.ceilDiv]; exact Nat.div_mul_le_self (n + r - 1) r
    have hsplit : (q - 1) * r + r = q * r := by
      have : (q - 1 + 1) * r = q * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      linarith
    omega
  have hf0 : IsQFree (chAdj G n) q := ch_noCycle_to_isQFree hloop hnocyc
  have hdeg0 : ∀ v : Fin n, r ≤ (outN (chAdj G n) v).card := ch_minOutdeg_to_finset_card hmin
  let trimOut : Fin n → Finset (Fin n) :=
    fun v => Classical.choose (Finset.exists_subset_card_eq (hdeg0 v))
  have htrim_spec : ∀ v : Fin n, trimOut v ⊆ outN (chAdj G n) v ∧ (trimOut v).card = r :=
    fun v => Classical.choose_spec (Finset.exists_subset_card_eq (hdeg0 v))
  let adjTrim : Fin n → Fin n → Prop := fun u v => v ∈ trimOut u
  have hsub0 : ∀ u v, adjTrim u v → chAdj G n u v :=
    fun u v h => mem_outN.mp ((htrim_spec u).1 h)
  have hfTrim : IsQFree adjTrim q := isQFree_mono hsub0 hf0
  have hreg_trim : ∀ v : Fin n, (outN adjTrim v).card = r := by
    intro v
    have heq : outN adjTrim v = trimOut v := by ext u; simp [outN, adjTrim]
    rw [heq]; exact (htrim_spec v).2
  obtain ⟨adj, hsub, hfree, hcomplete⟩ := exists_shortReturnComplete adjTrim hfTrim
  have hdeg : ∀ v : Fin n, r ≤ (outN adj v).card := by
    intro v
    rw [← hreg_trim v]
    exact Finset.card_le_card fun u hu => mem_outN.mpr (hsub v u (mem_outN.mp hu))
  have hindep : HasIndepTriple adj := by
    by_contra hnot_tri
    have hsum1 : 0 < ∑ _ : Fin n, (1 : ℕ) := by simpa using hn
    obtain ⟨i, _, hi⟩ := oneSided_integer_of_not_indepTriple hq3 adj hfree hnot_tri (fun _ => 1) hsum1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hi
    have hqmul := Nat.mul_le_mul_left q (hdeg i)
    omega
  have hchild_fwd : ∀ (E : Fin n → Fin n → Prop) [DecidableRel E], IsQFree E q →
      ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
        ∃ x ∈ S, q * (outN E x ∩ S).card < S.card := by
    intro E _ hfE S hSne hSlt
    by_contra! hbad
    let m : ℕ := S.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hSne
    obtain ⟨x0, hx0S, hx0min⟩ :=
      Finset.exists_min_image S (fun x => (outN E x ∩ S).card) hSne
    let r' : ℕ := (outN E x0 ∩ S).card
    have hmr' : m ≤ q * r' := hbad x0 hx0S
    have hr'_pos : 0 < r' := by
      by_contra hz
      have h0 : r' = 0 := by omega
      rw [h0, Nat.mul_zero] at hmr'
      omega
    have hceil_le : CH.ceilDiv m r' ≤ q := by
      dsimp [CH.ceilDiv]
      have hmul_eq : (q + 1) * r' = q * r' + r' := by ring
      have hlt : m + r' - 1 < (q + 1) * r' := by omega
      have hdiv_lt : (m + r' - 1) / r' < q + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      omega
    let e : Fin m ≃ {x : Fin n // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let E' : Fin m → Fin m → Prop := fun a b => E (e a).1 (e b).1
    have hfE' : IsQFree E' q := by
      simpa [E'] using isQFree_transport e.symm (isQFree_subtype hfE (· ∈ S))
    let G' : CH.Digraph := fun a b =>
      if ha : a < m then if hb : b < m then decide (E' ⟨a, ha⟩ ⟨b, hb⟩) else false else false
    obtain ⟨hloop', hnocyc_q⟩ := noDirectedCycle_of_isQFree (by omega : 1 ≤ q) E' hfE'
    have hnocyc' : ¬ CH.HasDirectedCycleAtMost G' m (CH.ceilDiv m r') :=
      fun ⟨verts, hcyc, hlen⟩ => hnocyc_q ⟨verts, hcyc, hlen.trans hceil_le⟩
    have hmin' : CH.MinOutdegreeAtLeast G' m r' := by
      intro v hv
      let a : Fin m := ⟨v, hv⟩
      have hcard_eq : (outN E' a).card = (outN E (e a).1 ∩ S).card := by
        have himg : (outN E' a).image (fun b : Fin m => (e b).1) = outN E (e a).1 ∩ S := by
          ext y
          simp only [Finset.mem_image, mem_outN, Finset.mem_inter]
          constructor
          · rintro ⟨b, hab, rfl⟩; exact ⟨hab, (e b).2⟩
          · rintro ⟨hay, hyS⟩
            exact ⟨e.symm ⟨y, hyS⟩, by simpa [E'] using hay, by simp⟩
        rw [← himg, Finset.card_image_of_injective _ (fun b1 b2 h => e.injective (Subtype.ext h))]
      have hge : r' ≤ (outN E' a).card := by rw [hcard_eq]; exact hx0min (e a).1 (e a).2
      obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hge
      refine ⟨T'.toList.map Fin.val, ?_, ?_, ?_⟩
      · rw [List.length_map, Finset.length_toList, hT'card]
      · exact (Finset.nodup_toList T').map Fin.val_injective
      · intro w hw
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
        have hb' : b ∈ outN E' a := hT'sub (Finset.mem_toList.mp hb)
        refine ⟨b.isLt, ?_⟩
        simp only [G', hv, b.isLt, ↓reduceDIte, decide_eq_true_eq]
        exact mem_outN.mp hb'
    exact hn_min m hSlt ⟨r', G', hm_pos, hr'_pos, hloop', hmin', hnocyc'⟩
  have hchild_rev : ∀ (E : Fin n → Fin n → Prop) [DecidableRel E], IsQFree E q →
      ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
        ∃ x ∈ S, q * (inN E x ∩ S).card < S.card := by
    intro E _ hfE S hSne hSlt
    obtain ⟨x, hxS, hlt⟩ := hchild_fwd (revAdj E) (isQFree_revAdj hfE) S hSne hSlt
    have heq : outN (revAdj E) x = inN E x := by ext y; simp [mem_outN, mem_inN, revAdj]
    rw [heq] at hlt
    exact ⟨x, hxS, hlt⟩
  exact hno q r n ⟨{
    hq := hq3
    hr := hr
    hn := hn
    hnq := hnq
    hn_gt := hn_gt
    adjTrim := adjTrim
    decTrim := inferInstance
    adj := adj
    decAdj := inferInstance
    hsub := hsub
    hfree := hfree
    hcomplete := hcomplete
    hreg_trim := hreg_trim
    hdeg := hdeg
    hindep := hindep
    hchild_fwd := hchild_fwd
    hchild_rev := hchild_rev
  }⟩

namespace LeastLiteralCHCounterexample

/-- Every nonempty proper subset `S` satisfies the neighborhood-matroid proper-child bound
`q * (r - |N⁺(S) \ S|) < |S|` (`CyclicOverlap.md` (1), all `q ≥ 3`). -/
theorem proper_deficiency_bound {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSlt : S.card < n) :
    q * (r - (S.biUnion (outN O.adj) \ S).card) < S.card := by
  obtain ⟨x, hxS, hlt⟩ := O.hchild_fwd O.adj O.hfree S hSne hSlt
  have hsplit : (outN O.adj x).card ≤
      (outN O.adj x ∩ S).card + (S.biUnion (outN O.adj) \ S).card := by
    have hsub : outN O.adj x ⊆ (outN O.adj x ∩ S) ∪ (S.biUnion (outN O.adj) \ S) := by
      intro y hy
      by_cases hyS : y ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyS⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxS, hy⟩, hyS⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hrx := O.hdeg x
  have hle : r - (S.biUnion (outN O.adj) \ S).card ≤ (outN O.adj x ∩ S).card := by omega
  calc q * (r - (S.biUnion (outN O.adj) \ S).card)
      ≤ q * (outN O.adj x ∩ S).card := Nat.mul_le_mul_left q hle
    _ < S.card := hlt

/-- **Order Pinching (all `q ≥ 3`, `CyclicOverlap.md` §5):**
Applying `proper_deficiency_bound` to `V \ {v}` pinches `n` into the width-`(q - 2)` interval
`q * (r - 1) + 2 ≤ n ≤ q * r` (so `n ∈ {3r - 1, 3r}` at `q = 3`), with `q < n` and `2 ≤ r`. -/
theorem order_pinched {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n) :
    q * (r - 1) + 2 ≤ n ∧ n ≤ q * r ∧ q < n ∧ 2 ≤ r := by
  have hq3 := O.hq
  have hr1 := O.hr
  have hn3 : 3 ≤ n := by
    have hmul : 2 * 1 ≤ (q - 1) * r := Nat.mul_le_mul (by omega) hr1
    have hgt := O.hn_gt
    omega
  let v0 : Fin n := ⟨0, O.hn⟩
  let S : Finset (Fin n) := Finset.univ.erase v0
  have hScard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSlt : S.card < n := by omega
  have hdef := O.proper_deficiency_bound S hSne hSlt
  have hext_le : (S.biUnion (outN O.adj) \ S).card ≤ 1 := by
    have hsub : S.biUnion (outN O.adj) \ S ⊆ {v0} := by
      intro x hx
      have hxNotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hxNotS
      exact Finset.mem_singleton.mpr hxNotS
    exact (Finset.card_le_card hsub).trans (by simp)
  have hpinch : q * (r - 1) + 2 ≤ n := by
    have hle : r - 1 ≤ r - (S.biUnion (outN O.adj) \ S).card := by omega
    have hmul := Nat.mul_le_mul_left q hle
    omega
  have hq_lt_n : q < n := by
    by_contra hle
    have hstep : ∀ v : Fin n, ∃ w : Fin n, O.adj v w := fun v => by
      have hne : (outN O.adj v).Nonempty := Finset.card_pos.mp (by have := O.hdeg v; omega)
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, mem_outN.mp hw⟩
    let f : Fin n → Fin n := fun v => Classical.choose (hstep v)
    have hf_arc : ∀ v : Fin n, O.adj v (f v) := fun v => Classical.choose_spec (hstep v)
    have hwalk_f : ∀ (k : ℕ) (v : Fin n), hasWalk O.adj k v (f^[k] v) := by
      intro k
      induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply]
        exact ⟨f v, hf_arc v, ih (f v)⟩
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (n + 1) => f^[k.val] v0) (by simp)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hw := hwalk_f (j.val - i.val) (f^[i.val] v0)
      rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega, ← heq] at hw
      exact O.hfree (j.val - i.val) (by omega) (by have := j.isLt; omega) (f^[i.val] v0) hw
    · have hw := hwalk_f (i.val - j.val) (f^[j.val] v0)
      rw [← Function.iterate_add_apply, show i.val - j.val + j.val = i.val by omega, heq] at hw
      exact O.hfree (i.val - j.val) (by omega) (by have := i.isLt; omega) (f^[j.val] v0) hw
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr_eq : r = 1 := by omega
    have := O.hnq
    rw [hr_eq, Nat.mul_one] at this
    omega
  exact ⟨hpinch, O.hnq, hq_lt_n, hr2⟩

/-- Every proper nonempty subset has an outgoing arc in `O.adjTrim`. -/
theorem exists_exit_arc_trim {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSlt : S.card < n) :
    (S.biUnion (outN O.adjTrim) \ S).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨x, hxS, hlt⟩ := O.hchild_fwd O.adjTrim (isQFree_mono O.hsub O.hfree) S hSne hSlt
  have hsub : outN O.adjTrim x ⊆ S := by
    intro y hy
    by_contra hyNotS
    have : y ∈ S.biUnion (outN O.adjTrim) \ S :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxS, hy⟩, hyNotS⟩
    simp [hempty] at this
  have hinter : outN O.adjTrim x ∩ S = outN O.adjTrim x := Finset.inter_eq_left.mpr hsub
  rw [hinter, O.hreg_trim x] at hlt
  have := O.hnq
  omega

/-- Both the trimmed graph `O.adjTrim` and the completed graph `O.adj` are strongly connected. -/
theorem strongly_connected_trim {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n) :
    StronglyConnected O.adjTrim := by
  classical
  intro u v
  let R : Finset (Fin n) := Finset.univ.filter (fun y => ∃ k, hasWalk O.adjTrim k u y)
  have hRne : R.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, 0, rfl⟩⟩
  have hRcard : R.card = n := by
    by_contra hne
    have hlt : R.card < n := lt_of_le_of_ne
      (by simpa using Finset.card_le_card (Finset.subset_univ R)) hne
    obtain ⟨y, hy⟩ := O.exists_exit_arc_trim R hRne hlt
    obtain ⟨hyOut, hyNotR⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hxR, hxy⟩ := Finset.mem_biUnion.mp hyOut
    obtain ⟨_, k, hux⟩ := Finset.mem_filter.mp hxR
    exact hyNotR (Finset.mem_filter.mpr
      ⟨Finset.mem_univ y, k + 1, hasWalk_append hux ⟨y, mem_outN.mp hxy, rfl⟩⟩)
  have hRuniv : R = Finset.univ := Finset.eq_univ_of_card R (by simpa using hRcard)
  have hvR : v ∈ R := hRuniv ▸ Finset.mem_univ v
  exact (Finset.mem_filter.mp hvR).2

theorem strongly_connected {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n) :
    StronglyConnected O.adj := fun u v => by
  obtain ⟨k, hw⟩ := O.strongly_connected_trim u v
  exact ⟨k, hasWalk_mono O.hsub hw⟩

/-- Every vertex has positive indegree in `O.adjTrim`. -/
theorem inDeg_trim_pos {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n) (v : Fin n) :
    1 ≤ (inN O.adjTrim v).card := by
  have hpinch := O.order_pinched
  let S : Finset (Fin n) := Finset.univ.erase v
  have hScard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := O.exists_exit_arc_trim S hSne (by omega)
  obtain ⟨hyOut, hyNotS⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨x, _, hxy⟩ := Finset.mem_biUnion.mp hyOut
  have hyv : y = v := by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hyNotS
    exact hyNotS
  subst hyv
  exact Finset.card_pos.mpr ⟨x, mem_inN.mpr (mem_outN.mp hxy)⟩

/-- **Complete Exterior Theorem for ALL `q ≥ 3` (`LocalizedParents.md` (2), (7)):**
For any parent family `P`, put `U₀ = ⋃_{i ∈ P} B_{q-2}(i)` and `W = V \ (U₀ ∪ N⁺(U₀))`.
Then `W = ⋂_{i ∈ P} ({i} ∪ N⁻(i))` and `W \ P → P` is complete. -/
theorem complete_exterior_all_q {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (P : Finset (Fin n)) :
    let U0 := P.biUnion (fun i => outBall O.adj (q - 2) i)
    let HU := U0 ∪ U0.biUnion (outN O.adj)
    let W := Finset.univ \ HU
    (∀ w : Fin n, w ∈ W ↔ ∀ i ∈ P, w = i ∨ O.adj w i) ∧
    (∀ w ∈ W \ P, ∀ i ∈ P, O.adj w i) := by
  intro U0 HU W
  have hq3 := O.hq
  have hiff : ∀ w : Fin n, w ∈ W ↔ ∀ i ∈ P, w = i ∨ O.adj w i := by
    intro w
    constructor
    · intro hwW i hiP
      have hnotHU : w ∉ HU := (Finset.mem_sdiff.mp hwW).2
      rcases O.hcomplete i w with hwi | ⟨k, hkq, hwalk⟩
      · exact Or.inr hwi
      · by_cases hk0 : k = 0
        · subst hk0; exact Or.inl hwalk.symm
        · by_cases hkle : k ≤ q - 2
          · exfalso
            apply hnotHU
            refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiP, ?_⟩)
            classical
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, k, by omega, hkle, hwalk⟩
          · exfalso
            have hk_eq : k = q - 1 := by omega
            subst hk_eq
            have hpeel : ∀ (t : ℕ) (a b : Fin n), hasWalk O.adj (t + 1) a b →
                ∃ u : Fin n, hasWalk O.adj t a u ∧ O.adj u b := by
              intro t
              induction t with
              | zero =>
                intro a b ⟨u, hau, hub⟩
                have : u = b := hub
                subst this
                exact ⟨a, rfl, hau⟩
              | succ t ih =>
                intro a b ⟨v, hav, hvb⟩
                obtain ⟨u, hvu, hub⟩ := ih v b hvb
                exact ⟨u, ⟨v, hav, hvu⟩, hub⟩
            have hwalk' : hasWalk O.adj ((q - 2) + 1) i w := by
              rwa [show q - 2 + 1 = q - 1 by omega]
            obtain ⟨u, hiu, huw⟩ := hpeel (q - 2) i w hwalk'
            apply hnotHU
            refine Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨u, ?_, mem_outN.mpr huw⟩)
            refine Finset.mem_biUnion.mpr ⟨i, hiP, ?_⟩
            classical
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, q - 2, by omega, le_rfl, hiu⟩
    · intro hall
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      intro hwHU
      rcases Finset.mem_union.mp hwHU with hwU0 | hwNext
      · obtain ⟨i, hiP, hwi⟩ := Finset.mem_biUnion.mp hwU0
        classical
        obtain ⟨_, k, hk1, hkle, hwalk⟩ := Finset.mem_filter.mp hwi
        rcases hall i hiP with rfl | hwi_arc
        · exact O.hfree k hk1 (by omega) w hwalk
        · exact O.hfree (k + 1) (by omega) (by omega) i
            (hasWalk_append (j := k) (k := 1) hwalk ⟨i, hwi_arc, rfl⟩)
      · obtain ⟨u, huU0, huw⟩ := Finset.mem_biUnion.mp hwNext
        obtain ⟨i, hiP, hiu⟩ := Finset.mem_biUnion.mp huU0
        classical
        obtain ⟨_, k, hk1, hkle, hwalk⟩ := Finset.mem_filter.mp hiu
        have hwalk1 : hasWalk O.adj (k + 1) i w :=
          hasWalk_append (j := k) (k := 1) hwalk ⟨w, mem_outN.mp huw, rfl⟩
        rcases hall i hiP with rfl | hwi_arc
        · exact O.hfree (k + 1) (by omega) (by omega) w hwalk1
        · exact O.hfree (k + 2) (by omega) (by omega) i
            (hasWalk_append (j := k + 1) (k := 1) hwalk1 ⟨i, hwi_arc, rfl⟩)
  refine ⟨hiff, fun w hw i hiP => ?_⟩
  obtain ⟨hwW, hwNotP⟩ := Finset.mem_sdiff.mp hw
  exact ((hiff w).mp hwW i hiP).resolve_left fun heq => hwNotP (heq ▸ hiP)

/-- **Indegree-Corrected Anchor Localization for ALL `q ≥ 3` (`LocalizedParents.md` (3)):**
On the trimmed `r`-out-regular graph `adjTrim`, putting `k(i) = (e_i + 1 - r)_+` and
`l(v) = (r - e_v)_+`, there exists an anchor `v` with `r + 2 * l(v) ≤ ∑_{i ∈ N⁺(v)} k(i)`. -/
theorem exists_localized_anchor {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n) :
    let e : Fin n → ℕ := fun v => (inN O.adjTrim v).card
    let k : Fin n → ℕ := fun v => if r ≤ e v then e v + 1 - r else 0
    let l : Fin n → ℕ := fun v => r - e v
    ∃ v : Fin n, r + 2 * l v ≤ ∑ i ∈ outN O.adjTrim v, k i := by
  intro e k l
  let a : Fin n → ℕ := fun v => e v - r
  have hsum_e : ∑ v : Fin n, e v = n * r := by
    have h1 : ∑ v : Fin n, (inN O.adjTrim v).card = ∑ v : Fin n, (outN O.adjTrim v).card := by
      simp_rw [inN, outN, Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    simp [O.hreg_trim]
  have hsum_al : ∑ v : Fin n, a v = ∑ v : Fin n, l v := by
    have hpt : ∀ v : Fin n, e v + l v = r + a v := fun v => by dsimp [a, l]; omega
    have hs := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hpt v
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    rw [hsum_e] at hs
    omega
  have hK_ge : n ≤ ∑ v : Fin n, k v := by
    have hpt : ∀ v : Fin n, 1 + a v ≤ k v + l v := fun v => by
      dsimp [a, k, l]; split_ifs <;> omega
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hs
    rw [hsum_al] at hs
    omega
  have hswap : ∑ v : Fin n, ∑ i ∈ outN O.adjTrim v, k i = ∑ i : Fin n, e i * k i := by
    have h1 : ∀ v : Fin n, ∑ i ∈ outN O.adjTrim v, k i =
        ∑ i : Fin n, if O.adjTrim v i then k i else 0 := fun v => by
      simp [outN, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    change ∑ _v ∈ inN O.adjTrim i, k i = e i * k i
    rw [Finset.sum_const, smul_eq_mul]
  have hsum_le : ∑ v : Fin n, (r + 2 * l v) ≤ ∑ v : Fin n, ∑ i ∈ outN O.adjTrim v, k i := by
    rw [hswap]
    have hpt : ∀ i : Fin n, r * k i + 2 * a i ≤ e i * k i := by
      intro i; dsimp [a, k]
      split_ifs with hge
      · set d : ℕ := e i - r
        have h1 : e i = r + d := by omega
        have h2 : e i + 1 - r = d + 1 := by omega
        rw [h2, h1]
        cases d with
        | zero => simp
        | succ m => nlinarith
      · have h0 : e i - r = 0 := by omega
        simp [h0]
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs1
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
    rw [hsum_al] at hs1
    have hnr : n * r ≤ r * ∑ i : Fin n, k i := by
      rw [Nat.mul_comm n r]; exact Nat.mul_le_mul_left r hK_ge
    omega
  by_contra! hbad
  have hlt : ∑ v : Fin n, ∑ i ∈ outN O.adjTrim v, k i < ∑ v : Fin n, (r + 2 * l v) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, O.hn⟩⟩) fun v _ => hbad v
  omega

/-- **Three-Bank Exact Outdegree Inequality (`PredecessorCuts.md` (2), all `q ≥ 3`):**
For any three sets `U, T, W` covering `Fin n`, every `w` satisfies
`|⋃_{t ∈ P_w} X_t| + |M_w ∪ ⋃_{v → w, v ∈ W} P_v| + r ≤ |U| + |T| + d⁺_W(w)`. -/
theorem three_bank_outdeg_cut {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (U T W : Finset (Fin n)) (hcov : ∀ v : Fin n, v ∈ U ∨ v ∈ T ∨ v ∈ W) (w : Fin n) :
    let Pw := T ∩ inN O.adj w
    let X : Fin n → Finset (Fin n) := fun t => U ∩ inN O.adj t
    let Mw := Pw ∪ Pw.biUnion (fun t => T ∩ inN O.adj t)
    let Iw := (W ∩ inN O.adj w).biUnion (fun v => T ∩ inN O.adj v)
    (Pw.biUnion X).card + (Mw ∪ Iw).card + r ≤ U.card + T.card + (W ∩ outN O.adj w).card := by
  intro Pw X Mw Iw
  have hq3 := O.hq
  have hU_disj : Disjoint (Pw.biUnion X) (U ∩ outN O.adj w) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨t, htPw, hut⟩ := Finset.mem_biUnion.mp hu1
    have htw : O.adj t w := mem_inN.mp (Finset.mem_inter.mp htPw).2
    have hut' : O.adj u t := mem_inN.mp (Finset.mem_inter.mp hut).2
    have hwu : O.adj w u := mem_outN.mp (Finset.mem_inter.mp hu2).2
    exact isQFree_no_tri hq3 O.hfree hwu hut' htw
  have hU_sub : (Pw.biUnion X) ∪ (U ∩ outN O.adj w) ⊆ U := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨t, _, hut⟩ := Finset.mem_biUnion.mp h1
      exact (Finset.mem_inter.mp hut).1
    · exact (Finset.mem_inter.mp h2).1
  have hU_card : (Pw.biUnion X).card + (U ∩ outN O.adj w).card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hU_disj]
    exact Finset.card_le_card hU_sub
  have hT_disj : Disjoint (Mw ∪ Iw) (T ∩ outN O.adj w) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hwt : O.adj w t := mem_outN.mp (Finset.mem_inter.mp ht2).2
    rcases Finset.mem_union.mp ht1 with hM | hI
    · rcases Finset.mem_union.mp hM with hP | hM2
      · have htw : O.adj t w := mem_inN.mp (Finset.mem_inter.mp hP).2
        exact isQFree_asym (by omega) O.hfree hwt htw
      · obtain ⟨t', ht'P, htt'⟩ := Finset.mem_biUnion.mp hM2
        have ht'w : O.adj t' w := mem_inN.mp (Finset.mem_inter.mp ht'P).2
        have htt'' : O.adj t t' := mem_inN.mp (Finset.mem_inter.mp htt').2
        exact isQFree_no_tri hq3 O.hfree hwt htt'' ht'w
    · obtain ⟨v, hvW, htv⟩ := Finset.mem_biUnion.mp hI
      have hvw : O.adj v w := mem_inN.mp (Finset.mem_inter.mp hvW).2
      have htv' : O.adj t v := mem_inN.mp (Finset.mem_inter.mp htv).2
      exact isQFree_no_tri hq3 O.hfree hwt htv' hvw
  have hT_sub : (Mw ∪ Iw) ∪ (T ∩ outN O.adj w) ⊆ T := by
    intro t ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · rcases Finset.mem_union.mp h1 with hM | hI
      · rcases Finset.mem_union.mp hM with hP | hM2
        · exact (Finset.mem_inter.mp hP).1
        · obtain ⟨_, _, htt'⟩ := Finset.mem_biUnion.mp hM2
          exact (Finset.mem_inter.mp htt').1
      · obtain ⟨_, _, htv⟩ := Finset.mem_biUnion.mp hI
        exact (Finset.mem_inter.mp htv).1
    · exact (Finset.mem_inter.mp h2).1
  have hT_card : (Mw ∪ Iw).card + (T ∩ outN O.adj w).card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint hT_disj]
    exact Finset.card_le_card hT_sub
  have hout_le : (outN O.adj w).card ≤
      (U ∩ outN O.adj w).card + (T ∩ outN O.adj w).card + (W ∩ outN O.adj w).card := by
    have hsub : outN O.adj w ⊆
        ((U ∩ outN O.adj w) ∪ (T ∩ outN O.adj w)) ∪ (W ∩ outN O.adj w) := by
      intro x hx
      rcases hcov x with hxU | hxT | hxW
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxU, hx⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxT, hx⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxW, hx⟩)
    calc (outN O.adj w).card
        ≤ (((U ∩ outN O.adj w) ∪ (T ∩ outN O.adj w)) ∪ (W ∩ outN O.adj w)).card :=
          Finset.card_le_card hsub
      _ ≤ ((U ∩ outN O.adj w) ∪ (T ∩ outN O.adj w)).card + (W ∩ outN O.adj w).card :=
          Finset.card_union_le _ _
      _ ≤ (U ∩ outN O.adj w).card + (T ∩ outN O.adj w).card + (W ∩ outN O.adj w).card := by
          linarith [Finset.card_union_le (U ∩ outN O.adj w) (T ∩ outN O.adj w)]
  have hdegw := O.hdeg w
  omega

/-- **Shared-Parent Disjointness (`ChildSlack.md` (10)–(11), all `q ≥ 3`):**
Whenever `B → C` is complete, `N⁻(B)` and `N⁺(C)` are disjoint. -/
theorem shared_parent_disjoint {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (B C : Finset (Fin n)) (hBC : ∀ b ∈ B, ∀ c ∈ C, O.adj b c) :
    Disjoint (B.biUnion (inN O.adj)) (C.biUnion (outN O.adj)) := by
  rw [Finset.disjoint_left]
  intro x hxB hxC
  obtain ⟨b, hbB, hxb⟩ := Finset.mem_biUnion.mp hxB
  obtain ⟨c, hcC, hcx⟩ := Finset.mem_biUnion.mp hxC
  exact isQFree_no_tri O.hq O.hfree (mem_inN.mp hxb) (hBC b hbB c hcC) (mem_outN.mp hcx)

/-- Exact partition identity at every pivot (`ShortReturnComplete`, all `q ≥ 3`):
`1 + |N⁻(i)| + |B_{q-1}(i)| = n`. -/
theorem neighborhood_card_eq {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n) (i : Fin n) :
    1 + (inN O.adj i).card + (outBall O.adj (q - 1) i).card = n := by
  have hunion := neighborhood_eq_erase_of_shortReturnComplete (by have := O.hq; omega)
    O.adj O.hfree O.hcomplete i
  have hdisj : Disjoint (outBall O.adj (q - 1) i) (inN O.adj i) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    classical
    obtain ⟨_, k, hk1, hkle, hw⟩ := Finset.mem_filter.mp hu1
    have hq3 := O.hq
    exact O.hfree (k + 1) (by omega) (by omega) i
      (hasWalk_append (j := k) (k := 1) hw ⟨i, mem_inN.mp hu2, rfl⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hn := O.hn
  omega

/-- **High-Pivot Expansion Deficit at `q = 3` (`CyclicOverlap.md` §5, `ChildSlack.md`):**
In any least-order `CH(3)` counterexample, every vertex `i` with indegree `≥ r` must have
`|N⁺(i) ∪ N⁺(N⁺(i))| < 2 * r` (so its out-neighborhood is forced dependent in the neighborhood
matroid). Equivalently, producing ONE high-indegree pivot with `2 * r ≤ |N⁺[N⁺(i)]|` closes `CH(3)`. -/
theorem high_pivot_outN_deficit_at_three {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n)
    (i : Fin n) (hhigh : r ≤ (inN O.adj i).card) :
    (outN O.adj i ∪ (outN O.adj i).biUnion (outN O.adj)).card < 2 * r := by
  have hball : outBall O.adj 2 i = outN O.adj i ∪ (outN O.adj i).biUnion (outN O.adj) := by
    ext u
    classical
    simp only [outBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_outN, Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hk1, hk2, hw⟩
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · obtain ⟨w, hiw, hwu⟩ := hw
        have : w = u := hwu
        subst this
        exact Or.inl hiw
      · obtain ⟨w, hiw, z, hwz, hzu⟩ := hw
        have : z = u := hzu
        subst this
        exact Or.inr ⟨w, hiw, hwz⟩
    · rintro (hiu | ⟨w, hiw, hwu⟩)
      · exact ⟨1, le_rfl, by omega, ⟨u, hiu, rfl⟩⟩
      · exact ⟨2, by omega, le_rfl, ⟨w, hiw, u, hwu, rfl⟩⟩
  have hcard := O.neighborhood_card_eq i
  have hnq := O.hnq
  rw [show 3 - 1 = 2 by rfl, hball] at hcard
  omega

private lemma hasWalk_to_path {V : Type*} {D : V → V → Prop} :
    ∀ (d : ℕ) (a b : V), hasWalk D d a b →
      ∃ p : Fin (d + 1) → V,
        p ⟨0, Nat.zero_lt_succ d⟩ = a ∧
        p ⟨d, Nat.lt_succ_self d⟩ = b ∧
        ∀ t : Fin d, D (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)
  | 0, a, b, h => by
    change a = b at h
    subst h
    exact ⟨fun _ => a, rfl, rfl, fun t => Fin.elim0 t⟩
  | d + 1, a, b, ⟨c, hac, hcb⟩ => by
    obtain ⟨p, hp0, hpd, hsteps⟩ := hasWalk_to_path d c b hcb
    let q : Fin (d + 2) → V := fun i =>
      if h : i.val = 0 then a else p ⟨i.val - 1, by omega⟩
    refine ⟨q, by simp [q], by simp [q, hpd], fun t => ?_⟩
    by_cases ht0 : t.val = 0
    · simp only [q, ht0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      have h0eq : p ⟨0, Nat.zero_lt_succ d⟩ = c := hp0
      simpa only [h0eq] using hac
    · have ht0' : ¬ (t.val + 1 = 0) := by omega
      simp only [q, ht0, ht0', ↓reduceDIte, Nat.add_sub_cancel]
      have hst := hsteps ⟨t.val - 1, by omega⟩
      simpa [show t.val - 1 + 1 = t.val by omega] using hst

private lemma path_hasWalk {V : Type*} {D : V → V → Prop} {d : ℕ}
    (p : Fin (d + 1) → V) (hsteps : ∀ t : Fin d, D (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)) :
    ∀ (k s : ℕ) (hsk : s + k ≤ d),
      hasWalk D k (p ⟨s, by omega⟩) (p ⟨s + k, by omega⟩)
  | 0, s, _ => rfl
  | k + 1, s, hsk => by
    refine ⟨p ⟨s + 1, by omega⟩, hsteps ⟨s, by omega⟩, ?_⟩
    have hw := path_hasWalk p hsteps k (s + 1) (by omega)
    have hfin : (⟨s + 1 + k, by omega⟩ : Fin (d + 1)) = ⟨s + (k + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hfin] at hw

/-- **Nonedge-Graph Vertex Connectivity (`CompletedPivots.md` §1, all `q ≥ 4`):**
Every vertex separator `T` splitting the remaining vertices into nonempty disjoint sets `K, L`
with every cross pair adjacent in `O.adj` has cardinality at least `q - 2`. -/
theorem nonedge_vertex_connectivity {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (hq4 : 4 ≤ q) (K L T : Finset (Fin n)) (hKne : K.Nonempty) (hLne : L.Nonempty)
    (hKL : Disjoint K L) (hcov : ∀ v : Fin n, v ∈ K ∨ v ∈ L ∨ v ∈ T)
    (hcross : ∀ k ∈ K, ∀ l ∈ L, O.adj k l ∨ O.adj l k) :
    q - 2 ≤ T.card := by
  classical
  let SimpleCrossCycle : ℕ → Prop := fun m =>
    ∃ (_ : 2 ≤ m) (f : Fin m → Fin n),
      Function.Injective f ∧
      (∀ i : Fin m, O.adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
      (∃ i : Fin m, f i ∈ K) ∧ (∃ j : Fin m, f j ∈ L)
  have hex_scc : ∃ m, SimpleCrossCycle m := by
    obtain ⟨k0, hk0⟩ := hKne
    obtain ⟨l0, hl0⟩ := hLne
    have hbuild : ∀ a b : Fin n, O.adj a b → (a ∈ K ∨ b ∈ K) → (a ∈ L ∨ b ∈ L) →
        ∃ m, SimpleCrossCycle m := by
      intro a b hab hK hL
      have hreach := O.strongly_connected b a
      let d := Nat.find hreach
      have hd_walk : hasWalk O.adj d b a := Nat.find_spec hreach
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0] at hd_walk
        have hba : b = a := hd_walk
        subst hba
        exact isQFree_irrefl (by have := O.hq; omega) O.hfree b hab
      obtain ⟨p, hp0, hpd, hsteps⟩ := hasWalk_to_path d b a hd_walk
      have hinj : Function.Injective p := by
        intro i j heq
        by_contra hne
        have hbad : ∀ s t : Fin (d + 1), s.val < t.val → p s = p t → False := by
          intro s t hst hpst
          have hw1 : hasWalk O.adj s.val b (p s) := by
            have hw := path_hasWalk p hsteps s.val 0 (by omega)
            have h0 : (⟨0, by omega⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ := rfl
            have hs : (⟨0 + s.val, by omega⟩ : Fin (d + 1)) = s := Fin.ext (by dsimp; omega)
            rw [h0, hp0, hs] at hw
            exact hw
          have hw2 : hasWalk O.adj (d - t.val) (p t) a := by
            have hw := path_hasWalk p hsteps (d - t.val) t.val (by omega)
            have hfin : (⟨t.val + (d - t.val), by omega⟩ : Fin (d + 1)) =
                ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp; omega)
            rw [hfin, hpd] at hw
            exact hw
          rw [hpst] at hw1
          exact Nat.find_min hreach (show s.val + (d - t.val) < d by omega)
            (hasWalk_append hw1 hw2)
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hbad i j hlt heq
        · exact hbad j i hgt heq.symm
      refine ⟨d + 1, by omega, p, hinj, ?_, ?_, ?_⟩
      · intro i
        by_cases hlt : i.val < d
        · have hmod : (i.val + 1) % (d + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (d + 1)) =
              ⟨i.val + 1, by omega⟩ := Fin.ext hmod
          rw [hfin]
          exact hsteps ⟨i.val, hlt⟩
        · have hi_eq : i.val = d := by omega
          have hfin1 : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hi_eq
          have hfin2 : (⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (d + 1)) =
              ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext (by dsimp; rw [hi_eq, Nat.mod_self])
          rw [hfin2, hfin1, hpd, hp0]
          exact hab
      · rcases hK with haK | hbK
        · exact ⟨⟨d, Nat.lt_succ_self d⟩, by rwa [hpd]⟩
        · exact ⟨⟨0, Nat.zero_lt_succ d⟩, by rwa [hp0]⟩
      · rcases hL with haL | hbL
        · exact ⟨⟨d, Nat.lt_succ_self d⟩, by rwa [hpd]⟩
        · exact ⟨⟨0, Nat.zero_lt_succ d⟩, by rwa [hp0]⟩
    rcases hcross k0 hk0 l0 hl0 with hkl | hlk
    · exact hbuild k0 l0 hkl (Or.inl hk0) (Or.inr hl0)
    · exact hbuild l0 k0 hlk (Or.inr hk0) (Or.inl hl0)
  let m := Nat.find hex_scc
  obtain ⟨hm2, f, hinj, hstep, ⟨iK0, hiK0⟩, ⟨iL0, hiL0⟩⟩ := Nat.find_spec hex_scc
  have hm_pos : 0 < m := by omega
  have hwalk_f : ∀ (d : ℕ) (i : Fin m),
      hasWalk O.adj d (f i) (f ⟨(i.val + d) % m, Nat.mod_lt _ hm_pos⟩) := by
    intro d
    induction d with
    | zero =>
      intro i; change f i = f ⟨(i.val + 0) % m, _⟩
      congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
    | succ d ih =>
      intro i
      let nxt : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
      refine ⟨f nxt, hstep i, ?_⟩
      have hfin : (⟨(nxt.val + d) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
          ⟨(i.val + (d + 1)) % m, Nat.mod_lt _ hm_pos⟩ := by
        ext; dsimp [nxt]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]
      rw [← hfin]; exact ih nxt
  have hmq : q + 1 ≤ m := by
    by_contra hlt
    have hw := hwalk_f m ⟨0, hm_pos⟩
    have h0 : (⟨(0 + m) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ := by ext; simp
    rw [h0] at hw
    exact O.hfree m (by omega) (by omega) (f ⟨0, hm_pos⟩) hw
  have hchord : ∀ a b : Fin m, a ≠ b → O.adj (f a) (f b) →
      (f a ∈ K ∨ f b ∈ K) → (f a ∈ L ∨ f b ∈ L) → cycDist a b = 1 := by
    intro a b hab harc hK hL
    have hd_pos : 1 ≤ cycDist a b := cycDist_pos_of_ne hab
    by_contra hne1
    have hd_ge2 : 2 ≤ cycDist a b := by omega
    have hsym := cycDist_symm_add hab
    let m' : ℕ := cycDist b a + 1
    have hm'_lt : m' < m := by omega
    have hm'_ge2 : 2 ≤ m' := by have := cycDist_pos_of_ne hab.symm; omega
    let g : Fin m' → Fin n := fun t => f ⟨(b.val + t.val) % m, Nat.mod_lt _ hm_pos⟩
    have hg_inj : Function.Injective g := by
      intro t1 t2 heq
      have hmod : (b.val + t1.val) % m = (b.val + t2.val) % m := congrArg Fin.val (hinj heq)
      have hb' := b.isLt; have h1 := t1.isLt; have h2 := t2.isLt
      ext
      by_cases c1 : b.val + t1.val < m <;> by_cases c2 : b.val + t2.val < m
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt c2] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hg0 : g ⟨0, by omega⟩ = f b := by
      dsimp [g]; congr 1; ext; simp [Nat.mod_eq_of_lt b.isLt]
    have hglast : g ⟨cycDist b a, by omega⟩ = f a := by
      dsimp [g]; congr 1; ext; exact cycDist_add_mod b a
    have hg_step : ∀ t : Fin m',
        O.adj (g t) (g ⟨(t.val + 1) % m', Nat.mod_lt _ (by omega)⟩) := by
      intro t
      by_cases hlt : t.val + 1 < m'
      · have hmod : (t.val + 1) % m' = t.val + 1 := Nat.mod_eq_of_lt hlt
        dsimp [g]
        have hstep_t := hstep ⟨(b.val + t.val) % m, Nat.mod_lt _ hm_pos⟩
        have hfin : (⟨((b.val + t.val) % m + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
            ⟨(b.val + (t.val + 1) % m') % m, Nat.mod_lt _ hm_pos⟩ := by
          ext; dsimp; rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rwa [hfin] at hstep_t
      · have ht_eq : t.val = cycDist b a := by omega
        have hfin1 : t = ⟨cycDist b a, by omega⟩ := Fin.ext ht_eq
        have hgt : g t = f a := by rw [hfin1]; exact hglast
        have hfin2 : (⟨(t.val + 1) % m', Nat.mod_lt _ (by omega)⟩ : Fin m') = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [show t.val + 1 = m' by omega, Nat.mod_self])
        rw [hfin2, hgt, hg0]
        exact harc
    have hK' : ∃ t : Fin m', g t ∈ K := by
      rcases hK with haK | hbK
      · exact ⟨⟨cycDist b a, by omega⟩, by rwa [hglast]⟩
      · exact ⟨⟨0, by omega⟩, by rwa [hg0]⟩
    have hL' : ∃ t : Fin m', g t ∈ L := by
      rcases hL with haL | hbL
      · exact ⟨⟨cycDist b a, by omega⟩, by rwa [hglast]⟩
      · exact ⟨⟨0, by omega⟩, by rwa [hg0]⟩
    exact Nat.find_min hex_scc hm'_lt ⟨hm'_ge2, g, hg_inj, hg_step, hK', hL'⟩
  let IK : Finset (Fin m) := Finset.univ.filter (fun i => f i ∈ K)
  let IL : Finset (Fin m) := Finset.univ.filter (fun j => f j ∈ L)
  have hIKL_adj : ∀ i ∈ IK, ∀ j ∈ IL, cycDist i j = 1 ∨ cycDist j i = 1 := by
    intro i hi j hj
    have hiK : f i ∈ K := (Finset.mem_filter.mp hi).2
    have hjL : f j ∈ L := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun h => Finset.disjoint_left.mp hKL hiK (h ▸ hjL)
    rcases hcross (f i) hiK (f j) hjL with h1 | h2
    · exact Or.inl (hchord i j hij h1 (Or.inl hiK) (Or.inr hjL))
    · exact Or.inr (hchord j i hij.symm h2 (Or.inr hiK) (Or.inl hjL))
  let nextIdx (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  let prevIdx (i : Fin m) : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
  have hnbr_eq : ∀ i j : Fin m, (cycDist i j = 1 ∨ cycDist j i = 1) →
      j = nextIdx i ∨ j = prevIdx i := by
    intro i j h
    have hi' := i.isLt; have hj' := j.isLt
    rcases h with h1 | h2
    · left; ext; dsimp [nextIdx]
      have := cycDist_add_mod i j; rw [h1] at this; exact this.symm
    · right; ext; dsimp [prevIdx]
      have := cycDist_add_mod j i; rw [h2] at this
      by_cases hj1 : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hj1] at this
        rw [show i.val + m - 1 = m + j.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj']
      · rw [show j.val + 1 = m by omega, Nat.mod_self] at this
        rw [show i.val + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
  have hIK_card_le : IK.card ≤ 2 := by
    have hsub : IK ⊆ {nextIdx iL0, prevIdx iL0} := by
      intro i hi
      have h := hIKL_adj i hi iL0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL0⟩)
      rcases hnbr_eq iL0 i (Or.symm h) with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hIL_card_le : IL.card ≤ 2 := by
    have hsub : IL ⊆ {nextIdx iK0, prevIdx iK0} := by
      intro j hj
      have h := hIKL_adj iK0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiK0⟩) j hj
      rcases hnbr_eq iK0 j h with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hsum_le3 : IK.card + IL.card ≤ 3 := by
    by_contra hgt
    have hIK2 : IK.card = 2 := by omega
    have hIL2 : IL.card = 2 := by omega
    have hiK0_mem : iK0 ∈ IK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiK0⟩
    have hnext_ne_prev : nextIdx iK0 ≠ prevIdx iK0 := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [nextIdx, prevIdx] at hval
      have hk' := iK0.isLt
      by_cases h1 : iK0.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1] at hval
        by_cases h0 : iK0.val = 0
        · rw [h0] at hval; simp only [Nat.zero_add] at hval
          rw [Nat.mod_eq_of_lt (show m - 1 < m by omega)] at hval; omega
        · rw [show iK0.val + m - 1 = m + (iK0.val - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [show iK0.val + 1 = m by omega, Nat.mod_self] at hval
        rw [show iK0.val + m - 1 = m + (m - 2) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hIL_sub : IL ⊆ {nextIdx iK0, prevIdx iK0} := by
      intro j hj
      rcases hnbr_eq iK0 j (hIKL_adj iK0 hiK0_mem j hj) with rfl | rfl <;> simp
    have hpair_card : ({nextIdx iK0, prevIdx iK0} : Finset (Fin m)).card = 2 :=
      Finset.card_pair hnext_ne_prev
    have hIL_eq : IL = {nextIdx iK0, prevIdx iK0} :=
      Finset.eq_of_subset_of_card_le hIL_sub (by omega)
    have hnext_mem : nextIdx iK0 ∈ IL := by rw [hIL_eq]; simp
    have hprev_mem : prevIdx iK0 ∈ IL := by rw [hIL_eq]; simp
    have hother : (IK.erase iK0).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hiK0_mem]; omega
    obtain ⟨i2, hi2_er⟩ := hother
    obtain ⟨hi2_ne, hi2_IK⟩ := Finset.mem_erase.mp hi2_er
    have h1 := hIKL_adj i2 hi2_IK (nextIdx iK0) hnext_mem
    have h2 := hIKL_adj i2 hi2_IK (prevIdx iK0) hprev_mem
    have hval1 : cycDist i2 (nextIdx iK0) = 1 ∨ cycDist (nextIdx iK0) i2 = 1 := h1
    have hval2 : cycDist i2 (prevIdx iK0) = 1 ∨ cycDist (prevIdx iK0) i2 = 1 := h2
    -- For m ≥ 5, iK0 is the unique vertex at cyclic distance 1 from both nextIdx iK0 and prevIdx iK0
    have hdist_eq : ∀ a b : Fin m, (cycDist a b = 1 ∨ cycDist b a = 1) →
        (a.val + 1) % m = b.val ∨ (b.val + 1) % m = a.val := by
      intro a b hab
      rcases hab with h | h
      · left; have := cycDist_add_mod a b; rwa [h] at this
      · right; have := cycDist_add_mod b a; rwa [h] at this
    have hc1 := hdist_eq i2 (nextIdx iK0) hval1
    have hc2 := hdist_eq i2 (prevIdx iK0) hval2
    dsimp [nextIdx, prevIdx] at hc1 hc2
    have hi2' := i2.isLt; have hk' := iK0.isLt; have hne := Fin.val_ne_of_ne hi2_ne
    have hm5 : 5 ≤ m := by omega
    have hsucc_inj : ∀ x y : ℕ, x < m → y < m → (x + 1) % m = (y + 1) % m → x = y := by
      intro x y hx hy hmod
      by_cases cx : x + 1 < m <;> by_cases cy : y + 1 < m
      · rw [Nat.mod_eq_of_lt cx, Nat.mod_eq_of_lt cy] at hmod; omega
      · rw [Nat.mod_eq_of_lt cx, show y + 1 = m by omega, Nat.mod_self] at hmod; omega
      · rw [show x + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt cy] at hmod; omega
      · omega
    have hi2_eq : i2.val = (iK0.val + 2) % m := by
      rcases hc1 with h1 | h1
      · exact absurd (hsucc_inj i2.val iK0.val hi2' hk' h1) hne
      · rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hstep3 : (iK0.val + 3) % m = (iK0.val + m - 1) % m := by
      rcases hc2 with h2 | h2
      · rw [hi2_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h2
        exact h2
      · have hprev_succ : ((iK0.val + m - 1) % m + 1) % m = iK0.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show iK0.val + m - 1 + 1 = iK0.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk']
        rw [hprev_succ] at h2
        exact absurd h2.symm hne
    have hstep4 : (iK0.val + 4) % m = iK0.val := by
      have hl : ((iK0.val + 3) % m + 1) % m = (iK0.val + 4) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hr : ((iK0.val + m - 1) % m + 1) % m = iK0.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show iK0.val + m - 1 + 1 = iK0.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk']
      have h0 := congrArg (fun z => (z + 1) % m) hstep3
      rw [hl, hr] at h0
      exact h0
    by_cases h4 : iK0.val + 4 < m
    · rw [Nat.mod_eq_of_lt h4] at hstep4; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hstep4; omega
  have hdisj_I : Disjoint IK IL := by
    rw [Finset.disjoint_left]
    intro i hiK hiL
    exact Finset.disjoint_left.mp hKL (Finset.mem_filter.mp hiK).2 (Finset.mem_filter.mp hiL).2
  let IT : Finset (Fin m) := Finset.univ \ (IK ∪ IL)
  have hIT_sub : IT.image f ⊆ T := by
    intro v hv
    obtain ⟨i, hiIT, rfl⟩ := Finset.mem_image.mp hv
    have hnot : i ∉ IK ∪ IL := (Finset.mem_sdiff.mp hiIT).2
    have hnotK : f i ∉ K := fun h => hnot (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    have hnotL : f i ∉ L := fun h => hnot (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    rcases hcov (f i) with hK | hL | hT
    · exact absurd hK hnotK
    · exact absurd hL hnotL
    · exact hT
  have hIT_card : IT.card = m - (IK.card + IL.card) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj_I]
  have hcard_le := Finset.card_le_card hIT_sub
  rw [Finset.card_image_of_injective _ hinj, hIT_card] at hcard_le
  omega

end LeastLiteralCHCounterexample

/-! ### Part 9: OAI Generic-Rank Matrix Pruning & All-`q` Mutations
    (`OAI.Combinatorics.SecondNeighborhood`) -/

/-- **Weighted Seymour Second Neighborhood Theorem (exact `ℕ` weights):**
Every finite nonempty oriented graph with positive integer weights has a vertex whose
second-neighborhood weight is at least its first-neighborhood weight (via blowup +
`OAI.SeymourSecondNeighborhood.exists_goodVertex`). -/
theorem weighted_secondNeighborhood_nat {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (r : V → V → Prop) (hr : OAI.SeymourSecondNeighborhood.IsOriented r)
    (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ v : V,
      ∑ z ∈ OAI.SeymourSecondNeighborhood.firstNeighbors r v, w z ≤
      ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors r v, w z := by
  classical
  have hne : Nonempty (Σ v : V, Fin (w v)) := ⟨⟨Classical.arbitrary V, ⟨0, hw _⟩⟩⟩
  let R : (Σ v : V, Fin (w v)) → (Σ v : V, Fin (w v)) → Prop := fun a b => r a.1 b.1
  have hR : OAI.SeymourSecondNeighborhood.IsOriented R :=
    ⟨fun a => hr.loopless a.1, fun hab hba => hr.asymmetric hab hba⟩
  obtain ⟨a, good⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex R hR
  refine ⟨a.1, ?_⟩
  have hfirst : OAI.SeymourSecondNeighborhood.firstNeighbors R a =
      (OAI.SeymourSecondNeighborhood.firstNeighbors r a.1).sigma
        (fun z => (Finset.univ : Finset (Fin (w z)))) := by
    ext b
    simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, R]
  have hsecond : OAI.SeymourSecondNeighborhood.secondNeighbors R a ⊆
      (OAI.SeymourSecondNeighborhood.secondNeighbors r a.1).sigma
        (fun z => (Finset.univ : Finset (Fin (w z)))) := by
    intro b hb
    obtain ⟨_, hnot, u, hau, hub⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hb
    have hau' : r a.1 u.1 := hau
    have hub' : r u.1 b.1 := hub
    have hnot' : ¬ r a.1 b.1 := hnot
    refine Finset.mem_sigma.mpr
      ⟨OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mpr ⟨?_, hnot', u.1, hau', hub'⟩,
        Finset.mem_univ _⟩
    intro heq
    rw [heq] at hub'
    exact hr.asymmetric hau' hub'
  have h1 := congrArg Finset.card hfirst
  have h2 := Finset.card_le_card hsecond
  simp only [Finset.card_sigma, Finset.card_univ, Fintype.card_fin] at h1 h2
  unfold OAI.SeymourSecondNeighborhood.GoodVertex at good
  omega

/-- **All-Even-`q` (`q = 2k`) Weighted `k`-Ball Doubling Theorem:**
In EVERY `(2k)`-free digraph `D` (`k ≥ 1`), the `k`-ball reachability relation `B_k` is an
exact oriented graph (`IsOriented`), so OAI's Seymour theorem immediately proves that for every
positive integer weight `w`, some vertex satisfies `2 * w(B_k(v)) ≤ w(B_{2k}(v)) ≤ w(V \ {v})`. -/
theorem weighted_kBall_doubling_even {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (D : Fin m → Fin m → Prop) (hf : IsQFree D (2 * k))
    (w : Fin m → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ v : Fin m,
      2 * (∑ z ∈ outBall D k v, w z) ≤ ∑ z ∈ outBall D (2 * k) v, w z ∧
      ∑ z ∈ outBall D (2 * k) v, w z ≤ ∑ z ∈ Finset.univ.erase v, w z := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let rk : Fin m → Fin m → Prop := fun u v => v ∈ outBall D k u
  have hrk : OAI.SeymourSecondNeighborhood.IsOriented rk := by
    refine ⟨fun u hu => ?_, fun {u v} huv hvu => ?_⟩
    · obtain ⟨_, t, ht1, htk, hw1⟩ := Finset.mem_filter.mp hu
      exact hf t ht1 (by omega) u hw1
    · obtain ⟨_, t1, ht1a, ht1b, hw1⟩ := Finset.mem_filter.mp huv
      obtain ⟨_, t2, ht2a, ht2b, hw2⟩ := Finset.mem_filter.mp hvu
      exact hf (t1 + t2) (by omega) (by omega) u (hasWalk_append hw1 hw2)
  obtain ⟨v, hv⟩ := weighted_secondNeighborhood_nat rk hrk w hw
  have hfirst_eq : OAI.SeymourSecondNeighborhood.firstNeighbors rk v = outBall D k v := by
    ext z; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, rk]
  have hsec_sub : OAI.SeymourSecondNeighborhood.secondNeighbors rk v ⊆
      outBall D (2 * k) v \ outBall D k v := by
    intro z hz
    obtain ⟨_, hnot, u, hvu, huz⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hz
    obtain ⟨_, t1, ht1a, ht1b, hw1⟩ := Finset.mem_filter.mp hvu
    obtain ⟨_, t2, ht2a, ht2b, hw2⟩ := Finset.mem_filter.mp huz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, t1 + t2, by omega, by omega, hasWalk_append hw1 hw2⟩, hnot⟩
  have hk_sub : outBall D k v ⊆ outBall D (2 * k) v := by
    intro z hz
    obtain ⟨_, t, ht1, htk, hw1⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, t, ht1, by omega, hw1⟩
  have hsec_sum :
      ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors rk v, w z ≤
      ∑ z ∈ outBall D (2 * k) v \ outBall D k v, w z :=
    Finset.sum_le_sum_of_subset hsec_sub
  have hsplit := Finset.sum_sdiff hk_sub (f := w)
  have hv_not : v ∉ outBall D (2 * k) v := by
    intro hmem
    obtain ⟨_, t, ht1, htk, hw1⟩ := Finset.mem_filter.mp hmem
    exact hf t ht1 htk v hw1
  have hsub_er : outBall D (2 * k) v ⊆ Finset.univ.erase v :=
    fun z hz => Finset.mem_erase.mpr ⟨fun heq => hv_not (heq ▸ hz), Finset.mem_univ z⟩
  rw [hfirst_eq] at hv
  refine ⟨v, by omega, Finset.sum_le_sum_of_subset hsub_er⟩

/-- **Weighted OAI SNC on 3-free digraphs:**
For every 3-free digraph `D` and positive `w`, some vertex satisfies
`w v + w(N⁻(v)) + 2 * w(N⁺(v)) ≤ ∑ w`. -/
theorem oai_weighted_snc_of_threeFree {m : ℕ} (hm : 0 < m)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (w : Fin m → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ v : Fin m,
      w v + (∑ z ∈ inN D v, w z) + 2 * (∑ z ∈ outN D v, w z) ≤ ∑ z : Fin m, w z := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hO : OAI.SeymourSecondNeighborhood.IsOriented D :=
    ⟨fun v => isQFree_irrefl (by omega) hf v, fun huv => isQFree_asym (by omega) hf huv⟩
  obtain ⟨v, hv⟩ := weighted_secondNeighborhood_nat D hO w hw
  have hfirst_eq : OAI.SeymourSecondNeighborhood.firstNeighbors D v = outN D v := by
    ext z; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
  rw [hfirst_eq] at hv
  let S2 := OAI.SeymourSecondNeighborhood.secondNeighbors D v
  have hdisj_in_out : Disjoint (inN D v) (outN D v) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact isQFree_asym (by omega) hf (mem_outN.mp h2) (mem_inN.mp h1)
  have hdisj_s2 : Disjoint S2 (insert v (inN D v ∪ outN D v)) := by
    rw [Finset.disjoint_left]
    intro z hz2 hzu
    obtain ⟨hne, hnotout, u, hvu, huz⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hz2
    rcases Finset.mem_insert.mp hzu with rfl | hio
    · exact hne rfl
    · rcases Finset.mem_union.mp hio with hin | hout
      · exact isQFree_no_tri le_rfl hf hvu huz (mem_inN.mp hin)
      · exact hnotout (mem_outN.mp hout)
  have hv_not_io : v ∉ inN D v ∪ outN D v := by
    intro h
    rcases Finset.mem_union.mp h with hin | hout
    · exact isQFree_irrefl (by omega) hf v (mem_inN.mp hin)
    · exact isQFree_irrefl (by omega) hf v (mem_outN.mp hout)
  have hsum_le : ∑ z ∈ S2 ∪ insert v (inN D v ∪ outN D v), w z ≤ ∑ z : Fin m, w z :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_union hdisj_s2, Finset.sum_insert hv_not_io,
    Finset.sum_union hdisj_in_out] at hsum_le
  dsimp only [S2] at hsum_le
  refine ⟨v, by omega⟩

/-- **OAI Cross-Bound on 3-free digraphs:**
At every positive weight `w`, some vertex satisfies
`(w v + 3 w(N⁻(v))) + 2 (w v + 3 w(N⁺(v))) ≤ 3 ∑ w`.
In particular, no single weight `w` can simultaneously violate weighted `CH(3)` on `D` and `revAdj D`. -/
theorem oai_cross_bound_of_threeFree {m : ℕ} (hm : 0 < m)
    (D : Fin m → Fin m → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (w : Fin m → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ v : Fin m,
      (w v + 3 * ∑ z ∈ inN D v, w z) + 2 * (w v + 3 * ∑ z ∈ outN D v, w z) ≤
        3 * ∑ z : Fin m, w z := by
  obtain ⟨v, hv⟩ := oai_weighted_snc_of_threeFree hm D hf w hw
  exact ⟨v, by omega⟩

namespace LeastLiteralCHCounterexample

/-- Every least `CH(3)` counterexample must contain a strictly low-indegree Seymour vertex. -/
theorem exists_low_seymour_vertex_q3 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n) :
    ∃ v : Fin n,
      1 + (inN O.adj v).card + 2 * (outN O.adj v).card ≤ n ∧ (inN O.adj v).card < r := by
  obtain ⟨v, hv⟩ := oai_weighted_snc_of_threeFree O.hn O.adj O.hfree (fun _ => 1) (fun _ => Nat.one_pos)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hv
  have hdeg := O.hdeg v
  have hnq := O.hnq
  exact ⟨v, hv, by omega⟩

/-- **Eulerian / High-Indegree `CH(3)` Closure (3-line corollary of OAI):**
No least `CH(3)` counterexample can have minimum indegree at least `r`. -/
theorem false_of_eulerian_q3 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n)
    (hin : ∀ v : Fin n, r ≤ (inN O.adj v).card) : False := by
  obtain ⟨v, _, hlt⟩ := O.exists_low_seymour_vertex_q3
  exact absurd (hin v) (not_le_of_gt hlt)

/-- **5-Line `q = 4` Order Bound from OAI `B_2` Doubling + Proper-Child Deficiency:**
Every least `CH(4)` counterexample satisfies `7 * r + 3 ≤ 2 * n` (i.e. `n > 3.5 * r + 1`),
and at the OAI good vertex `v` satisfies `|B_2(v)| < 2 * r`. -/
theorem q4_good_vertex_ball2_lt {r n : ℕ} (O : LeastLiteralCHCounterexample 4 r n) :
    ∃ v : Fin n,
      2 * (outBall O.adj 2 v).card ≤ n - 1 ∧
      (outBall O.adj 2 v).card < 2 * r ∧
      7 * r + 3 ≤ 2 * n := by
  obtain ⟨v, hv1, hv2⟩ :=
    weighted_kBall_doubling_even O.hn (by omega : 1 ≤ 2) O.adj O.hfree (fun _ => 1)
      (fun _ => Nat.one_pos)
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hv1 hv2
  have h2b : 2 * (outBall O.adj 2 v).card ≤ n - 1 := hv1.trans hv2
  have hnq := O.hnq
  have hn := O.hn
  have hr := O.hr
  have hlt2r : (outBall O.adj 2 v).card < 2 * r := by omega
  let S : Finset (Fin n) := outN O.adj v
  have hSne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; have hdv := O.hdeg v; omega)
  have hSlt : S.card < n := by
    have hnot : v ∉ S := fun hvS => isQFree_irrefl (by omega) O.hfree v (mem_outN.mp hvS)
    have hsub : S ⊆ Finset.univ.erase v :=
      fun u hu => Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hu), Finset.mem_univ u⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
    have := O.hn
    omega
  have hdef := O.proper_deficiency_bound S hSne hSlt
  have hball_eq : outBall O.adj 2 v = S ∪ (S.biUnion (outN O.adj) \ S) := by
    ext u
    classical
    simp only [outBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_biUnion, S, mem_outN]
    constructor
    · rintro ⟨t, ht1, ht2, hw⟩
      have ht_cases : t = 1 ∨ t = 2 := by omega
      rcases ht_cases with rfl | rfl
      · obtain ⟨w, hvw, hwu⟩ := hw
        have : w = u := hwu; subst this; exact Or.inl hvw
      · obtain ⟨w, hvw, z, hwz, hzu⟩ := hw
        have hz_eq : z = u := hzu; subst hz_eq
        by_cases hvz : O.adj v z
        · exact Or.inl hvz
        · exact Or.inr ⟨⟨w, hvw, hwz⟩, hvz⟩
    · rintro (hvu | ⟨⟨w, hvw, hwu⟩, _⟩)
      · exact ⟨1, le_rfl, by omega, ⟨u, hvu, rfl⟩⟩
      · exact ⟨2, by omega, le_rfl, ⟨w, hvw, u, hwu, rfl⟩⟩
  have hdisj : Disjoint S (S.biUnion (outN O.adj) \ S) := Finset.disjoint_sdiff
  have hcard_b2 : (outBall O.adj 2 v).card = S.card + (S.biUnion (outN O.adj) \ S).card := by
    rw [hball_eq, Finset.card_union_of_disjoint hdisj]
  have hSr : r ≤ S.card := O.hdeg v
  have h7r : 7 * r + 3 ≤ 2 * n := by omega
  exact ⟨v, h2b, hlt2r, h7r⟩

end LeastLiteralCHCounterexample

/-! #### All-`q` Mutation of OAI's 43-File Generic-Rank Matrix Pruning (`BallAdmissible`) -/

private lemma peel_last_walk {V : Type*} {D : V → V → Prop} :
    ∀ (t : ℕ) (a b : V), hasWalk D (t + 1) a b →
      ∃ u : V, hasWalk D t a u ∧ D u b
  | 0, a, b, ⟨u, hau, hub⟩ => by
    have : u = b := hub
    subst this
    exact ⟨a, rfl, hau⟩
  | t + 1, a, b, ⟨v, hav, hvb⟩ => by
    obtain ⟨u, hvu, hub⟩ := peel_last_walk t v b hvb
    exact ⟨u, ⟨v, hav, hvu⟩, hub⟩

/-- Closed forward `k`-ball column pairs `{(p, j) | ∃ t ≤ k, hasWalk D t j p}`. -/
def ballPairs {V : Type*} [Fintype V] (D : V → V → Prop) (k : ℕ) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun z => ∃ t ≤ k, hasWalk D t z.2 z.1)

/-- Closed forward `k`-ball row pairs `{(i, s) | ∃ t ≤ k, hasWalk D t i s}`. -/
def ballPairsRow {V : Type*} [Fintype V] (D : V → V → Prop) (k : ℕ) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun z => ∃ t ≤ k, hasWalk D t z.1 z.2)

/-- **All-`q` Ball-Anchored Admissible Pair:** upgrades OAI's diagonal invariant `Δ ⊆ P ∩ Q`
to `B_a[Δ] ⊆ P` and `B_b[Δ] ⊆ Q` for any `a + b = q - 2`. -/
structure BallAdmissible {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (a b : ℕ) (P Q : Finset (V × V)) : Prop where
  compatible : OAI.SeymourSecondNeighborhood.Pruning.ConflictFree D P Q
  ball_left : ballPairs D a ⊆ P
  ball_right : ballPairsRow D b ⊆ Q

private lemma diagonal_subset_ballPairs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) :
    OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ ballPairs D k := by
  intro z hz
  classical
  have hEq : z.1 = z.2 := OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, 0, Nat.zero_le k, hEq.symm⟩

private lemma diagonal_subset_ballPairsRow {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) :
    OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ ballPairsRow D k := by
  intro z hz
  classical
  have hEq : z.1 = z.2 := OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, 0, Nat.zero_le k, hEq⟩

theorem ballPairs_admissible {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {a b : ℕ} (hf : IsQFree D (a + b + 2)) :
    BallAdmissible D a b (ballPairs D a) (ballPairsRow D b) where
  compatible := by
    classical
    intro x hx y hy hconf
    obtain ⟨_, t1, ht1, hw1⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, t2, ht2, hw2⟩ := Finset.mem_filter.mp hy
    have hw_a : hasWalk D (t1 + 1) x.2 y.1 :=
      hasWalk_append (j := t1) (k := 1) hw1 ⟨y.1, hconf.1, rfl⟩
    have hw_b : hasWalk D (t2 + 1) y.1 x.2 :=
      hasWalk_append (j := t2) (k := 1) hw2 ⟨x.2, hconf.2, rfl⟩
    exact hf (t1 + 1 + (t2 + 1)) (by omega) (by omega) x.2 (hasWalk_append hw_a hw_b)
  ball_left := Subset.rfl
  ball_right := Subset.rfl

private lemma ballPairs_subset_leftCandidate {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {a b : ℕ} {P Q : Finset (V × V)} (h : BallAdmissible D a b P Q) :
    ballPairs D a ⊆ OAI.SeymourSecondNeighborhood.Extremal.leftCandidate D Q := by
  classical
  intro z hz
  obtain ⟨_, t, hta, hwt⟩ := Finset.mem_filter.mp hz
  apply OAI.SeymourSecondNeighborhood.Extremal.mem_leftCandidate.mpr
  intro hsec
  obtain ⟨s, hzs, hsj⟩ := OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mp hsec
  have hleft : (z.1, s) ∈ OAI.SeymourSecondNeighborhood.Pruning.leftImage D P := by
    cases t with
    | zero =>
      have hEq : z.2 = z.1 := hwt
      have hss : (s, s) ∈ P := h.ball_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Nat.zero_le a, rfl⟩)
      exact OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨s, hss, hEq ▸ hsj⟩
    | succ t' =>
      obtain ⟨u, hju, hup⟩ := peel_last_walk t' z.2 z.1 hwt
      have hsu : hasWalk D (t' + 1) s u := ⟨z.2, hsj, hju⟩
      have hus : (u, s) ∈ P := h.ball_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t' + 1, hta, hsu⟩)
      exact OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨u, hus, hup⟩
  exact Finset.disjoint_left.mp
    (OAI.SeymourSecondNeighborhood.Pruning.conflictFree_iff_disjoint.mp h.compatible) hleft hzs

private lemma ballPairsRow_subset_rightCandidate {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {a b : ℕ} {P Q : Finset (V × V)} (h : BallAdmissible D a b P Q) :
    ballPairsRow D b ⊆ OAI.SeymourSecondNeighborhood.Extremal.rightCandidate D P := by
  classical
  intro z hz
  obtain ⟨_, t, htb, hwt⟩ := Finset.mem_filter.mp hz
  apply OAI.SeymourSecondNeighborhood.Extremal.mem_rightCandidate.mpr
  intro hsec
  obtain ⟨p, hpz, hpi⟩ := OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mp hsec
  have hright : (p, z.2) ∈ OAI.SeymourSecondNeighborhood.Pruning.rightImage D Q := by
    cases t with
    | zero =>
      have hEq : z.1 = z.2 := hwt
      have hpp : (p, p) ∈ Q := h.ball_right (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Nat.zero_le b, rfl⟩)
      exact OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨p, hpp, hEq ▸ hpi⟩
    | succ t' =>
      obtain ⟨u, hiu, hus⟩ := peel_last_walk t' z.1 z.2 hwt
      have hpu : hasWalk D (t' + 1) p u := ⟨z.1, hpi, hiu⟩
      have hpuQ : (p, u) ∈ Q := h.ball_right (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t' + 1, htb, hpu⟩)
      exact OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨u, hpuQ, hus⟩
  exact Finset.disjoint_left.mp
    (OAI.SeymourSecondNeighborhood.Pruning.conflictFree_iff_disjoint.mp h.compatible) hpz hright

private lemma ballPairs_conflictFree_rightCandidate {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {a : ℕ} {P : Finset (V × V)} (hP : ballPairs D a ⊆ P)
    {x : V × V} (hx : x ∈ ballPairs D a) :
    ∀ y ∈ OAI.SeymourSecondNeighborhood.Extremal.rightCandidate D P,
      ¬ OAI.SeymourSecondNeighborhood.Pruning.Conflict D x y := by
  classical
  obtain ⟨_, t, hta, hwt⟩ := Finset.mem_filter.mp hx
  intro y hy hconf
  apply OAI.SeymourSecondNeighborhood.Extremal.mem_rightCandidate.mp hy
  apply OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr
  refine ⟨x.1, ?_, hconf.1⟩
  cases t with
  | zero =>
    have hEq : x.2 = x.1 := hwt
    have hss : (y.2, y.2) ∈ P := hP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Nat.zero_le a, rfl⟩)
    exact OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨y.2, hss, hEq ▸ hconf.2⟩
  | succ t' =>
    obtain ⟨u, hxu, hup⟩ := peel_last_walk t' x.2 x.1 hwt
    have hyu : hasWalk D (t' + 1) y.2 u := ⟨x.2, hconf.2, hxu⟩
    have huy : (u, y.2) ∈ P := hP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t' + 1, hta, hyu⟩)
    exact OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨u, huy, hup⟩

private lemma ballPairsRow_conflictFree_leftCandidate {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {b : ℕ} {Q : Finset (V × V)} (hQ : ballPairsRow D b ⊆ Q)
    {y : V × V} (hy : y ∈ ballPairsRow D b) :
    ∀ x ∈ OAI.SeymourSecondNeighborhood.Extremal.leftCandidate D Q,
      ¬ OAI.SeymourSecondNeighborhood.Pruning.Conflict D x y := by
  classical
  obtain ⟨_, t, htb, hwt⟩ := Finset.mem_filter.mp hy
  intro x hx hconf
  apply OAI.SeymourSecondNeighborhood.Extremal.mem_leftCandidate.mp hx
  apply OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr
  refine ⟨y.2, ?_, hconf.2⟩
  cases t with
  | zero =>
    have hEq : y.1 = y.2 := hwt
    have hpp : (x.1, x.1) ∈ Q := hQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Nat.zero_le b, rfl⟩)
    exact OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨x.1, hpp, hEq ▸ hconf.1⟩
  | succ t' =>
    obtain ⟨u, hyu, hus⟩ := peel_last_walk t' y.1 y.2 hwt
    have hxu : hasWalk D (t' + 1) x.1 u := ⟨y.1, hconf.1, hyu⟩
    have hxuQ : (x.1, u) ∈ Q := hQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t' + 1, htb, hxu⟩)
    exact OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨u, hxuQ, hus⟩

/-- **All-`q` Ball-Anchored OAI Pruning Theorem:**
In every `(a + b + 2)`-free digraph `D`, OAI's generic-rank matrix pruning produces a
`BallAdmissible D a b P Q` pair (so every column of `P` contains `B_a[j]` and every row of `Q`
contains `B_b[i]`) whose combined 2-step image growth is nonpositive. -/
theorem exists_ballAdmissible_nonpos_growth {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {a b : ℕ} (hf : IsQFree D (a + b + 2)) :
    ∃ P Q : Finset (V × V), BallAdmissible D a b P Q ∧
      2 * (OAI.SeymourSecondNeighborhood.Pruning.leftImage D P).card +
        2 * (OAI.SeymourSecondNeighborhood.Pruning.rightImage D Q).card ≤
      P.card + (OAI.SeymourSecondNeighborhood.Pruning.leftImage D
        (OAI.SeymourSecondNeighborhood.Pruning.leftImage D P)).card +
      Q.card + (OAI.SeymourSecondNeighborhood.Pruning.rightImage D
        (OAI.SeymourSecondNeighborhood.Pruning.rightImage D Q)).card := by
  classical
  obtain ⟨P, Q, hPQ, hmax⟩ := OAI.SeymourSecondNeighborhood.Extremal.exists_maximizing_pair D
    (BallAdmissible D a b) ⟨ballPairs D a, ballPairsRow D b, ballPairs_admissible hf⟩
  obtain ⟨P', Q', hp⟩ := OAI.SeymourSecondNeighborhood.Pruning.pruning D
    (OAI.SeymourSecondNeighborhood.Extremal.leftCandidate D Q)
    (OAI.SeymourSecondNeighborhood.Extremal.rightCandidate D P)
  have hnext : BallAdmissible D a b P' Q' := {
    compatible := hp.no_conflicts
    ball_left := fun x hx => hp.retain_left x (ballPairs_subset_leftCandidate hPQ hx)
      (ballPairs_conflictFree_rightCandidate hPQ.ball_left hx)
    ball_right := fun y hy => hp.retain_right y (ballPairsRow_subset_rightCandidate hPQ hy)
      (ballPairsRow_conflictFree_leftCandidate hPQ.ball_right hy)
  }
  have hle_obj := hmax P' Q' hnext
  have hH : (OAI.SeymourSecondNeighborhood.Pruning.H D
      (OAI.SeymourSecondNeighborhood.Extremal.leftCandidate D Q)
      (OAI.SeymourSecondNeighborhood.Extremal.rightCandidate D P)).card ≤
      OAI.SeymourSecondNeighborhood.Extremal.uncoveredCount D P Q :=
    OAI.SeymourSecondNeighborhood.Extremal.H_candidates_card_le_uncovered D P Q
  have hnot_gain : ¬ (P.card + Q.card + 2 * OAI.SeymourSecondNeighborhood.Extremal.uncoveredCount D P Q <
      (OAI.SeymourSecondNeighborhood.Extremal.leftCandidate D Q).card +
      (OAI.SeymourSecondNeighborhood.Extremal.rightCandidate D P).card) := fun hgain =>
    (not_lt_of_ge hle_obj) (OAI.SeymourSecondNeighborhood.Extremal.objective_lt_of_pruning hp hH hgain)
  have huncov := OAI.SeymourSecondNeighborhood.Extremal.uncoveredCount_add_images hPQ.compatible
  have hR := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (OAI.SeymourSecondNeighborhood.Pruning.rightImage D
      (OAI.SeymourSecondNeighborhood.Pruning.rightImage D Q)))
  have hC := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (OAI.SeymourSecondNeighborhood.Pruning.leftImage D
      (OAI.SeymourSecondNeighborhood.Pruning.leftImage D P)))
  change (OAI.SeymourSecondNeighborhood.Extremal.leftCandidate D Q).card + _ = _ at hR
  change (OAI.SeymourSecondNeighborhood.Extremal.rightCandidate D P).card + _ = _ at hC
  refine ⟨P, Q, hPQ, by omega⟩

/-- **All-Even-`q` (`q = 2k + 2`) Ball-Restricted Strict-Growth Refutation:**
No `(2k + 2)`-free digraph with positive indegree can satisfy `|S| + |N⁺(N⁺(S))| < 2 |N⁺(S)|`
on all proper subsets `S` containing some closed `k`-ball `B_k[v]`. -/
theorem no_ballStrictGrowth_of_isQFree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} {k : ℕ} (hf : IsQFree D (2 * k + 2))
    (hpos : OAI.SeymourSecondNeighborhood.PositiveIndegree D)
    (hgrowth : ∀ (v : V) (S : Finset V), (∀ u, (∃ t ≤ k, hasWalk D t v u) → u ∈ S) →
      S ≠ Finset.univ →
      S.card + (OAI.SeymourSecondNeighborhood.image D
        (OAI.SeymourSecondNeighborhood.image D S)).card <
        2 * (OAI.SeymourSecondNeighborhood.image D S).card) : False := by
  classical
  have hf' : IsQFree D (k + k + 2) := by rwa [show k + k + 2 = 2 * k + 2 by omega]
  obtain ⟨P, Q, hPQ, hnonpos⟩ := exists_ballAdmissible_nonpos_growth hf'
  have hdiagP : OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ P :=
    (diagonal_subset_ballPairs D k).trans hPQ.ball_left
  have hdiagQ : OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ Q :=
    (diagonal_subset_ballPairsRow D k).trans hPQ.ball_right
  have hcol_lt : ∀ j : V,
      (OAI.SeymourSecondNeighborhood.Extremal.column P j).card +
      (OAI.SeymourSecondNeighborhood.Extremal.column
        (OAI.SeymourSecondNeighborhood.Pruning.leftImage D
          (OAI.SeymourSecondNeighborhood.Pruning.leftImage D P)) j).card <
      2 * (OAI.SeymourSecondNeighborhood.Extremal.column
        (OAI.SeymourSecondNeighborhood.Pruning.leftImage D P) j).card := by
    intro j
    rw [OAI.SeymourSecondNeighborhood.Extremal.column_leftImage,
      OAI.SeymourSecondNeighborhood.Extremal.column_leftImage]
    refine hgrowth j _ (fun u hu => ?_)
      (OAI.SeymourSecondNeighborhood.Extremal.column_ne_univ_of_compatible hPQ.compatible hdiagQ hpos j)
    exact OAI.SeymourSecondNeighborhood.Extremal.mem_column.mpr
      (hPQ.ball_left (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, j), hu⟩))
  have hrow_lt : ∀ i : V,
      (OAI.SeymourSecondNeighborhood.Extremal.row Q i).card +
      (OAI.SeymourSecondNeighborhood.Extremal.row
        (OAI.SeymourSecondNeighborhood.Pruning.rightImage D
          (OAI.SeymourSecondNeighborhood.Pruning.rightImage D Q)) i).card <
      2 * (OAI.SeymourSecondNeighborhood.Extremal.row
        (OAI.SeymourSecondNeighborhood.Pruning.rightImage D Q) i).card := by
    intro i
    rw [OAI.SeymourSecondNeighborhood.Extremal.row_rightImage,
      OAI.SeymourSecondNeighborhood.Extremal.row_rightImage]
    refine hgrowth i _ (fun u hu => ?_)
      (OAI.SeymourSecondNeighborhood.Extremal.row_ne_univ_of_compatible hPQ.compatible hdiagP hpos i)
    exact OAI.SeymourSecondNeighborhood.Extremal.mem_row.mpr
      (hPQ.ball_right (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, u), hu⟩))
  have hsumP := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hcol_lt j)
  have hsumQ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hrow_lt i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← OAI.SeymourSecondNeighborhood.Extremal.card_eq_sum_card_column,
    ← OAI.SeymourSecondNeighborhood.Extremal.card_eq_sum_card_row] at hsumP hsumQ
  omega

/-- **Row Pinning of `BallAdmissible O.adj 1 0` on a Least `CH(3)` Counterexample:**
Because `O.adj` is `ShortReturnComplete`, every column of `P` already reaches all of `V \ N⁻[j]`,
forcing EVERY row `T_i = row Q i` to satisfy `N⁺(i) ⊆ N⁺(T_i) ⊆ N⁺[i]`. -/
theorem LeastLiteralCHCounterexample.ballAdmissible_q3_row_pinning {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n) {P Q : Finset (Fin n × Fin n)}
    (hPQ : BallAdmissible O.adj 1 0 P Q) (i : Fin n) :
    let Ti := OAI.SeymourSecondNeighborhood.Extremal.row Q i
    outN O.adj i ⊆ OAI.SeymourSecondNeighborhood.image O.adj Ti ∧
    OAI.SeymourSecondNeighborhood.image O.adj Ti ⊆ insert i (outN O.adj i) := by
  classical
  intro Ti
  constructor
  · intro j hj
    have hii : i ∈ Ti := OAI.SeymourSecondNeighborhood.Extremal.mem_row.mpr
      (hPQ.ball_right (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, i), 0, le_rfl, rfl⟩))
    exact OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨i, hii, mem_outN.mp hj⟩
  · intro j hj
    obtain ⟨s, hsTi, hsj⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hj
    have hisQ : (i, s) ∈ Q := OAI.SeymourSecondNeighborhood.Extremal.mem_row.mp hsTi
    have hijR : (i, j) ∈ OAI.SeymourSecondNeighborhood.Pruning.rightImage O.adj Q :=
      OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨s, hisQ, hsj⟩
    rcases O.hcomplete j i with hij | ⟨t, ht3, hw⟩
    · exact Finset.mem_insert_of_mem (mem_outN.mpr hij)
    · cases t with
      | zero =>
        have hEq : j = i := hw
        subst hEq
        exact Finset.mem_insert_self j _
      | succ t' =>
        exfalso
        obtain ⟨u, hju, hui⟩ := peel_last_walk t' j i hw
        have hujP : (u, j) ∈ P :=
          hPQ.ball_left (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, j), t', by omega, hju⟩)
        have hijL : (i, j) ∈ OAI.SeymourSecondNeighborhood.Pruning.leftImage O.adj P :=
          OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨u, hujP, hui⟩
        exact Finset.disjoint_left.mp
          (OAI.SeymourSecondNeighborhood.Pruning.conflictFree_iff_disjoint.mp hPQ.compatible)
          hijL hijR

/-! ### Part 10: Black-Box Asymmetric `(r₁, r₂)` OAI Swapped Pruning for All `q = a + b`
    (Zero-duplication `V ⊕ V` bipartite reduction to `OAI.SeymourSecondNeighborhood.Pruning.pruning`) -/

/-- Bipartite encoding of an arbitrary pair of relations `(r₁, r₂)` on `V` as a single
relation on `V ⊕ V`, enabling direct black-box reuse of OAI's 43-file `Pruning.pruning`. -/
def bipartiteRel {V : Type*} (r₁ r₂ : V → V → Prop) : (V ⊕ V) → (V ⊕ V) → Prop
  | Sum.inl p, Sum.inr i => r₁ p i
  | Sum.inr s, Sum.inl j => r₂ s j
  | _, _ => False

private def embL (V : Type*) : V × V ↪ (V ⊕ V) × (V ⊕ V) :=
  ⟨fun x => (Sum.inl x.1, Sum.inl x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

private def embR (V : Type*) : V × V ↪ (V ⊕ V) × (V ⊕ V) :=
  ⟨fun x => (Sum.inr x.1, Sum.inr x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

private def embZ (V : Type*) : V × V ↪ (V ⊕ V) × (V ⊕ V) :=
  ⟨fun x => (Sum.inr x.1, Sum.inl x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

private def embH (V : Type*) : V × V ↪ (V ⊕ V) × (V ⊕ V) :=
  ⟨fun x => (Sum.inl x.1, Sum.inr x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

/-- Asymmetric conflict between `a = (p, j)` and `b = (i, s)` under `(r₁, r₂)`:
`r₁ p i ∧ r₂ s j`. -/
def AsymConflict {V : Type*} (r₁ r₂ : V → V → Prop) (a b : V × V) : Prop :=
  r₁ a.1 b.1 ∧ r₂ b.2 a.2

/-- Pair `(R, C)` has no `(r₁, r₂)`-conflicts. -/
def AsymConflictFree {V : Type*} (r₁ r₂ : V → V → Prop)
    (R C : Finset (V × V)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ C, ¬ AsymConflict r₁ r₂ a b

theorem asymConflictFree_iff_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {r₁ r₂ : V → V → Prop} {R C : Finset (V × V)} :
    AsymConflictFree r₁ r₂ R C ↔
      Disjoint (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ R)
        (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ C) := by
  classical
  rw [Finset.disjoint_left]
  constructor
  · intro h z hl hr
    obtain ⟨p, hp, hpi⟩ := OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mp hl
    obtain ⟨s, hs, hsj⟩ := OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mp hr
    exact h (p, z.2) hp (z.1, s) hs ⟨hpi, hsj⟩
  · intro h a ha b hb hconf
    exact h (a := (b.1, a.2))
      (OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨a.1, ha, hconf.1⟩)
      (OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨b.2, hb, hconf.2⟩)

/-- Asymmetric corner set `H(r₁, r₂, R, C)`. -/
def asymH {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun h =>
    ∃ i j, (h.1, j) ∈ R ∧ (i, h.2) ∈ C ∧ r₁ h.1 i ∧ r₂ h.2 j)

/-- Uncovered elements of `Z(r₁, r₂, R, C)` after pruning to `(R', C')`. -/
def asymUncoveredZ {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (R C R' C' : Finset (V × V)) : Finset (V × V) := by
  classical
  exact (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ R ∩
      OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ C).filter
    (fun z => ¬ (z ∈ OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ R' ∨
      z ∈ OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ C'))

/-- Output guarantee of asymmetric `(r₁, r₂)` generic-rank matrix pruning. -/
structure AsymPruningResult {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (R C R' C' : Finset (V × V)) : Prop where
  subset_left : R' ⊆ R
  subset_right : C' ⊆ C
  no_conflicts : AsymConflictFree r₁ r₂ R' C'
  retain_left : ∀ a ∈ R, (∀ b ∈ C, ¬ AsymConflict r₁ r₂ a b) → a ∈ R'
  retain_right : ∀ b ∈ C, (∀ a ∈ R, ¬ AsymConflict r₁ r₂ a b) → b ∈ C'
  deletion_bound : (R \ R').card + (C \ C').card ≤
    (asymH r₁ r₂ R C).card + (asymUncoveredZ r₁ r₂ R C R' C').card

private lemma leftImage_bipartiteRel {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (R : Finset (V × V)) :
    OAI.SeymourSecondNeighborhood.Pruning.leftImage (bipartiteRel r₁ r₂) (R.map (embL V)) =
      (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ R).map (embZ V) := by
  classical
  ext ⟨x, y⟩
  simp only [OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage, Finset.mem_map]
  constructor
  · rintro ⟨p, ⟨⟨p0, j0⟩, hpR, hEq⟩, hrel⟩
    have hp_eq : Sum.inl p0 = p := congrArg Prod.fst hEq
    have hy_eq : Sum.inl j0 = y := congrArg Prod.snd hEq
    subst hp_eq hy_eq
    cases x with
    | inl _ => cases hrel
    | inr i0 =>
      exact ⟨(i0, j0), ⟨p0, hpR, hrel⟩, rfl⟩
  · rintro ⟨⟨i0, j0⟩, ⟨p0, hpR, hrel⟩, hEq⟩
    cases hEq
    exact ⟨Sum.inl p0, ⟨(p0, j0), hpR, rfl⟩, hrel⟩

private lemma rightImage_bipartiteRel {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (C : Finset (V × V)) :
    OAI.SeymourSecondNeighborhood.Pruning.rightImage (bipartiteRel r₁ r₂) (C.map (embR V)) =
      (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ C).map (embZ V) := by
  classical
  ext ⟨x, y⟩
  simp only [OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage, Finset.mem_map]
  constructor
  · rintro ⟨s, ⟨⟨i0, s0⟩, hsC, hEq⟩, hrel⟩
    have hx_eq : Sum.inr i0 = x := congrArg Prod.fst hEq
    have hs_eq : Sum.inr s0 = s := congrArg Prod.snd hEq
    subst hx_eq hs_eq
    cases y with
    | inr _ => cases hrel
    | inl j0 =>
      exact ⟨(i0, j0), ⟨s0, hsC, hrel⟩, rfl⟩
  · rintro ⟨⟨i0, j0⟩, ⟨s0, hsC, hrel⟩, hEq⟩
    cases hEq
    exact ⟨Sum.inr s0, ⟨(i0, s0), hsC, rfl⟩, hrel⟩

private lemma H_bipartiteRel {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) :
    OAI.SeymourSecondNeighborhood.Pruning.H (bipartiteRel r₁ r₂) (R.map (embL V)) (C.map (embR V)) =
      (asymH r₁ r₂ R C).map (embH V) := by
  classical
  ext ⟨x, y⟩
  simp only [OAI.SeymourSecondNeighborhood.Pruning.mem_H, Finset.mem_map, asymH,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, ⟨⟨p0, j0⟩, hpR, hEqR⟩, ⟨⟨i0, s0⟩, hsC, hEqC⟩, h1, h2⟩
    have hx_eq : Sum.inl p0 = x := congrArg Prod.fst hEqR
    have hj_eq : Sum.inl j0 = j := congrArg Prod.snd hEqR
    have hi_eq : Sum.inr i0 = i := congrArg Prod.fst hEqC
    have hy_eq : Sum.inr s0 = y := congrArg Prod.snd hEqC
    subst hx_eq hj_eq hi_eq hy_eq
    exact ⟨(p0, s0), ⟨i0, j0, hpR, hsC, h1, h2⟩, rfl⟩
  · rintro ⟨⟨p0, s0⟩, ⟨i0, j0, hpR, hsC, h1, h2⟩, hEq⟩
    cases hEq
    exact ⟨Sum.inr i0, Sum.inl j0, ⟨(p0, j0), hpR, rfl⟩, ⟨(i0, s0), hsC, rfl⟩, h1, h2⟩

private lemma uncoveredZ_bipartiteRel {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (R C R' C' : Finset (V × V)) :
    OAI.SeymourSecondNeighborhood.Pruning.uncoveredZ (bipartiteRel r₁ r₂)
      (R.map (embL V)) (C.map (embR V)) (R'.map (embL V)) (C'.map (embR V)) =
      (asymUncoveredZ r₁ r₂ R C R' C').map (embZ V) := by
  classical
  ext w
  simp only [OAI.SeymourSecondNeighborhood.Pruning.mem_uncoveredZ,
    OAI.SeymourSecondNeighborhood.Pruning.Z_eq_inter,
    OAI.SeymourSecondNeighborhood.Pruning.Covered,
    leftImage_bipartiteRel, rightImage_bipartiteRel, Finset.mem_inter, Finset.mem_map,
    asymUncoveredZ, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨z, hzL, rfl⟩, ⟨z2, hzR, hEq⟩⟩, hnot⟩
    have hz_eq : z2 = z := (embZ V).injective hEq
    subst z2
    refine ⟨z, ⟨⟨hzL, hzR⟩, ?_⟩, rfl⟩
    rintro (hl' | hr')
    · exact hnot (Or.inl ⟨z, hl', rfl⟩)
    · exact hnot (Or.inr ⟨z, hr', rfl⟩)
  · rintro ⟨z, ⟨⟨hzL, hzR⟩, hnot⟩, rfl⟩
    refine ⟨⟨⟨z, hzL, rfl⟩, ⟨z, hzR, rfl⟩⟩, ?_⟩
    rintro (⟨z1, hl', hEq⟩ | ⟨z1, hr', hEq⟩)
    · have : z1 = z := (embZ V).injective hEq; subst this; exact hnot (Or.inl hl')
    · have : z1 = z := (embZ V).injective hEq; subst this; exact hnot (Or.inr hr')

/-- **Asymmetric `(r₁, r₂)` Generic-Rank Matrix Pruning Theorem:**
Direct black-box reduction of ANY pair of binary relations `(r₁, r₂)` on `V` to OAI's
43-file `Pruning.pruning` via the bipartite relation on `V ⊕ V`. -/
theorem asym_pruning {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) :
    ∃ R' C', AsymPruningResult r₁ r₂ R C R' C' := by
  classical
  obtain ⟨R_big, C_big, hp⟩ :=
    OAI.SeymourSecondNeighborhood.Pruning.pruning (bipartiteRel r₁ r₂)
      (R.map (embL V)) (C.map (embR V))
  let R' : Finset (V × V) := R.filter (fun a => embL V a ∈ R_big)
  let C' : Finset (V × V) := C.filter (fun b => embR V b ∈ C_big)
  have hR'_map : R'.map (embL V) = R_big := by
    ext x
    simp only [Finset.mem_map, R', Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
    · intro hx
      obtain ⟨a, haR, rfl⟩ := Finset.mem_map.mp (hp.subset_left hx)
      exact ⟨a, ⟨haR, hx⟩, rfl⟩
  have hC'_map : C'.map (embR V) = C_big := by
    ext x
    simp only [Finset.mem_map, C', Finset.mem_filter]
    constructor
    · rintro ⟨b, ⟨_, hb⟩, rfl⟩; exact hb
    · intro hx
      obtain ⟨b, hbC, rfl⟩ := Finset.mem_map.mp (hp.subset_right hx)
      exact ⟨b, ⟨hbC, hx⟩, rfl⟩
  have hR_sdiff : R.map (embL V) \ R_big = (R \ R').map (embL V) := by
    rw [← hR'_map]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, haR, rfl⟩, hnot⟩
      exact ⟨a, ⟨haR, fun ha' => hnot ⟨a, ha', rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨haR, ha'⟩, rfl⟩
      refine ⟨⟨a, haR, rfl⟩, ?_⟩
      rintro ⟨a1, ha1, hEq⟩
      exact ha' (((embL V).injective hEq) ▸ ha1)
  have hC_sdiff : C.map (embR V) \ C_big = (C \ C').map (embR V) := by
    rw [← hC'_map]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_map]
    constructor
    · rintro ⟨⟨b, hbC, rfl⟩, hnot⟩
      exact ⟨b, ⟨hbC, fun hb' => hnot ⟨b, hb', rfl⟩⟩, rfl⟩
    · rintro ⟨b, ⟨hbC, hb'⟩, rfl⟩
      refine ⟨⟨b, hbC, rfl⟩, ?_⟩
      rintro ⟨b1, hb1, hEq⟩
      exact hb' (((embR V).injective hEq) ▸ hb1)
  refine ⟨R', C', {
    subset_left := Finset.filter_subset _ R
    subset_right := Finset.filter_subset _ C
    no_conflicts := fun a ha b hb hconf =>
      hp.no_conflicts (embL V a) (Finset.mem_filter.mp ha).2
        (embR V b) (Finset.mem_filter.mp hb).2 hconf
    retain_left := fun a ha hnc => Finset.mem_filter.mpr ⟨ha, hp.retain_left (embL V a)
      (Finset.mem_map.mpr ⟨a, ha, rfl⟩) (fun x hx => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
        exact hnc b hb)⟩
    retain_right := fun b hb hnc => Finset.mem_filter.mpr ⟨hb, hp.retain_right (embR V b)
      (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact hnc a ha)⟩
    deletion_bound := by
      have hdel := hp.deletion_bound
      rw [hR_sdiff, hC_sdiff, ← hR'_map, ← hC'_map, H_bipartiteRel, uncoveredZ_bipartiteRel,
        Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_map] at hdel
      exact hdel
  }⟩

/-- Diagonal-anchored `(r₁, r₂)`-admissible pair `(P, Q)`. -/
structure AsymAdmissible {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (P Q : Finset (V × V)) : Prop where
  compatible : AsymConflictFree r₁ r₂ P Q
  diag_left : OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ P
  diag_right : OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ Q

private def swapPairs {V : Type*} [DecidableEq V] (S : Finset (V × V)) : Finset (V × V) :=
  S.map ⟨Prod.swap, Prod.swap_injective⟩

private lemma leftImage_swapPairs {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (S : Finset (V × V)) :
    OAI.SeymourSecondNeighborhood.Pruning.leftImage r (swapPairs S) =
      swapPairs (OAI.SeymourSecondNeighborhood.Pruning.rightImage r S) := by
  classical
  ext ⟨i, j⟩
  simp only [OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage,
    OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage, swapPairs, Finset.mem_map,
    Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨a, b, hab, rfl, rfl⟩, hpi⟩
    exact ⟨a, i, ⟨b, hab, hpi⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨s, has, hsb⟩, rfl, rfl⟩
    exact ⟨s, ⟨a, s, has, rfl, rfl⟩, hsb⟩

private lemma rightImage_swapPairs {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (S : Finset (V × V)) :
    OAI.SeymourSecondNeighborhood.Pruning.rightImage r (swapPairs S) =
      swapPairs (OAI.SeymourSecondNeighborhood.Pruning.leftImage r S) := by
  classical
  ext ⟨i, j⟩
  simp only [OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage,
    OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage, swapPairs, Finset.mem_map,
    Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨s, ⟨a, b, hab, rfl, rfl⟩, hsj⟩
    exact ⟨j, b, ⟨a, hab, hsj⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨p, hpb, hpa⟩, rfl, rfl⟩
    exact ⟨p, ⟨p, b, hpb, rfl, rfl⟩, hpa⟩

private lemma swapPairs_diagonal {V : Type*} [Fintype V] [DecidableEq V] :
    swapPairs (OAI.SeymourSecondNeighborhood.Extremal.diagonal : Finset (V × V)) =
      OAI.SeymourSecondNeighborhood.Extremal.diagonal := by
  ext ⟨i, j⟩
  simp only [swapPairs, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq, OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab.symm
  · intro hij; exact ⟨j, i, hij.symm, rfl, rfl⟩

/-- Uncovered count for asymmetric `(r₁, r₂)` images. -/
def asymUncoveredCount {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (P Q : Finset (V × V)) : ℕ := by
  classical
  exact (Finset.univ \ (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P ∪
    OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q)).card

/-- Asymmetric OAI extremal objective `|P| + |Q| + U(r₁, r₂, P, Q)`. -/
def asymObjective {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (P Q : Finset (V × V)) : ℕ :=
  P.card + Q.card + asymUncoveredCount r₁ r₂ P Q

private lemma asymUncoveredCount_swap {V : Type*} [Fintype V] [DecidableEq V]
    (r₁ r₂ : V → V → Prop) (P' Q' : Finset (V × V)) :
    asymUncoveredCount r₁ r₂ (swapPairs Q') (swapPairs P') =
      asymUncoveredCount r₂ r₁ P' Q' := by
  classical
  unfold asymUncoveredCount
  rw [leftImage_swapPairs, rightImage_swapPairs]
  have hEq : Finset.univ \
      (swapPairs (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₁ Q') ∪
        swapPairs (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₂ P')) =
      swapPairs (Finset.univ \
        (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₂ P' ∪
          OAI.SeymourSecondNeighborhood.Pruning.rightImage r₁ Q')) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      swapPairs, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨j, i, ?_, rfl, rfl⟩
      rintro (hl | hr)
      · exact h (Or.inr ⟨j, i, hl, rfl, rfl⟩)
      · exact h (Or.inl ⟨j, i, hr, rfl, rfl⟩)
    · rintro ⟨a, b, hnot, rfl, rfl⟩ (⟨x, y, hr, rfl, rfl⟩ | ⟨x, y, hl, rfl, rfl⟩)
      · exact hnot (Or.inr hr)
      · exact hnot (Or.inl hl)
  rw [hEq]
  exact Finset.card_map _

/-- **Asymmetric Swapped OAI Extremal Pruning Theorem (All `q = a + b`):**
Whenever `r₁, r₂` have no mutual 2-cycles (`∀ u v, r₁ u v → ¬ r₂ v u`), swapped pruning
on `V ⊕ V` produces a diagonal-anchored `(r₁, r₂)`-conflict-free pair `(P, Q)` with
`2|L_{r₁}(P)| + 2|R_{r₂}(Q)| ≤ |P| + |L_{r₂}(L_{r₁}(P))| + |Q| + |R_{r₁}(R_{r₂}(Q))|`. -/
theorem exists_asymAdmissible_nonpos_growth {V : Type*} [Fintype V] [DecidableEq V]
    {r₁ r₂ : V → V → Prop} (hor : ∀ u v, r₁ u v → ¬ r₂ v u) :
    ∃ P Q : Finset (V × V), AsymAdmissible r₁ r₂ P Q ∧
      2 * (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P).card +
        2 * (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q).card ≤
      P.card + (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₂
        (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P)).card +
      Q.card + (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₁
        (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q)).card := by
  classical
  have hdiag_adm : AsymAdmissible r₁ r₂
      OAI.SeymourSecondNeighborhood.Extremal.diagonal
      OAI.SeymourSecondNeighborhood.Extremal.diagonal := {
    compatible := fun a ha b hb hconf => by
      have hae : a.1 = a.2 := OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mp ha
      have hbe : b.1 = b.2 := OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mp hb
      exact hor a.1 b.1 hconf.1 (by rw [hbe, hae]; exact hconf.2)
    diag_left := Subset.rfl
    diag_right := Subset.rfl
  }
  let cands : Finset (Finset (V × V) × Finset (V × V)) :=
    Finset.univ.filter (fun p => AsymAdmissible r₁ r₂ p.1 p.2)
  have hcands_ne : cands.Nonempty :=
    ⟨(OAI.SeymourSecondNeighborhood.Extremal.diagonal,
      OAI.SeymourSecondNeighborhood.Extremal.diagonal),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag_adm⟩⟩
  obtain ⟨⟨P, Q⟩, hPQ_mem, hmax⟩ := cands.exists_max_image
    (fun p => asymObjective r₁ r₂ p.1 p.2) hcands_ne
  have hPQ : AsymAdmissible r₁ r₂ P Q := (Finset.mem_filter.mp hPQ_mem).2
  have hdisjPQ := asymConflictFree_iff_disjoint.mp hPQ.compatible
  let R : Finset (V × V) := Finset.univ \
    OAI.SeymourSecondNeighborhood.Pruning.rightImage r₁
      (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q)
  let C : Finset (V × V) := Finset.univ \
    OAI.SeymourSecondNeighborhood.Pruning.leftImage r₂
      (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P)
  obtain ⟨P', Q', hp⟩ := asym_pruning r₂ r₁ R C
  have hdiag_R : OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ R := by
    intro z hz
    have hEq : z.1 = z.2 := OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hmem => ?_⟩
    obtain ⟨s, hzs, hsz⟩ := OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mp hmem
    have hss : (s, s) ∈ P := hPQ.diag_left (OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mpr rfl)
    have hl : (z.1, s) ∈ OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P :=
      OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨s, hss, hEq ▸ hsz⟩
    exact Finset.disjoint_left.mp hdisjPQ hl hzs
  have hdiag_C : OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ C := by
    intro z hz
    have hEq : z.1 = z.2 := OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hmem => ?_⟩
    obtain ⟨p, hpz, hpz'⟩ := OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mp hmem
    have hpp : (p, p) ∈ Q := hPQ.diag_right (OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mpr rfl)
    have hr : (p, z.2) ∈ OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q :=
      OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨p, hpp, hEq ▸ hpz'⟩
    exact Finset.disjoint_left.mp hdisjPQ hpz hr
  have hdiag_P' : OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ P' := by
    intro z hz
    have hEq : z.1 = z.2 := OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mp hz
    refine hp.retain_left z (hdiag_R hz) (fun b hb hconf => ?_)
    have hss : (b.2, b.2) ∈ P :=
      hPQ.diag_left (OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mpr rfl)
    have hl1 : (z.1, b.2) ∈ OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P :=
      OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨b.2, hss, hEq ▸ hconf.2⟩
    have hl2 : b ∈ OAI.SeymourSecondNeighborhood.Pruning.leftImage r₂
        (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P) :=
      OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨z.1, hl1, hconf.1⟩
    exact (Finset.mem_sdiff.mp hb).2 hl2
  have hdiag_Q' : OAI.SeymourSecondNeighborhood.Extremal.diagonal ⊆ Q' := by
    intro z hz
    have hEq : z.1 = z.2 := OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mp hz
    refine hp.retain_right z (hdiag_C hz) (fun a ha hconf => ?_)
    have hpp : (a.1, a.1) ∈ Q :=
      hPQ.diag_right (OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mpr rfl)
    have hr1 : (a.1, z.2) ∈ OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q :=
      OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨a.1, hpp, hEq ▸ hconf.1⟩
    have hr2 : a ∈ OAI.SeymourSecondNeighborhood.Pruning.rightImage r₁
        (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q) :=
      OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨z.2, hr1, hconf.2⟩
    exact (Finset.mem_sdiff.mp ha).2 hr2
  have hnext : AsymAdmissible r₁ r₂ (swapPairs Q') (swapPairs P') := {
    compatible := by
      rw [asymConflictFree_iff_disjoint, leftImage_swapPairs, rightImage_swapPairs]
      have hdisj' := asymConflictFree_iff_disjoint.mp hp.no_conflicts
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp hx2
      have hab : b = a := Prod.swap_injective hEq
      subst hab
      exact Finset.disjoint_left.mp hdisj' hb ha
    diag_left := by
      rw [← swapPairs_diagonal]
      exact Finset.map_subset_map.mpr hdiag_Q'
    diag_right := by
      rw [← swapPairs_diagonal]
      exact Finset.map_subset_map.mpr hdiag_P'
  }
  have hle_obj : asymObjective r₁ r₂ (swapPairs Q') (swapPairs P') ≤ asymObjective r₁ r₂ P Q :=
    hmax (swapPairs Q', swapPairs P') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩)
  have hobj_eq : asymObjective r₁ r₂ (swapPairs Q') (swapPairs P') =
      asymObjective r₂ r₁ P' Q' := by
    unfold asymObjective
    rw [asymUncoveredCount_swap]
    simp only [swapPairs, Finset.card_map]
    omega
  rw [hobj_eq] at hle_obj
  have hH_le : (asymH r₂ r₁ R C).card ≤ asymUncoveredCount r₁ r₂ P Q := by
    apply Finset.card_le_card
    intro h hh
    obtain ⟨_, i, j, hR_mem, hC_mem, h2, h1⟩ := Finset.mem_filter.mp hh
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, fun hu => ?_⟩
    rcases Finset.mem_union.mp hu with hl | hr
    · exact (Finset.mem_sdiff.mp hC_mem).2
        (OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage.mpr ⟨h.1, hl, h2⟩)
    · exact (Finset.mem_sdiff.mp hR_mem).2
        (OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage.mpr ⟨h.2, hr, h1⟩)
  have hZ_le : (asymUncoveredZ r₂ r₁ R C P' Q').card ≤ asymUncoveredCount r₂ r₁ P' Q' := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hu => hnot (Finset.mem_union.mp hu)⟩
  have hR_split := Finset.card_sdiff_add_card_eq_card hp.subset_left
  have hC_split := Finset.card_sdiff_add_card_eq_card hp.subset_right
  have hdel := hp.deletion_bound
  have huncov_sum : asymUncoveredCount r₁ r₂ P Q +
      (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P).card +
      (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q).card =
      (Finset.univ : Finset (V × V)).card := by
    have hc := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P ∪
        OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q))
    rw [Finset.card_union_of_disjoint hdisjPQ] at hc
    unfold asymUncoveredCount
    omega
  have hR_card : R.card + (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₁
      (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q)).card =
      (Finset.univ : Finset (V × V)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hC_card : C.card + (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₂
      (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P)).card =
      (Finset.univ : Finset (V × V)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  unfold asymObjective at hle_obj
  exact ⟨P, Q, hPQ, by omega⟩

private lemma exists_walk_in {V : Type*} {D : V → V → Prop}
    (hpos : ∀ v : V, ∃ u : V, D u v) :
    ∀ (k : ℕ) (v : V), ∃ u : V, hasWalk D k u v
  | 0, v => ⟨v, rfl⟩
  | k + 1, v => by
    obtain ⟨w, hwv⟩ := hpos v
    obtain ⟨u, huw⟩ := exists_walk_in hpos k w
    exact ⟨u, hasWalk_append (j := k) (k := 1) huw ⟨v, hwv, rfl⟩⟩

/-- **All-`q` (`q = a + b`, odd OR even) Asymmetric Two-Ball Growth Theorem:**
In EVERY `(a + b)`-free digraph `D` (`a, b ≥ 1`) with positive indegree, there exists a
nonempty proper subset `S` (`S.Nonempty ∧ S ≠ Finset.univ`) such that EITHER
`2 |B_a(S)| ≤ |S| + |B_b(B_a(S))|` OR `2 |B_b(S)| ≤ |S| + |B_a(B_b(S))|`.
At `q = 3` (`a = 1, b = 2`), this yields `2 |N⁺(S)| ≤ |S| + |B_2(N⁺(S))|` or
`2 |B_2(S)| ≤ |S| + |N⁺(B_2(S))|` on every 3-free digraph with positive indegree. -/
theorem exists_asymBall_nonpos_growth_of_isQFree {m a b : ℕ} (hm : 0 < m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (D : Fin m → Fin m → Prop)
    (hf : IsQFree D (a + b)) (hpos : ∀ v : Fin m, ∃ u : Fin m, D u v) :
    let r₁ : Fin m → Fin m → Prop := fun u v => v ∈ outBall D a u
    let r₂ : Fin m → Fin m → Prop := fun u v => v ∈ outBall D b u
    ∃ S : Finset (Fin m), S.Nonempty ∧ S ≠ Finset.univ ∧
      (2 * (OAI.SeymourSecondNeighborhood.image r₁ S).card ≤
          S.card + (OAI.SeymourSecondNeighborhood.image r₂
            (OAI.SeymourSecondNeighborhood.image r₁ S)).card ∨
       2 * (OAI.SeymourSecondNeighborhood.image r₂ S).card ≤
          S.card + (OAI.SeymourSecondNeighborhood.image r₁
            (OAI.SeymourSecondNeighborhood.image r₂ S)).card) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  intro r₁ r₂
  have hor : ∀ u v, r₁ u v → ¬ r₂ v u := by
    intro u v h1 h2
    obtain ⟨_, t1, ht1a, ht1b, hw1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, t2, ht2a, ht2b, hw2⟩ := Finset.mem_filter.mp h2
    exact hf (t1 + t2) (by omega) (by omega) u (hasWalk_append hw1 hw2)
  have hpos1 : ∀ v, ∃ u, r₁ u v := fun v => by
    obtain ⟨u, hw⟩ := exists_walk_in hpos a v
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ v, a, ha, le_rfl, hw⟩⟩
  have hpos2 : ∀ v, ∃ u, r₂ u v := fun v => by
    obtain ⟨u, hw⟩ := exists_walk_in hpos b v
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ v, b, hb, le_rfl, hw⟩⟩
  obtain ⟨P, Q, hPQ, hnonpos⟩ := exists_asymAdmissible_nonpos_growth hor
  by_contra hnone
  push Not at hnone
  have hcol_lt : ∀ j : Fin m,
      (OAI.SeymourSecondNeighborhood.Extremal.column P j).card +
      (OAI.SeymourSecondNeighborhood.Extremal.column
        (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₂
          (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P)) j).card <
      2 * (OAI.SeymourSecondNeighborhood.Extremal.column
        (OAI.SeymourSecondNeighborhood.Pruning.leftImage r₁ P) j).card := by
    intro j
    rw [OAI.SeymourSecondNeighborhood.Extremal.column_leftImage,
      OAI.SeymourSecondNeighborhood.Extremal.column_leftImage]
    have hne : (OAI.SeymourSecondNeighborhood.Extremal.column P j).Nonempty :=
      ⟨j, OAI.SeymourSecondNeighborhood.Extremal.mem_column.mpr
        (hPQ.diag_left (OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mpr rfl))⟩
    have hne_univ : OAI.SeymourSecondNeighborhood.Extremal.column P j ≠ Finset.univ := by
      intro huniv
      obtain ⟨s, hsj⟩ := hpos2 j
      obtain ⟨p, hps⟩ := hpos1 s
      have hpj : (p, j) ∈ P := OAI.SeymourSecondNeighborhood.Extremal.mem_column.mp
        (by rw [huniv]; exact Finset.mem_univ p)
      have hss : (s, s) ∈ Q :=
        hPQ.diag_right (OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mpr rfl)
      exact hPQ.compatible (p, j) hpj (s, s) hss ⟨hps, hsj⟩
    exact (hnone _ hne hne_univ).1
  have hrow_lt : ∀ i : Fin m,
      (OAI.SeymourSecondNeighborhood.Extremal.row Q i).card +
      (OAI.SeymourSecondNeighborhood.Extremal.row
        (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₁
          (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q)) i).card <
      2 * (OAI.SeymourSecondNeighborhood.Extremal.row
        (OAI.SeymourSecondNeighborhood.Pruning.rightImage r₂ Q) i).card := by
    intro i
    rw [OAI.SeymourSecondNeighborhood.Extremal.row_rightImage,
      OAI.SeymourSecondNeighborhood.Extremal.row_rightImage]
    have hne : (OAI.SeymourSecondNeighborhood.Extremal.row Q i).Nonempty :=
      ⟨i, OAI.SeymourSecondNeighborhood.Extremal.mem_row.mpr
        (hPQ.diag_right (OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mpr rfl))⟩
    have hne_univ : OAI.SeymourSecondNeighborhood.Extremal.row Q i ≠ Finset.univ := by
      intro huniv
      obtain ⟨p, hpi⟩ := hpos1 i
      obtain ⟨s, hsp⟩ := hpos2 p
      have his : (i, s) ∈ Q := OAI.SeymourSecondNeighborhood.Extremal.mem_row.mp
        (by rw [huniv]; exact Finset.mem_univ s)
      have hpp : (p, p) ∈ P :=
        hPQ.diag_left (OAI.SeymourSecondNeighborhood.Extremal.mem_diagonal.mpr rfl)
      exact hPQ.compatible (p, p) hpp (i, s) his ⟨hpi, hsp⟩
    exact (hnone _ hne hne_univ).2
  have hsumP := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hcol_lt j)
  have hsumQ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hrow_lt i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← OAI.SeymourSecondNeighborhood.Extremal.card_eq_sum_card_column,
    ← OAI.SeymourSecondNeighborhood.Extremal.card_eq_sum_card_row] at hsumP hsumQ
  omega

/-! ### Part 11: All-radius deletion and transitive amplification -/

section
open OAI.SeymourSecondNeighborhood

/-- Every vertex misses the all-`q` strong ball bound. -/
def StrongBallFailure {V : Type*} [Fintype V] (q : ℕ) (D : V → V → Prop) : Prop :=
  ∀ v, (outBall D q v).card < q * (firstNeighbors D v).card

/-- The subset inequality on a transitive blowup of a least strong-ball failure. -/
def StrictBallSubsetGrowth {V : Type*} [Fintype V] (q : ℕ) (D : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ univ →
    (q - 1) * S.card + (image (fun x y => y ∈ outBall D (q - 1) x) (image D S)).card <
      q * (image D S).card

private theorem map_walk_along {V W : Type*} {D : V → V → Prop} {E : W → W → Prop}
    (f : V → W) (hf : ∀ x y, D x y → E (f x) (f y)) {k : ℕ} {x y : V}
    (hw : hasWalk D k x y) : hasWalk E k (f x) (f y) := by
  induction k generalizing x with
  | zero => exact congrArg f hw
  | succ k ih =>
    obtain ⟨z, hxz, hzy⟩ := hw
    exact ⟨f z, hf x z hxz, ih hzy⟩

private theorem map_ball_along {V W : Type*} [Fintype V] [Fintype W]
    {D : V → V → Prop} {E : W → W → Prop} (f : V ↪ W)
    (hf : ∀ x y, D x y → E (f x) (f y)) (q : ℕ) (x : V) :
    ((outBall D q x).map f).card ≤ (outBall E q (f x)).card := by
  classical
  apply card_le_card
  intro z hz
  obtain ⟨y, hy, he⟩ := mem_map.mp hz
  rw [← he]
  obtain ⟨_, k, hk, hkq, hw⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_univ _, k, hk, hkq, map_walk_along f hf hw⟩

private theorem strongBallFailure_reindex {V W : Type*} [Fintype V] [Fintype W]
    {q : ℕ} {D : V → V → Prop} (e : V ≃ W) (h : StrongBallFailure q D) :
    StrongBallFailure q (reindex e D) := by
  intro x
  rw [card_firstNeighbors_reindex]
  have le := map_ball_along (D := reindex e D) (E := D) e.symm.toEmbedding
    (fun _ _ hx => hx) q x
  rw [card_map] at le
  exact lt_of_le_of_lt le (h (e.symm x))

private theorem strongBallFailure_induced {V : Type*} [Fintype V] {q : ℕ}
    {D : V → V → Prop} (h : StrongBallFailure q D) {S : Finset V}
    (closed : image D S ⊆ S) : StrongBallFailure q (induced D S) := by
  intro x
  rw [card_firstNeighbors_induced closed]
  have le := map_ball_along (D := induced D S) (E := D)
    (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V) (fun _ _ hx => hx) q x
  rw [card_map] at le
  exact lt_of_le_of_lt le (h x.val)

private theorem exists_minimal_strongBallFailure {V : Type*} [Fintype V] [Nonempty V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop}
    (hf : IsQFree D q) (hbad : StrongBallFailure q D) :
    ∃ n : ℕ, 0 < n ∧ ∃ E : Fin n → Fin n → Prop,
      IsQFree E q ∧ StrongBallFailure q E ∧
      (∀ s : Fin n → Fin n → Prop, IsQFree s q → StrongBallFailure q s →
        (arcSet E).card ≤ (arcSet s).card) ∧ NonemptyBoundary E ∧ PositiveIndegree E := by
  classical
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ E : Fin n → Fin n → Prop,
    IsQFree E q ∧ StrongBallFailure q E
  have existsOrder : ∃ n, P n :=
    ⟨_, Fintype.card_pos, reindex (Fintype.equivFin V) D,
      isQFree_transport (Fintype.equivFin V) hf, strongBallFailure_reindex _ hbad⟩
  let n := Nat.find existsOrder
  obtain ⟨hn, D₀, hf₀, hb₀⟩ : P n := Nat.find_spec existsOrder
  have existsArcs : ∃ k, ∃ E : Fin n → Fin n → Prop,
      IsQFree E q ∧ StrongBallFailure q E ∧ (arcSet E).card = k :=
    ⟨_, D₀, hf₀, hb₀, rfl⟩
  obtain ⟨E, hE, hfail, hcount⟩ := Nat.find_spec existsArcs
  have boundary : NonemptyBoundary E := by
    intro S hS hp
    by_contra hempty
    have closed : OAI.SeymourSecondNeighborhood.image E S ⊆ S := by
      intro y hy
      by_contra hnot
      exact hempty ⟨y, mem_sdiff.mpr ⟨hy, hnot⟩⟩
    let e := Fintype.equivFin S
    have child : P (Fintype.card S) :=
      ⟨by simpa only [Fintype.card_coe] using card_pos.mpr hS, reindex e (induced E S),
        isQFree_transport e (isQFree_subtype hE (· ∈ S)),
        strongBallFailure_reindex e (strongBallFailure_induced hfail closed)⟩
    have hlt := (card_lt_iff_ne_univ S).mpr hp
    have hle : n ≤ Fintype.card S := Nat.find_min' existsOrder child
    rw [Fintype.card_fin] at hlt
    rw [Fintype.card_coe] at hle
    exact (not_lt_of_ge hle) hlt
  refine ⟨n, hn, E, hE, hfail, ?_, boundary, ?_⟩
  · intro s hs hsb
    rw [hcount]
    exact Nat.find_min' existsArcs ⟨s, hs, hsb, rfl⟩
  · intro v
    have dpos : 0 < (firstNeighbors E v).card := by
      have hb := hfail v
      by_contra! hz
      rw [show (firstNeighbors E v).card = 0 by omega, Nat.mul_zero] at hb
      omega
    obtain ⟨w, hw⟩ := card_pos.mp dpos
    have hne : w ≠ v := by
      rintro rfl
      exact hE 1 (by decide) (by omega) w ⟨w, mem_firstNeighbors.mp hw, rfl⟩
    have hm : (univ.erase v : Finset (Fin n)).Nonempty := ⟨w, mem_erase.mpr ⟨hne, mem_univ w⟩⟩
    have hp : (univ.erase v : Finset (Fin n)) ≠ univ := fun eq =>
      notMem_erase v univ (eq.symm ▸ mem_univ v : v ∈ univ.erase v)
    obtain ⟨x, hx⟩ := boundary _ hm hp
    obtain ⟨hxin, hxout⟩ := mem_sdiff.mp hx
    have : x = v := by simpa using hxout
    subst x
    obtain ⟨y, _, hy⟩ := mem_image.mp hxin
    exact ⟨y, hy⟩


open OAI.SeymourSecondNeighborhood renaming image → relImage, mem_image → mem_relImage,
  image_union → relImage_union

/-- After the first exit from the left bank there are at most \(k\) remaining steps. -/
private theorem deletion_walk_cover {V : Type*} {D s : V → V → Prop} {I S T : Finset V}
    (hsub : ∀ x y, s x y → D x y) (hI : I ⊆ S)
    (hstep : ∀ x ∈ S, ∀ y, s x y → y ∈ I ∨ y ∈ T) {k : ℕ} {v z : V}
    (hv : v ∈ S) (hw : hasWalk s (k + 1) v z) :
    z ∈ I ∨ ∃ y ∈ T, ∃ t ≤ k, hasWalk D t y z := by
  induction k generalizing v with
  | zero =>
    obtain ⟨u, hvu, huz⟩ := hw
    change u = z at huz
    subst u
    rcases hstep v hv z hvu with hz | hz
    · exact Or.inl hz
    · exact Or.inr ⟨z, hz, 0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨u, hvu, huz⟩ := hw
    rcases hstep v hv u hvu with hu | hu
    · rcases ih (hI hu) huz with hz | ⟨y, hy, t, ht, hyz⟩
      · exact Or.inl hz
      · exact Or.inr ⟨y, hy, t, by omega, hyz⟩
    · exact Or.inr ⟨u, hu, k + 1, le_rfl, hasWalk_mono hsub huz⟩

private theorem scaled_augmentation_with_cover {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (S E : Finset V) (q : ℕ) (g : Finset V → ℕ) (cost : V → ℕ)
    (hzero : g ∅ = 0) (step : ∀ T ⊆ E, T ≠ E →
      ∃ v ∈ S, ∃ Q : Finset V, Q.Nonempty ∧ Q = (firstNeighbors D v ∩ E) \ T ∧
        g (T ∪ Q) + cost v ≤ g T + q * Q.card) :
    ∃ R ⊆ S, E ⊆ relImage D R ∧ g E + ∑ v ∈ R, cost v ≤ q * E.card := by
  classical
  let covered := fun R => E ∩ relImage D R
  let feasible := S.powerset.filter fun R => g (covered R) + ∑ v ∈ R, cost v ≤ q * (covered R).card
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image feasible Finset.card
    (show feasible.Nonempty from ⟨∅, by simp [feasible, covered, hzero]⟩)
  obtain ⟨hRS, hbudget⟩ := Finset.mem_filter.mp hR
  have hRsub := Finset.mem_powerset.mp hRS
  have hCE : covered R ⊆ E := Finset.inter_subset_left
  by_cases heq : covered R = E
  · refine ⟨R, hRsub, ?_, ?_⟩
    · intro z hz
      exact (Finset.mem_inter.mp (heq ▸ hz : z ∈ covered R)).2
    · simpa only [heq] using hbudget
  obtain ⟨v, hvS, Q, ⟨z, hz⟩, hQ, hnew⟩ := step _ hCE heq
  have hin : z ∈ firstNeighbors D v ∩ E := (Finset.mem_sdiff.mp (hQ ▸ hz)).1
  have hout : z ∉ covered R := (Finset.mem_sdiff.mp (hQ ▸ hz)).2
  have hvR : v ∉ R := fun hv => hout (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hin).2,
    mem_relImage.mpr ⟨v, hv, mem_firstNeighbors.mp (Finset.mem_inter.mp hin).1⟩⟩)
  have hcovered : covered (insert v R) = covered R ∪ Q := by
    ext x
    simp only [covered, hQ, Finset.mem_inter, mem_relImage, Finset.mem_insert,
      Finset.mem_union, Finset.mem_sdiff, mem_firstNeighbors]
    constructor
    · rintro ⟨hxE, y, rfl | hyR, hyx⟩
      · by_cases h : ∃ a ∈ R, D a x
        · exact Or.inl ⟨hxE, h⟩
        · exact Or.inr ⟨⟨hyx, hxE⟩, fun he => h he.2⟩
      · exact Or.inl ⟨hxE, y, hyR, hyx⟩
    · rintro (⟨hxE, y, hy, hyx⟩ | ⟨⟨hvx, hxE⟩, _⟩)
      · exact ⟨hxE, y, Or.inr hy, hyx⟩
      · exact ⟨hxE, v, Or.inl rfl, hvx⟩
  have hd : Disjoint (covered R) Q :=
    Finset.disjoint_left.mpr fun _ hr hq => (Finset.mem_sdiff.mp (hQ ▸ hq)).2 hr
  have hfeas : insert v R ∈ feasible := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvS hRsub), ?_⟩
    rw [hcovered, Finset.card_union_of_disjoint hd, Nat.mul_add, Finset.sum_insert hvR]
    omega
  have hmax' := hmax _ hfeas
  rw [Finset.card_insert_of_notMem hvR] at hmax'
  omega

/-- A set of distinct tails covers the outgoing boundary, and their individual
strong-ball deficits pay a term in the all-radius deletion bound. -/
theorem ball_subset_deficit_cover_of_arcMinimal {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) (D : V → V → Prop) (hf : IsQFree D q)
    (hbad : ∀ v, (outBall D q v).card < q * (firstNeighbors D v).card)
    (hmin : ∀ s : V → V → Prop, IsQFree s q →
      (∀ v, (outBall s q v).card < q * (firstNeighbors s v).card) →
      (arcSet D).card ≤ (arcSet s).card) :
    ∀ S : Finset V,
      ∃ R ⊆ S, (relImage D S \ S) ⊆ relImage D R ∧
      (relImage (fun x y => y ∈ outBall D (q - 1) x) (relImage D S) \ relImage D S).card
        + ∑ v ∈ R, (q * (firstNeighbors D v).card - (outBall D q v).card) ≤
          (q - 1) * (relImage D S \ S).card := by
  classical
  intro S
  let E := relImage D S \ S
  let I := relImage D S ∩ S
  let closed := relImage (fun x y => ∃ t ≤ q - 1, hasWalk D t x y)
  have hIE : I ⊆ S := Finset.inter_subset_right
  have hexit : ∀ x ∈ S, ∀ y, D x y → y ∈ I ∨ y ∈ E := by
    intro x hxs y hxy
    have hy : y ∈ relImage D S := mem_relImage.mpr ⟨x, hxs, hxy⟩
    by_cases hys : y ∈ S
    · exact Or.inl (Finset.mem_inter.mpr ⟨hy, hys⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hy, hys⟩)
  let cost := fun v => q * (firstNeighbors D v).card - (outBall D q v).card
  have hterminal : ∃ R ⊆ S, E ⊆ relImage D R ∧ (closed E \ I).card + ∑ v ∈ R, cost v ≤ q * E.card := by
    apply scaled_augmentation_with_cover D S E q (fun T => (closed T \ I).card) cost
    · simp [closed]
    intro T hT hproper
    let s : V → V → Prop := fun x y => D x y ∧ ¬ (x ∈ S ∧ y ∈ E \ T)
    have hsub : ∀ x y, s x y → D x y := fun _ _ he => he.1
    have hfree : IsQFree s q := fun t h1 ht v hw => hf t h1 ht v (hasWalk_mono hsub hw)
    have hstrict : (arcSet s).card < (arcSet D).card := by
      apply Finset.card_lt_card
      refine ⟨arcSet_mono (fun {_ _} he => hsub _ _ he), ?_⟩
      intro hback
      apply hproper
      refine Finset.Subset.antisymm hT ?_
      intro y hyE
      by_contra hyT
      obtain ⟨x, hx, hxy⟩ := mem_relImage.mp (Finset.mem_sdiff.mp hyE).1
      have hm : (x, y) ∈ arcSet D := mem_arcSet.mpr hxy
      have had : s x y := mem_arcSet.mp (hback hm)
      exact had.2 ⟨hx, Finset.mem_sdiff.mpr ⟨hyE, hyT⟩⟩
    have hgood : ∃ v, q * (firstNeighbors s v).card ≤ (outBall s q v).card := by
      by_contra! hn
      exact (Nat.not_le_of_lt hstrict) (hmin s hfree hn)
    obtain ⟨v, hv⟩ := hgood
    have hmono : outBall s q v ⊆ outBall D q v := by
      intro y hy
      obtain ⟨_, k, h1, hk, hw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, h1, hk, hasWalk_mono hsub hw⟩
    let Q := firstNeighbors D v \ firstNeighbors s v
    have hfirst : firstNeighbors s v ⊆ firstNeighbors D v :=
      fun _ he => mem_firstNeighbors.mpr (hsub _ _ (mem_firstNeighbors.mp he))
    have hbalance : Q.card + (firstNeighbors s v).card = (firstNeighbors D v).card :=
      Finset.card_sdiff_add_card_eq_card hfirst
    have hQn : Q.Nonempty := by
      apply Finset.card_pos.mp
      by_contra! hh
      have hcard : (firstNeighbors s v).card = (firstNeighbors D v).card := by omega
      rw [hcard] at hv
      exact (Nat.not_le_of_lt (hbad v)) (hv.trans (Finset.card_le_card hmono))
    have hcut : ∀ y ∈ Q, v ∈ S ∧ y ∈ E \ T := by
      intro y hy
      obtain ⟨hold, hnew⟩ := Finset.mem_sdiff.mp hy
      by_contra hn
      exact hnew (mem_firstNeighbors.mpr ⟨mem_firstNeighbors.mp hold, hn⟩)
    obtain ⟨y, hy⟩ := hQn
    have hvS := (hcut y hy).1
    have hstep : ∀ x ∈ S, ∀ z, s x z → z ∈ I ∨ z ∈ T := by
      intro x hx z he
      rcases hexit x hx z he.1 with hz | hz
      · exact Or.inl hz
      · exact Or.inr (by by_contra hn; exact he.2 ⟨hx, Finset.mem_sdiff.mpr ⟨hz, hn⟩⟩)
    have hcover : outBall s q v ⊆ I ∪ closed T := by
      intro z hz
      obtain ⟨_, k, h1, hk, hw⟩ := Finset.mem_filter.mp hz
      cases k with
      | zero => omega
      | succ k =>
        rcases deletion_walk_cover hsub hIE hstep hvS hw with hi | ⟨a, ha, t, ht, hw'⟩
        · exact Finset.mem_union_left _ hi
        · exact Finset.mem_union_right _ (mem_relImage.mpr ⟨a, ha, t, by omega, hw'⟩)
    let C := closed Q \ (I ∪ closed T)
    have hloss : C ⊆ outBall D q v \ outBall s q v := by
      intro z hz
      obtain ⟨hbq, hno⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨a, ha, t, ht, hw⟩ := mem_relImage.mp hbq
      have hva := mem_firstNeighbors.mp (Finset.mem_sdiff.mp ha).1
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, by omega, by omega, a, hva, hw⟩,
          fun h => hno (hcover h)⟩
    have hloss_card := Finset.card_le_card hloss
    have hballs := Finset.card_sdiff_add_card_eq_card hmono
    have hfirst_q := congrArg (q * ·) hbalance
    simp only [Nat.mul_add] at hfirst_q
    have hvbad := hbad v
    have hprice : C.card + cost v ≤ q * Q.card := by dsimp [cost]; omega
    have hsplit : closed (T ∪ Q) \ I ⊆ (closed T \ I) ∪ C := by
      intro z hz
      obtain ⟨hreach, hi⟩ := Finset.mem_sdiff.mp hz
      by_cases ht : z ∈ closed T
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, hi⟩)
      · have hun : closed (T ∪ Q) = closed T ∪ closed Q := relImage_union _ T Q
        rw [hun] at hreach
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_union.mp hreach).resolve_left ht, by simpa [Finset.mem_union] using And.intro hi ht⟩)
    have hQeq : Q = (firstNeighbors D v ∩ E) \ T := by
      ext z
      constructor
      · intro hz
        have he := hcut z hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp he.2).1⟩, (Finset.mem_sdiff.mp he.2).2⟩
      · intro hz
        obtain ⟨hfirstE, hn⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨hfirstD, he⟩ := Finset.mem_inter.mp hfirstE
        exact Finset.mem_sdiff.mpr ⟨hfirstD, fun hx =>
          (mem_firstNeighbors.mp hx).2 ⟨hvS, Finset.mem_sdiff.mpr ⟨he, hn⟩⟩⟩
    have hprice' := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    refine ⟨v, hvS, Q, ⟨y, hy⟩, hQeq, ?_⟩
    omega
  let Y := relImage (fun x y => y ∈ outBall D (q - 1) x) (relImage D S) \ relImage D S
  have hdis : Disjoint E Y :=
    Finset.disjoint_left.mpr fun _ he hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp he).1
  have hcover : E ∪ Y ⊆ closed E \ I := by
    intro y hy
    rcases Finset.mem_union.mp hy with he | hz
    · exact Finset.mem_sdiff.mpr ⟨mem_relImage.mpr ⟨y, he, 0, Nat.zero_le _, rfl⟩,
        fun hi => (Finset.mem_sdiff.mp he).2 (hIE hi)⟩
    obtain ⟨himage, hno⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_sdiff.mpr ⟨?_, fun hi => hno (Finset.mem_inter.mp hi).1⟩
    obtain ⟨x, hx, hxy⟩ := mem_relImage.mp himage
    obtain ⟨_, k, h1, hk, hw⟩ := Finset.mem_filter.mp hxy
    by_cases hxs : x ∈ S
    · cases k with
      | zero => omega
      | succ k =>
        rcases deletion_walk_cover (D := D) (fun _ _ h => h) hIE hexit hxs hw with
          hi | ⟨a, ha, t, ht, hw'⟩
        · exact False.elim (hno (Finset.mem_inter.mp hi).1)
        · exact mem_relImage.mpr ⟨a, ha, t, by omega, hw'⟩
    · exact mem_relImage.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxs⟩, k, hk, hw⟩
  obtain ⟨R, hRS, hRE, hbudget⟩ := hterminal
  refine ⟨R, hRS, hRE, ?_⟩
  have hcard := Finset.card_le_card hcover
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hscale : (q - 1) * E.card + E.card = q * E.card := by
    rw [← Nat.succ_mul, show (q - 1).succ = q by omega]
  change Y.card + ∑ v ∈ R, cost v ≤ (q - 1) * E.card
  omega

/-- Strict all-radius deletion from the positive cost of a boundary cover. -/
theorem ball_subset_deficit_of_arcMinimal {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) (D : V → V → Prop) (hf : IsQFree D q)
    (hb : NonemptyBoundary D)
    (hbad : ∀ v, (outBall D q v).card < q * (firstNeighbors D v).card)
    (hmin : ∀ s : V → V → Prop, IsQFree s q →
      (∀ v, (outBall s q v).card < q * (firstNeighbors s v).card) →
      (arcSet D).card ≤ (arcSet s).card) :
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      (relImage (fun x y => y ∈ outBall D (q - 1) x) (relImage D S) \ relImage D S).card
        < (q - 1) * (relImage D S \ S).card := by
  classical
  intro S hS hproper
  obtain ⟨R, _, hR, hbudget⟩ :=
    ball_subset_deficit_cover_of_arcMinimal (by omega) D hf hbad hmin S
  obtain ⟨z, hz⟩ := hb S hS hproper
  obtain ⟨v, hv, _⟩ := mem_relImage.mp (hR hz)
  have hpos := Nat.sub_pos_of_lt (hbad v)
  have hsum := Finset.single_le_sum
    (f := fun a => q * (firstNeighbors D a).card - (outBall D q a).card)
    (fun _ _ => Nat.zero_le _) hv
  omega

namespace BallReduction

open OAI.SeymourSecondNeighborhood
local notation "relImage" => OAI.SeymourSecondNeighborhood.image

/-- A walk in a transitive block either stays in the block, strictly increasing
its index when it takes a step, or projects to a positive walk in the base. -/
private theorem project_blowup_walk {V : Type*} {D : V → V → Prop} {m k : ℕ}
    {x z : V × Fin m} (walk : hasWalk (blowup D m) k x z) :
    (k = 0 ∧ x = z) ∨ (x.1 = z.1 ∧ x.2 < z.2) ∨
      ∃ t, 1 ≤ t ∧ t ≤ k ∧ hasWalk D t x.1 z.1 := by
  induction k generalizing x with
  | zero => exact Or.inl ⟨rfl, walk⟩
  | succ k ih =>
    obtain ⟨y, step, rest⟩ := walk
    rcases step with edge | ⟨same, inc⟩
    · right; right
      rcases ih rest with ⟨_, rfl⟩ | ⟨hyz, _⟩ | ⟨t, ht, htk, w⟩
      · exact ⟨1, le_rfl, by omega, y.1, edge, rfl⟩
      · exact ⟨1, le_rfl, by omega, y.1, edge, hyz⟩
      · exact ⟨t+1, by omega, by omega, y.1, edge, w⟩
    · right
      rcases ih rest with ⟨_, rfl⟩ | ⟨hyz, hlt⟩ | ⟨t, ht, htk, w⟩
      · exact Or.inl ⟨same, inc⟩
      · exact Or.inl ⟨same.trans hyz, lt_trans inc hlt⟩
      · exact Or.inr ⟨t, ht, by omega, same ▸ w⟩

theorem blowup_isQFree {V : Type*} {D : V → V → Prop} {q : ℕ}
    (hf : IsQFree D q) (m : ℕ) : IsQFree (blowup D m) q := by
  intro k hk hkq x walk
  rcases project_blowup_walk walk with ⟨h, _⟩ | ⟨_, h⟩ | ⟨t, ht, htk, w⟩
  · omega
  · exact (lt_irrefl _) h
  · exact hf t ht (htk.trans hkq) x.1 w

private theorem blowup_ball_sdiff_subset {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {m k : ℕ} (U : Finset (V × Fin m)) :
    relImage (fun y z => z ∈ outBall (blowup D m) k y) (relImage (blowup D m) U) \
        relImage (blowup D m) U ⊆
      (relImage (fun y z => z ∈ outBall D k y) (relImage D (U.image Prod.fst)) \
        relImage D (U.image Prod.fst)).product Finset.univ := by
  classical
  intro z hz
  obtain ⟨hzY, hzX⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨y, hyX, hyz⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hzY
  obtain ⟨x, hxU, hxy⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hyX
  obtain ⟨_, t, ht, htk, walk⟩ := Finset.mem_filter.mp hyz
  have hxS : x.1 ∈ U.image Prod.fst := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
  have not_base : z.1 ∉ relImage D (U.image Prod.fst) :=
    fun h => hzX (blowup_mem_image_of_mem_base_image U h)
  refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, not_base⟩, Finset.mem_univ _⟩
  have entire : hasWalk (blowup D m) (t+1) x z := ⟨y, hxy, walk⟩
  rcases project_blowup_walk entire with ⟨h, _⟩ | h | ⟨l, hl, hlt, base⟩
  · omega
  · exact False.elim (hzX (OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨x, hxU, Or.inr h⟩))
  · cases l with
    | zero => omega
    | succ l =>
      obtain ⟨v, hxv, tail⟩ := base
      have hvX : v ∈ relImage D (U.image Prod.fst) :=
        OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨x.1, hxS, hxv⟩
      cases l with
      | zero =>
        change v = z.1 at tail
        exact False.elim (not_base (tail ▸ hvX))
      | succ l =>
        exact OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨v, hvX,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, l+1, by omega, by omega, tail⟩⟩

/-- Transitive amplification of the all-radius deletion deficit. The strict
integer gap pays for at most one source representative from each base fiber. -/
theorem blowup_strict_ball_growth {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {q m : ℕ} (hq : 2 ≤ q) (hi : PositiveIndegree D)
    (hd : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      (relImage (fun x y => y ∈ outBall D (q-1) x) (relImage D S) \ relImage D S).card <
        (q-1) * (relImage D S \ S).card)
    (hm : (q-1)*Fintype.card V < m) :
    ∀ U : Finset (V × Fin m), U.Nonempty → U ≠ Finset.univ →
      (q-1)*U.card + (relImage (fun x y => y ∈ outBall (blowup D m) (q-1) x)
        (relImage (blowup D m) U)).card < q*(relImage (blowup D m) U).card := by
  classical
  intro U hU hproper
  let X := relImage (blowup D m) U
  let Y := relImage (fun x y => y ∈ outBall (blowup D m) (q-1) x) X
  change (q-1)*U.card + Y.card < q*X.card
  have hqeq : q = (q-1)+1 := by omega
  have hqX : q*X.card = (q-1)*X.card + X.card := by
    conv_lhs => rw [hqeq]
    rw [Nat.add_mul, Nat.one_mul]
  by_cases hS : U.image Prod.fst = Finset.univ
  · have hX : X = Finset.univ := blowup_image_eq_univ_of_full_support hi U hS
    have ult : U.card < X.card := by
      rw [hX]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hproper⟩)
    have ylt : Y.card ≤ X.card := hX ▸ Finset.card_le_card (Finset.subset_univ _)
    rw [hqX]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ult (by omega)) ylt
  · obtain ⟨p, hp⟩ := hU
    have hdef := hd (U.image Prod.fst) ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩ hS
    let A := relImage D (U.image Prod.fst)
    let S := U.image Prod.fst
    let F := relImage (fun x y => y ∈ outBall D (q-1) x) A \ A
    change F.card < (q-1)*(A \ S).card at hdef
    have gain : (Y \ X).card ≤ F.card * m := by
      simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
        Fintype.card_fin] using
        (Finset.card_le_card (blowup_ball_sdiff_subset (D := D) (k := q-1) U))
    have loss : (A \ S).card * m ≤ (X \ U).card := by
      simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
        Fintype.card_fin] using
        (Finset.card_le_card (blowup_boundary_product_subset (r := D) U))
    have src : (U \ X).card ≤ Fintype.card V := blowup_source_sdiff_card_le (r := D) U
    have amp : F.card*m + m ≤ (q-1)*((A \ S).card*m) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] using
        Nat.mul_le_mul_right m (Nat.succ_le_of_lt hdef)
    have cost : (q-1)*(U \ X).card + (Y \ X).card < (q-1)*(X \ U).card := by
      have hsmall := (Nat.mul_le_mul_left (q-1) src).trans_lt hm
      have hbig := Nat.mul_le_mul_left (q-1) loss
      omega
    have bal : (U \ X).card + X.card = (X \ U).card + U.card := by
      rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]
    have scaled := congrArg (fun n : ℕ => (q-1)*n) bal
    simp only [Nat.mul_add] at scaled
    have ycard : Y.card ≤ (Y \ X).card + X.card := Finset.card_le_card_sdiff_add_card
    omega

end BallReduction

/-- An arbitrary finite strong-ball failure produces an explicit transitive blowup
with positive indegree and strict all-radius subset growth. -/
theorem exists_strictBallSubsetGrowth_blowup {V : Type*} [Fintype V] [Nonempty V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} (hf : IsQFree D q)
    (hb : StrongBallFailure q D) :
    ∃ n : ℕ, 0 < n ∧ ∃ E : Fin n → Fin n → Prop,
      IsQFree E q ∧ StrongBallFailure q E ∧ PositiveIndegree E ∧
      let m := (q-1)*n+1
      IsQFree (blowup E m) q ∧ PositiveIndegree (blowup E m) ∧
        StrictBallSubsetGrowth q (blowup E m) := by
  classical
  obtain ⟨n, hn, E, hE, hfail, hmin, hbound, hpos⟩ :=
    exists_minimal_strongBallFailure hq hf hb
  refine ⟨n, hn, E, hE, hfail, hpos, BallReduction.blowup_isQFree hE _,
    blowup_positiveIndegree hpos _, ?_⟩
  apply BallReduction.blowup_strict_ball_growth hq hpos
    (ball_subset_deficit_of_arcMinimal hq E hE hbound hfail hmin)
  simp only [Fintype.card_fin, Nat.lt_succ_self]

/-- Refuting strict subset growth on positive-indegree, `q`-free graphs would
prove the full literal conjecture, for all outdegrees. -/
theorem literal_CH_of_no_strictBallSubsetGrowth
    (hno : ∀ (q : ℕ), 3 ≤ q → ∀ (V : Type) [Fintype V] [Nonempty V]
      (E : V → V → Prop), IsQFree E q → PositiveIndegree E → ¬ StrictBallSubsetGrowth q E) :
    CH.CaccettaHaggkvistConjecture := by
  classical
  apply literal_CH_of_no_leastCounterexample
  rintro q r n ⟨O⟩
  let : Nonempty (Fin n) := ⟨⟨0, O.hn⟩⟩
  have hfail : StrongBallFailure q O.adj := by
    intro v
    have hset : outBall O.adj q v ⊆ univ.erase v := by
      intro y hy
      obtain ⟨_, k, hk, hkq, hw⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨fun eq => O.hfree k hk hkq v (eq ▸ hw), mem_univ _⟩
    have hc := card_le_card hset
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc
    have same : firstNeighbors O.adj v = outN O.adj v := by
      ext y
      exact mem_firstNeighbors.trans mem_outN.symm
    rw [same]
    have hd := Nat.mul_le_mul_left q (O.hdeg v)
    have := O.hnq
    have := O.hn
    omega
  obtain ⟨m, hm, E, _, _, _, free, pos, growth⟩ :=
    exists_strictBallSubsetGrowth_blowup (by have := O.hq; omega) O.hfree hfail
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact hno q O.hq _ _ free pos growth

/-- All proper subsets of any one row satisfy the full q-fold Hall bound
into closed (q−1)-balls in an arc-minimal strong-ball failure. -/
theorem proper_neighbor_ball_hall_of_arcMinimal {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (D : V → V → Prop) (hf : IsQFree D q)
    (hbad : ∀ v, (outBall D q v).card < q * (firstNeighbors D v).card)
    (hmin : ∀ s : V → V → Prop, IsQFree s q →
      (∀ v, (outBall s q v).card < q * (firstNeighbors s v).card) →
      (arcSet D).card ≤ (arcSet s).card)
    (v : V) (T : Finset V) (hT : T ⊂ firstNeighbors D v) :
    q * T.card ≤ (T ∪ relImage (fun a b => b ∈ outBall D (q - 1) a) T).card := by
  classical
  let s : V → V → Prop := fun x y => D x y ∧ (x = v → y ∈ T)
  have hsub : ∀ x y, s x y → D x y := fun x y h => h.1
  have hfree : IsQFree s q := fun k h1 hq x hw => hf k h1 hq x (hasWalk_mono hsub hw)
  have hlt : (arcSet s).card < (arcSet D).card := by
    apply Finset.card_lt_card
    refine ⟨arcSet_mono (fun {_ _} he => hsub _ _ he), ?_⟩
    intro hback
    apply hT.2
    intro z hz
    have hm : (v,z) ∈ arcSet D := mem_arcSet.mpr (mem_firstNeighbors.mp hz)
    have hs : s v z := mem_arcSet.mp (hback hm)
    exact hs.2 rfl
  have hex : ∃ x, q * (firstNeighbors s x).card ≤ (outBall s q x).card := by
    by_contra! hnone
    exact (Nat.not_le_of_lt hlt) (hmin s hfree hnone)
  obtain ⟨x, hx⟩ := hex
  have hmono : outBall s q x ⊆ outBall D q x := by
    intro z hz
    obtain ⟨_, k, h1, hk, hw⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, h1, hk, hasWalk_mono hsub hw⟩
  have heq : x = v := by
    by_contra hn
    have hrow : firstNeighbors s x = firstNeighbors D x := by
      ext z
      simp only [mem_firstNeighbors]
      exact ⟨fun h => h.1, fun h => ⟨h, fun a => (hn a).elim⟩⟩
    rw [hrow] at hx
    exact (Nat.not_le_of_lt (hbad x)) (hx.trans (Finset.card_le_card hmono))
  subst x
  have hrow : firstNeighbors s v = T := by
    ext z
    exact ⟨fun h => (mem_firstNeighbors.mp h).2 rfl,
      fun h => mem_firstNeighbors.mpr ⟨mem_firstNeighbors.mp (hT.1 h), fun _ => h⟩⟩
  rw [hrow] at hx
  refine hx.trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨_, k, h1, hk, hw⟩ := Finset.mem_filter.mp hz
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨y, hvy, hyz⟩ := hw
    have hy := hvy.2 rfl
    cases k with
    | zero =>
      change y = z at hyz
      exact Finset.mem_union_left _ (hyz ▸ hy)
    | succ k =>
      exact Finset.mem_union_right _ (mem_relImage.mpr ⟨y, hy, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, k + 1, by omega, by omega, hasWalk_mono hsub hyz⟩⟩)

/-- The closed balls at the heads of one row together fill precisely its next ball. -/
private theorem neighbor_closed_balls_eq {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) (v : V) :
    firstNeighbors D v ∪ relImage (fun a b => b ∈ outBall D q a) (firstNeighbors D v) =
      outBall D (q + 1) v := by
  classical
  ext z
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by omega, by omega, z, mem_firstNeighbors.mp h, rfl⟩
    · obtain ⟨a, ha, hz⟩ := mem_relImage.mp h
      obtain ⟨_, k, h1, hk, hw⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, k + 1, by omega, by omega, a, mem_firstNeighbors.mp ha, hw⟩
  · intro hz
    obtain ⟨_, k, h1, hk, hw⟩ := Finset.mem_filter.mp hz
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a, hva, haz⟩ := hw
      cases k with
      | zero =>
        change a = z at haz
        exact Finset.mem_union_left _ (mem_firstNeighbors.mpr (haz ▸ hva))
      | succ k =>
        exact Finset.mem_union_right _ (mem_relImage.mpr
          ⟨a, mem_firstNeighbors.mpr hva, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, k + 1, by omega, by omega, haz⟩⟩)

/-- Uniformity of the row restriction of the transversal matroid. Any set of
labelled head slots, in any multiplicities at most q, has a matching precisely
up to the cardinality of the full reachable ball. -/
theorem neighbor_slots_match_iff_of_proper_hall {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) (D : V → V → Prop) (v : V)
    (hproper : ∀ T : Finset V, T ⊂ firstNeighbors D v →
      q * T.card ≤ (T ∪ relImage (fun a b => b ∈ outBall D (q - 1) a) T).card)
    (P : Finset (V × Fin q)) (hP : ∀ a ∈ P, a.1 ∈ firstNeighbors D v) :
    (∃ f : P → V, Function.Injective f ∧
      ∀ a, f a = a.val.1 ∨ f a ∈ outBall D (q - 1) a.val.1) ↔
      P.card ≤ (outBall D q v).card := by
  classical
  let K : P → Finset V := fun a => insert a.val.1 (outBall D (q - 1) a.val.1)
  have hfull := neighbor_closed_balls_eq (q - 1) D v
  rw [show q - 1 + 1 = q by omega] at hfull
  constructor
  · rintro ⟨f, hinj, hmem⟩
    have hball (a : P) : f a ∈ outBall D q v := by
      rw [← hfull]
      rcases hmem a with he | he
      · exact Finset.mem_union_left _ (he ▸ hP a.val a.property)
      · exact Finset.mem_union_right _ (mem_relImage.mpr ⟨a.val.1, hP a.val a.property, he⟩)
    let g : P → ↥(outBall D q v) := fun a => ⟨f a, hball a⟩
    have hg : Function.Injective g := fun _ _ h => hinj (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective g hg
  · intro hsize
    suffices hhall : ∀ B : Finset P, B.card ≤ (B.biUnion K).card by
      obtain ⟨f, hf, hmatch⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' K).mp hhall
      exact ⟨f, hf, fun i => Finset.mem_insert.mp (hmatch i)⟩
    intro B
    let H := B.image fun i => i.val.1
    have hH : H ⊆ firstNeighbors D v := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact hP a.val a.property
    have hheads : B.biUnion K = H ∪ relImage (fun a b => b ∈ outBall D (q - 1) a) H := by
      ext z
      constructor
      · intro hz
        obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp hz
        have hroot : a.val.1 ∈ H := Finset.mem_image.mpr ⟨a, ha, rfl⟩
        rcases Finset.mem_insert.mp h with h | h
        · exact Finset.mem_union_left _ (h ▸ hroot)
        · exact Finset.mem_union_right _ (mem_relImage.mpr ⟨_, hroot, h⟩)
      · intro hz
        rcases Finset.mem_union.mp hz with hh | hh
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
          exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_insert_self _ _⟩
        · obtain ⟨x, hx, h⟩ := mem_relImage.mp hh
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_insert_of_mem h⟩
    rw [hheads]
    by_cases heq : H = firstNeighbors D v
    · rw [heq, hfull]
      exact (show B.card ≤ P.card by simpa using B.card_le_univ).trans hsize
    have hrect : B.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H ×ˢ (Finset.univ : Finset (Fin q)) := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, Finset.mem_univ _⟩
    have hroom : B.card ≤ q * H.card := by
      simpa [Finset.card_product, Nat.mul_comm] using Finset.card_le_card hrect
    exact hroom.trans (hproper H ⟨hH, fun hb => heq (Finset.Subset.antisymm hH hb)⟩)

namespace BallReduction
local notation "relImage" => OAI.SeymourSecondNeighborhood.image

/-- In a least-order literal counterexample, child induction pays the entire complement
of each successor bank unless all the source vertices share the same minimum-degree
row and the whole graph has exactly the critical order. -/
theorem literal_bank_dichotomy {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hf : IsQFree D q)
    (hdeg : ∀ x, r ≤ (outN D x).card) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hprop : S ≠ Finset.univ) :
    let X := relImage D S
    n < X.card + (q-1)*(X \ S).card ∨
      (n = q*r ∧ X.card = r ∧ Disjoint S X ∧
        ∀ x ∈ S, outN D x = X ∧ x ∉ relImage (fun a b => b ∈ outBall D (q-1) a) X) := by
  classical
  intro X
  let I := X ∩ S
  let E := X \ S
  have split : E.card + I.card = X.card := Finset.card_sdiff_add_card_inter X S
  have row_sub {x} (hx : x ∈ S) : outN D x ⊆ X := by
    intro y hy
    exact OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨x,hx,mem_outN.mp hy⟩
  have hcoeff : q = (q-1)+1 := by have := O.hq; omega
  have scaled : q*E.card = (q-1)*E.card+E.card := by
    conv_lhs => rw [hcoeff]
    rw [Nat.add_mul,Nat.one_mul]
  by_cases hI : I.Nonempty
  · left
    have hIlt : I.card < n := by
      have isub : I ⊆ S := Finset.inter_subset_right
      have slt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _,hprop⟩)
      have sub := Finset.card_le_card isub
      simpa only [Finset.card_univ,Fintype.card_fin] using sub.trans_lt slt
    obtain ⟨x,hx,child⟩ := O.hchild_fwd D hf I hI hIlt
    have xS := (Finset.mem_inter.mp hx).2
    have rem : outN D x \ I ⊆ E := by
      intro y hy
      obtain ⟨out,ni⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨row_sub xS out,
        fun ys => ni (Finset.mem_inter.mpr ⟨row_sub xS out,ys⟩)⟩
    have row := Finset.card_sdiff_add_card_inter (outN D x) I
    have hrow : r ≤ (outN D x ∩ I).card + E.card := by
      have h := Finset.card_le_card rem
      have hr := hdeg x
      omega
    have total := O.hnq.trans (Nat.mul_le_mul_left q hrow)
    rw [Nat.mul_add] at total
    change n < X.card + (q-1)*E.card
    omega
  · have dis : Disjoint S X := Finset.disjoint_left.mpr fun x hs hx =>
        hI ⟨x,Finset.mem_inter.mpr ⟨hx,hs⟩⟩
    have ie : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    have ex : E.card = X.card := by simpa only [ie,Finset.card_empty,Nat.add_zero] using split
    obtain ⟨v,hv⟩ := hne
    have rle : r ≤ X.card := (hdeg v).trans (Finset.card_le_card (row_sub hv))
    by_cases small : n < X.card + (q-1)*E.card
    · exact Or.inl small
    · right
      rw [ex] at scaled small
      have qpos : 0 < q := by have := O.hq; omega
      have nx := O.hnq
      have eqX : X.card = r := by
        by_contra ne
        have hl := Nat.mul_lt_mul_of_pos_left (show r < X.card by omega) qpos
        omega
      have eqn : n = q*r := by rw [eqX] at small scaled; omega
      refine ⟨eqn,eqX,dis,?_⟩
      intro x hx
      have eq : outN D x = X := Finset.eq_of_subset_of_card_le (row_sub hx)
        (eqX ▸ hdeg x)
      refine ⟨eq,?_⟩
      intro back
      obtain ⟨a,ha,walk⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp back
      obtain ⟨_,k,hk,hkq,path⟩ := Finset.mem_filter.mp walk
      have step := mem_outN.mp (eq ▸ ha)
      exact hf (k+1) (by omega) (by omega) x ⟨a,step,path⟩

/-- The deletion deficit is intrinsic to the literal least-order counterexample,
including its regular trimming and its maximal completion. -/
theorem literal_subset_deficit {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hf : IsQFree D q)
    (hdeg : ∀ x, r ≤ (outN D x).card)
    (S : Finset (Fin n)) (hne : S.Nonempty) (hprop : S ≠ Finset.univ) :
    let X := relImage D S
    (relImage (fun a b => b ∈ outBall D (q-1) a) X \ X).card < (q-1)*(X \ S).card := by
  classical
  intro X
  let F := relImage (fun a b => b ∈ outBall D (q-1) a) X \ X
  have dis : Disjoint F X := Finset.sdiff_disjoint
  have count : (F ∪ X).card = F.card+X.card := Finset.card_union_of_disjoint dis
  change F.card < (q-1)*(X \ S).card
  rcases literal_bank_dichotomy O D hf hdeg S hne hprop with small | ⟨critical,deg,apart,rows⟩
  · have bound : (F ∪ X).card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ (F ∪ X)
    change n < X.card + (q-1)*(X \ S).card at small
    omega
  · obtain ⟨x,hx⟩ := hne
    have absent : x ∉ F ∪ X := by
      intro h
      rcases Finset.mem_union.mp h with hf' | he
      · exact (rows x hx).2 (Finset.mem_sdiff.mp hf').1
      · exact Finset.disjoint_left.mp apart hx he
    have bound : (F ∪ X).card < n := by
      have prop : F ∪ X ≠ Finset.univ := fun eq => absent (eq ▸ Finset.mem_univ x)
      simpa only [Finset.card_univ,Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,prop⟩)
    change X.card = r at deg
    change Disjoint S X at apart
    have ex : X \ S = X := Finset.sdiff_eq_self_of_disjoint apart.symm
    rw [ex,deg]
    have scale : q*r = (q-1)*r + r := by
      have hcoeff : q = (q-1)+1 := by have := O.hq; omega
      conv_lhs => rw [hcoeff]
      rw [Nat.add_mul,Nat.one_mul]
    omega

end BallReduction

namespace BallReduction
open OAI.SeymourSecondNeighborhood
local notation "relImage" => OAI.SeymourSecondNeighborhood.image

private theorem lift_blowup_walk {V : Type*} {D : V → V → Prop} {m k : ℕ}
    {x y : V} (hk : 0 < k) (walk : hasWalk D k x y) (a b : Fin m) :
    hasWalk (blowup D m) k (x,a) (y,b) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    obtain ⟨z, edge, rest⟩ := walk
    cases k with
    | zero =>
      change z = y at rest
      subst z
      exact ⟨(y,b), Or.inl edge, rfl⟩
    | succ k =>
      exact ⟨(z,a), Or.inl edge, ih (by omega) rest⟩

/-- Testing the top two representatives of the source fibers recovers the
base deletion deficit for every block size at least two. The same test retains
the additive bonus from sources when the cutoff exceeds two. -/
theorem deficit_of_blowup_strict_ball_growth {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (strict : ∀ U : Finset (V × Fin m), U.Nonempty → U ≠ Finset.univ →
      (q-1)*U.card + (relImage (fun x y => y ∈ outBall (blowup D m) (q-1) x)
        (relImage (blowup D m) U)).card < q*(relImage (blowup D m) U).card)
    (S : Finset V) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    let N := relImage D S
    let F := relImage (fun x y => y ∈ outBall D (q-1) x) N \ N
    F.card*m + (q-2)*(S \ N).card < (q-1)*(N \ S).card*m := by
  classical
  intro N F
  let I := S ∩ N
  let H := S \ N
  let a : Fin m := ⟨m-2, by omega⟩
  let b : Fin m := ⟨m-1, by omega⟩
  have hab : a < b := by change m-2 < m-1; omega
  let U := I.product (Finset.univ : Finset (Fin m)) ∪ H.product {a,b}
  let X := relImage (blowup D m) U
  let Y := relImage (fun x y => y ∈ outBall (blowup D m) (q-1) x) X
  have fiber (x : V) (hx : x ∈ S) (c : Fin m) (hc : c ∈ ({a,b} : Finset (Fin m))) :
      (x,c) ∈ U := by
    by_cases hxN : x ∈ N
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hx,hxN⟩, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,hxN⟩,hc⟩)
  have source {p : V × Fin m} (hp : p ∈ U) : p.1 ∈ S := by
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_inter.mp (Finset.mem_product.mp h).1).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h).1).1
  obtain ⟨v,hv⟩ := hne
  have Uproper : U ≠ Finset.univ := by
    intro hu
    apply hproper
    refine Finset.eq_univ_of_forall fun x => source (p := (x,b)) ?_
    rw [hu]; exact Finset.mem_univ _
  have score := strict U ⟨(v,b), fiber v hv b (by simp)⟩ Uproper
  change (q-1)*U.card + Y.card < q*X.card at score
  have image_base {x : V} (hx : x ∈ N) (c : Fin m) : (x,c) ∈ X := by
    obtain ⟨v',hv',edge⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hx
    exact OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨(v',b), fiber v' hv' b (by simp),
      Or.inl edge⟩
  have representative {x : V} (hx : x ∈ S) : (x,b) ∈ X :=
    OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨(x,a),fiber x hx a (by simp),Or.inr ⟨rfl,hab⟩⟩
  have lo : (N ∪ F).product (Finset.univ : Finset (Fin m)) ⊆ Y := by
    intro p hp
    rcases Finset.mem_union.mp (Finset.mem_product.mp hp).1 with hx | hx
    · obtain ⟨x,hxS,edge⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hx
      exact OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨(x,b),representative hxS,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, by omega, p, Or.inl edge, rfl⟩⟩
    · obtain ⟨x,hxN,hxp⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp (Finset.mem_sdiff.mp hx).1
      obtain ⟨_,k,hk,hkq,walk⟩ := Finset.mem_filter.mp hxp
      exact OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨(x,b),image_base hxN b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hkq, lift_blowup_walk hk walk b p.2⟩⟩
  have hi : X ⊆ N.product (Finset.univ : Finset (Fin m)) ∪ H.product {b} := by
    intro p hp
    obtain ⟨x,hx,edge⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hp
    by_cases hin : p.1 ∈ N
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hin, Finset.mem_univ _⟩)
    · rcases edge with edge | ⟨same,inc⟩
      · exact False.elim (hin (OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨x.1,source hx,edge⟩))
      · rcases Finset.mem_union.mp hx with h | h
        · exact False.elim (hin (same ▸ (Finset.mem_inter.mp (Finset.mem_product.mp h).1).2))
        · obtain ⟨hxH, hxidx⟩ := Finset.mem_product.mp h
          have hxbound : m-2 ≤ x.2.val := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxidx
            rcases hxidx with eq | eq
            · rw [eq]
            · rw [eq]
              change m-2 ≤ m-1
              omega
          have pidx : p.2 = b := Fin.ext (by
            change p.2.val = m-1
            have := p.2.isLt
            change x.2.val < p.2.val at inc
            omega)
          exact Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨same ▸ hxH, Finset.mem_singleton.mpr pidx⟩)
  have HU : U.card = I.card*m + H.card*2 := by
    have dis : Disjoint (I.product (Finset.univ : Finset (Fin m))) (H.product {a,b}) := by
      refine Finset.disjoint_left.mpr fun p hi' hh => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hh).1).2
        (Finset.mem_inter.mp (Finset.mem_product.mp hi').1).2
    change (I.product Finset.univ ∪ H.product {a,b}).card = _
    rw [Finset.card_union_of_disjoint dis]
    simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair (ne_of_lt hab)]
  have HX : X.card ≤ N.card*m + H.card := by
    have bound := (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
    simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
      Nat.mul_one] using bound
  have HY : (N.card + F.card)*m ≤ Y.card := by
    have dis : Disjoint N F := Finset.disjoint_left.mpr fun _ h hf => (Finset.mem_sdiff.mp hf).2 h
    simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint dis] using Finset.card_le_card lo
  have hN : N.card = (N \ S).card + I.card := by
    simpa only [I, Finset.inter_comm S N] using (Finset.card_sdiff_add_card_inter N S).symm
  have step := (Nat.add_le_add_left HY ((q-1)*U.card)).trans_lt
    (score.trans_le (Nat.mul_le_mul_left q HX))
  rw [HU, hN] at step
  change F.card*m + (q-2)*H.card < (q-1)*(N \ S).card*m
  have eq₁ : q = (q-2)+2 := by omega
  have eq₂ : q-1 = (q-2)+1 := by omega
  rw [eq₂] at step ⊢
  conv at step => rhs; rw [eq₁]
  nlinarith only [step]

end BallReduction

namespace BallReduction

open OAI.SeymourSecondNeighborhood

/-- The linear order of each fiber preserves every blocked reverse arc.
Distinct fibers lift a positive short return in the base; equal fibers are
already totally ordered. -/
theorem shortReturnComplete_blowup {V : Type*} {D : V → V → Prop} {q : ℕ}
    (hq : 2 ≤ q) (hc : ShortReturnComplete D q) (m : ℕ) :
    ShortReturnComplete (blowup D m) q := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  by_cases same : x = y
  · subst y
    rcases lt_trichotomy a b with lt | eq | gt
    · exact Or.inr ⟨1,by omega,(x,b),Or.inr ⟨rfl,lt⟩,rfl⟩
    · subst b
      exact Or.inr ⟨0,by omega,rfl⟩
    · exact Or.inl (Or.inr ⟨rfl,gt⟩)
  · rcases hc x y with rev | ⟨k,hk,walk⟩
    · exact Or.inl (Or.inl rev)
    · cases k with
      | zero => exact False.elim (same walk)
      | succ k => exact Or.inr ⟨k+1,hk,lift_blowup_walk (by omega) walk a b⟩

/-- The same least-order completed support yields a maximal, positive-indegree
blowup with strict subset growth, without further arc deletions or completion. -/
theorem least_completed_blowup_growth {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n) :
    let m := (q-1)*n+1
    IsQFree (blowup O.adj m) q ∧ ShortReturnComplete (blowup O.adj m) q ∧
    PositiveIndegree (blowup O.adj m) ∧ StrictBallSubsetGrowth q (blowup O.adj m) := by
  classical
  intro m
  have hq : 2 ≤ q := by have := O.hq; omega
  have defic := literal_subset_deficit O O.adj O.hfree O.hdeg
  have pos : PositiveIndegree O.adj := by
    intro x
    by_contra no
    push Not at no
    let S := (Finset.univ : Finset (Fin n)).erase x
    have sprop : S ≠ Finset.univ := by
      intro eq
      have mem : x ∈ S := by rw [eq]; exact Finset.mem_univ _
      exact Finset.notMem_erase x Finset.univ mem
    have sne : S.Nonempty := by
      apply Finset.card_pos.mp
      have card : S.card = n-1 := by simp [S]
      have hqn : (q-1)*r < n := O.hn_gt
      have hqr := Nat.mul_pos (by omega : 0 < q-1) O.hr
      omega
    have closed : OAI.SeymourSecondNeighborhood.image O.adj S ⊆ S := by
      intro y hy
      obtain ⟨v,_,edge⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨fun eq => no v (eq ▸ edge), Finset.mem_univ _⟩
    have impossible := defic S sne sprop
    simp only [Finset.sdiff_eq_empty_iff_subset.mpr closed,Finset.card_empty,Nat.mul_zero,
      Nat.not_lt_zero] at impossible
  refine ⟨blowup_isQFree O.hfree _,shortReturnComplete_blowup hq O.hcomplete _,
    blowup_positiveIndegree pos _,blowup_strict_ball_growth hq pos defic ?_⟩
  simp only [m,Fintype.card_fin,Nat.lt_succ_self]

end BallReduction

theorem literal_CH_of_no_maximal_strictBallSubsetGrowth
    (hno : ∀ (q : ℕ), 3 ≤ q → ∀ (V : Type) [Fintype V] [Nonempty V]
      (D : V → V → Prop), IsQFree D q → ShortReturnComplete D q →
        OAI.SeymourSecondNeighborhood.PositiveIndegree D → ¬ StrictBallSubsetGrowth q D) :
    CH.CaccettaHaggkvistConjecture := by
  classical
  apply literal_CH_of_no_leastCounterexample
  rintro q r n ⟨O⟩
  let : Nonempty (Fin n) := ⟨⟨0,O.hn⟩⟩
  let : Nonempty (Fin ((q-1)*n+1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨free,complete,pos,growth⟩ := BallReduction.least_completed_blowup_growth O
  exact hno q O.hq _ _ free complete pos growth

private theorem walk_split_at {V : Type*} (D : V → V → Prop) (a b : ℕ) (u z : V) :
    (∃ y, hasWalk D a u y ∧ hasWalk D b y z) ↔ hasWalk D (a+b) u z := by
  induction a generalizing u with
  | zero =>
    change (∃ y, u = y ∧ hasWalk D b y z) ↔ hasWalk D (0+b) u z
    simp
  | succ a ih =>
    rw [Nat.succ_add]
    constructor
    · rintro ⟨y, ⟨h, huh, hhy⟩, hyz⟩
      exact ⟨h, huh, (ih _).mp ⟨y, hhy, hyz⟩⟩
    · rintro ⟨h, huh, hhz⟩
      obtain ⟨y, hhy, hyz⟩ := (ih _).mpr hhz
      exact ⟨y, ⟨h, huh, hhy⟩, hyz⟩

/-- Composing two positive-radius balls gives exactly the walks of lengths
two through the sum of the radii, in any finite digraph. -/
theorem mem_mixed_ball_image_iff {V : Type*} [Fintype V] (D : V → V → Prop)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (S : Finset V) (z : V) :
    z ∈ relImage (fun x y => y ∈ outBall D b x) (relImage (fun x y => y ∈ outBall D a x) S) ↔
      ∃ u ∈ S, ∃ k, 2 ≤ k ∧ k ≤ a+b ∧ hasWalk D k u z := by
  classical
  constructor
  · intro hz
    obtain ⟨y, hy, hz⟩ := mem_relImage.mp hz
    obtain ⟨u, hu, hy⟩ := mem_relImage.mp hy
    obtain ⟨_, j, hj, hja, hwy⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, k, hk, hkb, hwz⟩ := Finset.mem_filter.mp hz
    exact ⟨u, hu, j+k, by omega, by omega, (walk_split_at D j k u z).mp ⟨y, hwy, hwz⟩⟩
  · rintro ⟨u, hu, k, hk, hkab, hw⟩
    let j := min a (k-1)
    have hsplit : j + (k-j) = k := by dsimp [j]; omega
    have hw' : hasWalk D (j + (k-j)) u z := hsplit.symm ▸ hw
    obtain ⟨y, huy, hyz⟩ := (walk_split_at D j (k-j) u z).mpr hw'
    exact mem_relImage.mpr ⟨y, mem_relImage.mpr ⟨u, hu, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, j, by dsimp [j]; omega, by dsimp [j]; omega, huy⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k-j, by dsimp [j]; omega, by dsimp [j]; omega, hyz⟩⟩

/-- The positive-ball relations commute on every root set. -/
theorem mixed_ball_images_commute {V : Type*} [Fintype V] (D : V → V → Prop)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (S : Finset V) :
    relImage (fun x y => y ∈ outBall D b x) (relImage (fun x y => y ∈ outBall D a x) S) =
      relImage (fun x y => y ∈ outBall D a x) (relImage (fun x y => y ∈ outBall D b x) S) := by
  ext z
  rw [mem_mixed_ball_image_iff D ha hb, mem_mixed_ball_image_iff D hb ha, Nat.add_comm a b]

/-- The larger-radius branch of asymmetric pruning gives the smaller-radius
bound on exactly the same witness. -/
theorem exists_smallBall_nonpos_growth_of_isQFree {m a b : ℕ} (hm : 0 < m)
    (ha : 1 ≤ a) (hab : a ≤ b) (D : Fin m → Fin m → Prop)
    (hf : IsQFree D (a + b)) (hpos : PositiveIndegree D) :
    let A : Fin m → Fin m → Prop := fun x y => y ∈ outBall D a x
    let B : Fin m → Fin m → Prop := fun x y => y ∈ outBall D b x
    ∃ S : Finset (Fin m), S.Nonempty ∧ S ≠ Finset.univ ∧
      2*(relImage A S).card ≤ S.card + (relImage B (relImage A S)).card := by
  classical
  intro A B
  have hb := ha.trans hab
  obtain ⟨S, hS, hpr, h | h⟩ := exists_asymBall_nonpos_growth_of_isQFree hm ha hb D hf hpos
  · exact ⟨S, hS, hpr, h⟩
  · have hsub : relImage A S ⊆ relImage B S := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := mem_relImage.mp hy
      obtain ⟨_, k, h1, hka, hw⟩ := Finset.mem_filter.mp hxy
      exact mem_relImage.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, h1, hka.trans hab, hw⟩⟩
    refine ⟨S, hS, hpr, ?_⟩
    change 2*(relImage B S).card ≤ S.card + (relImage A (relImage B S)).card at h
    rw [← mixed_ball_images_commute D ha hb S] at h
    exact le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) h

/-- Every proper nonempty root set strictly expands under one step if all the
strict subset inequalities hold. No indegree or cycle hypothesis is needed. -/
theorem StrictBallSubsetGrowth.card_lt_image {V : Type*} [Fintype V] {D : V → V → Prop}
    {q : ℕ} (hs : StrictBallSubsetGrowth q D) (hq : 2 ≤ q) (S : Finset V)
    (hS : S.Nonempty) (hp : S ≠ Finset.univ) : S.card < (relImage D S).card := by
  classical
  generalize he : (relImage D S).card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_contra! hsmall
    let X := relImage D S
    let Y := relImage (fun x y => y ∈ outBall D (q-1) x) X
    have hxk : X.card = k := he
    have hstrict : (q-1)*S.card + Y.card < q*X.card := hs S hS hp
    have hxle : X.card ≤ S.card := hxk ▸ hsmall
    have hprod := Nat.mul_le_mul_left (q-1) hxle
    have heq : q*X.card = (q-1)*X.card + X.card := by
      conv_lhs => rw [show q = (q-1)+1 by omega]
      exact Nat.succ_mul _ _
    have hylt : Y.card < X.card := by omega
    have hnext : relImage D X ⊆ Y := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := mem_relImage.mp hz
      exact mem_relImage.mpr ⟨y, hy, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, 1, by decide, by omega, z, hyz, rfl⟩⟩
    have hnextlt := (Finset.card_le_card hnext).trans_lt hylt
    have hxne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hxpr : X ≠ Finset.univ := by
      intro hx
      have hsuniv := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hp)
      rw [hx] at hxle
      omega
    exact (Nat.not_lt_of_ge hnextlt.le) (ih _ (hnextlt.trans_eq hxk) X hxne hxpr rfl)

private theorem radius_one_image {V : Type*} [Fintype V] (D : V → V → Prop) (S : Finset V) :
    relImage (fun x y => y ∈ outBall D 1 x) S = relImage D S := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨x, hx, hxz⟩ := mem_relImage.mp h
    obtain ⟨_, k, h1, hk, hw⟩ := Finset.mem_filter.mp hxz
    have he : k = 1 := by omega
    subst k
    obtain ⟨y, hxy, hyz⟩ := hw
    change y=z at hyz
    exact mem_relImage.mpr ⟨x, hx, hyz ▸ hxy⟩
  · intro h
    obtain ⟨x, hx, hxz⟩ := mem_relImage.mp h
    exact mem_relImage.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by decide, by decide, z, hxz, rfl⟩⟩

/-- Exact remaining window after combining strict subset growth and
asymmetric pruning. With d the first increment and g the outer increment, the
same proper root set satisfies 0 < d ≤ g < (q-1)d. -/
theorem exists_mixed_growth_window {m q : ℕ} (hm : 0 < m) (hq : 2 ≤ q)
    (D : Fin m → Fin m → Prop) (hf : IsQFree D q) (hpos : PositiveIndegree D)
    (hs : StrictBallSubsetGrowth q D) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ S ≠ Finset.univ ∧
      let X := relImage D S
      let Y := relImage (fun x y => y ∈ outBall D (q-1) x) X
      0 < X.card - S.card ∧ X.card - S.card ≤ Y.card - X.card ∧
        Y.card - X.card < (q-1)*(X.card - S.card) := by
  classical
  have hq' : 1+(q-1)=q := by omega
  obtain ⟨S, hS, hp, hw⟩ := exists_smallBall_nonpos_growth_of_isQFree
    (a := 1) (b := q-1) hm (by decide) (by omega) D (hq'.symm ▸ hf) hpos
  rw [radius_one_image D S] at hw
  let X := relImage D S
  let Y := relImage (fun x y => y ∈ outBall D (q-1) x) X
  change 2*X.card ≤ S.card + Y.card at hw
  have hSX : S.card < X.card := hs.card_lt_image hq S hS hp
  have hstrict : (q-1)*S.card + Y.card < q*X.card := hs S hS hp
  have hprod : q*X.card = (q-1)*S.card + (q-1)*(X.card-S.card) + X.card := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hSX.le]
    conv_lhs => rw [show q = (q-1)+1 by omega]
    exact Nat.succ_mul _ _
  refine ⟨S, hS, hp, ?_⟩
  change 0 < X.card - S.card ∧ X.card - S.card ≤ Y.card - X.card ∧
    Y.card - X.card < (q-1)*(X.card - S.card)
  omega

private theorem sheet_fiber_sum {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (D : V → V → Prop) (w : V → ℕ) (v : V) (s : I) (a b : ℕ) :
    (∑ z ∈ (univ : Finset I).sigma (fun j => outBall D (if j = s then b else a) v), w z.2) =
      (Fintype.card I - 1) * (∑ x ∈ outBall D a v, w x) + (∑ x ∈ outBall D b v, w x) := by
  classical
  rw [sum_sigma]
  let F := fun j : I => ∑ x ∈ outBall D (if j = s then b else a) v, w x
  change ∑ j, F j = _
  rw [← sum_erase_add _ F (mem_univ s)]
  have hoff : (∑ j ∈ univ.erase s, F j) =
      ∑ _j ∈ (univ : Finset I).erase s, (∑ x ∈ outBall D a v, w x) :=
    sum_congr rfl (fun j hj => by simp [F, (mem_erase.mp hj).1])
  rw [hoff]
  simp [F, card_erase_of_mem]

/-- A sheet map whose square has no fixed point allows one long move per root.
The same witness controls both radii, on any finite nonempty choice of sheets. -/
private theorem weighted_ball_sheet_map {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] [Nonempty V] (f : I → I) (hn : ∀ i, f (f i) ≠ i)
    {a b : ℕ} (hab : a ≤ b) (D : V → V → Prop) (hf : IsQFree D (a + b))
    (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ v : V, 2 * ((Fintype.card I - 1) * (∑ y ∈ outBall D a v, w y) +
              (∑ y ∈ outBall D b v, w y)) ≤
        (Fintype.card I - 1) * (∑ y ∈ outBall D (a + b) v, w y) +
          (∑ y ∈ outBall D (2 * b) v, w y) := by
  classical
  let first := fun i j : I => if j = f i then b else a
  let last := fun i j : I => if j = f (f i) then 2 * b else a + b
  let R : (Σ _ : I, V) → (Σ _ : I, V) → Prop := fun u v =>
    v.2 ∈ outBall D (first u.1 v.1) u.2
  have hback (i j : I) : first i j + first j i ≤ a + b := by
    dsimp [first]
    split_ifs <;> first | omega | exact False.elim (hn i (by grind))
  have ho : IsOriented R := by
    apply IsOriented.of_asymmetric
    intro u v huv hvu
    obtain ⟨_, k, hk, hkmax, hwk⟩ := mem_filter.mp huv
    obtain ⟨_, l, hl, hlmax, hwl⟩ := mem_filter.mp hvu
    have he := hback u.1 v.1
    exact hf (k + l) (by omega) (by omega) u.2 (hasWalk_append hwk hwl)
  have hone (i j : I) : first i j ≤ last i j := by
    dsimp [first, last]
    split_ifs <;> omega
  have htwo (i j k : I) : first i j + first j k ≤ last i k := by
    dsimp [first, last]
    split_ifs <;> first | omega | grind
  have : Nonempty (Σ _ : I, V) := ⟨⟨Classical.arbitrary I, Classical.arbitrary V⟩⟩
  obtain ⟨u, hu⟩ := weighted_secondNeighborhood_nat R ho (fun z => w z.2) (fun z => hw z.2)
  let T := (univ : Finset I).sigma (fun j => outBall D (last u.1 j) u.2)
  have hfirst : firstNeighbors R u =
      (univ : Finset I).sigma (fun j => outBall D (first u.1 j) u.2) := by
    ext z
    simp [mem_firstNeighbors, R]
  have hsub : firstNeighbors R u ∪ secondNeighbors R u ⊆ T := by
    intro z hz
    refine mem_sigma.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hz with h | h
    · obtain ⟨_, k, hk, hkmax, hwk⟩ := mem_filter.mp (mem_firstNeighbors.mp h)
      exact mem_filter.mpr ⟨mem_univ _, k, hk, hkmax.trans (hone _ _), hwk⟩
    · obtain ⟨_, _, v, huv, hvz⟩ := mem_secondNeighbors.mp h
      obtain ⟨_, k, hk, hkmax, hwk⟩ := mem_filter.mp huv
      obtain ⟨_, l, hl, hlmax, hwl⟩ := mem_filter.mp hvz
      have he := htwo u.1 v.1 z.1
      exact mem_filter.mpr ⟨mem_univ _, k + l, by omega, by omega, hasWalk_append hwk hwl⟩
  have hsum := sum_le_sum_of_subset (f := fun z : Σ _ : I, V => w z.2) hsub
  rw [sum_union (first_second_disjoint R u)] at hsum
  have hdouble : 2 * (∑ z ∈ firstNeighbors R u, w z.2) ≤ ∑ z ∈ T, w z.2 := by omega
  rw [hfirst] at hdouble
  exact ⟨u.2, (sheet_fiber_sum D w u.2 (f u.1) a b) ▸
    (sheet_fiber_sum D w u.2 (f (f u.1)) (a+b) (2*b)) ▸ hdouble⟩

/-- Mixed-radius weighted Seymour inequality with any number of sheets at least
three. There is a single base root for all four ball masses. -/
theorem weighted_mixed_ball_sheets {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {a b m : ℕ} (hab : a ≤ b) (hm : 3 ≤ m) (D : V → V → Prop)
    (hf : IsQFree D (a + b)) (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ v : V, 2 * ((m - 1) * (∑ y ∈ outBall D a v, w y) + (∑ y ∈ outBall D b v, w y)) ≤
        (m - 1) * (∑ y ∈ outBall D (a + b) v, w y) + (∑ y ∈ outBall D (2 * b) v, w y) := by
  have : NeZero m := ⟨by omega⟩
  let step := fun i : Fin m => (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)
  have hn (i : Fin m) : step (step i) ≠ i := by
    intro h
    have he := congrArg Fin.val h
    change (((i.val + 1) % m) + 1) % m = i.val at he
    have hi := i.isLt
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at he
      by_cases h2 : i.val + 1 + 1 < m
      · rw [Nat.mod_eq_of_lt h2] at he
        omega
      · rw [show i.val + 1 + 1 = m by omega, Nat.mod_self] at he
        omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (show 1 < m by omega)] at he
      omega
  simpa using weighted_ball_sheet_map step hn hab D hf w hw

/-! ### Part 11: Weighted `(k, 1)` Asymmetric Matrix Pruning, Maximal 3-Free Pinning,
    and Exact Literal `CH(3)` / `CH(4)` Bridges for Sullivan-2 and Symmetric 2-Balls -/

/-- Output guarantee of weighted `(k, 1)` asymmetric generic-rank matrix pruning:
    `k * |R \ R'| + |C \ C'| ≤ k * |H(R, C)| + |uncoveredZ(R, C, R', C')|`. -/
structure WeightedAsymPruningResult {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (r₁ r₂ : V → V → Prop) (R C R' C' : Finset (V × V)) : Prop where
  subset_left : R' ⊆ R
  subset_right : C' ⊆ C
  no_conflicts : AsymConflictFree r₁ r₂ R' C'
  retain_left : ∀ a ∈ R, (∀ b ∈ C, ¬ AsymConflict r₁ r₂ a b) → a ∈ R'
  retain_right : ∀ b ∈ C, (∀ a ∈ R, ¬ AsymConflict r₁ r₂ a b) → b ∈ C'
  deletion_bound : k * (R \ R').card + (C \ C').card ≤
    k * (asymH r₁ r₂ R C).card + (asymUncoveredZ r₁ r₂ R C R' C').card

/-- **Weighted `(k, 1)` Asymmetric Generic-Rank Matrix Pruning Theorem:**
    For every `k ≥ 1`, every pair of binary relations `(r₁, r₂)` on `V`, and all
    `R, C ⊆ V × V`, duplicating the left-tail coordinate by `Fin k` inside `asym_pruning`
    gives conflict-free `R' ⊆ R, C' ⊆ C` with `k |R \ R'| + |C \ C'| ≤ k |H| + |uncoveredZ|`. -/
theorem weighted_asym_pruning {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 0 < k) (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) :
    ∃ R' C', WeightedAsymPruningResult k r₁ r₂ R C R' C' := by
  classical
  let z0 : Fin k := ⟨0, hk⟩
  let r₁' : (V × Fin k) → (V × Fin k) → Prop := fun x y => r₁ x.1 y.1 ∧ y.2 = z0
  let r₂' : (V × Fin k) → (V × Fin k) → Prop := fun x y => r₂ x.1 y.1 ∧ x.2 = z0 ∧ y.2 = z0
  let embR : ((V × V) × Fin k) ↪ ((V × Fin k) × (V × Fin k)) :=
    ⟨fun x => ((x.1.1, x.2), (x.1.2, z0)), by
      intro ⟨⟨p1, j1⟩, t1⟩ ⟨⟨p2, j2⟩, t2⟩ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have hp : p1 = p2 := congrArg Prod.fst h1
      have ht : t1 = t2 := congrArg Prod.snd h1
      have hj : j1 = j2 := congrArg Prod.fst h2
      subst hp ht hj; rfl⟩
  let embC : (V × V) ↪ ((V × Fin k) × (V × Fin k)) :=
    ⟨fun x => ((x.1, z0), (x.2, z0)), by
      intro ⟨i1, s1⟩ ⟨i2, s2⟩ h
      have hi : i1 = i2 := congrArg (fun u => u.1.1) h
      have hs : s1 = s2 := congrArg (fun u => u.2.1) h
      subst hi hs; rfl⟩
  let R_big : Finset ((V × Fin k) × (V × Fin k)) := (R ×ˢ (Finset.univ : Finset (Fin k))).map embR
  let C_big : Finset ((V × Fin k) × (V × Fin k)) := C.map embC
  obtain ⟨R_big', C_big', hp⟩ := asym_pruning r₁' r₂' R_big C_big
  let R' : Finset (V × V) := R.filter (fun a => ∃ t : Fin k, embR (a, t) ∈ R_big')
  let C' : Finset (V × V) := C.filter (fun b => embC b ∈ C_big')
  have hsubR : R' ⊆ R := Finset.filter_subset _ R
  have hsubC : C' ⊆ C := Finset.filter_subset _ C
  have hconf : AsymConflictFree r₁ r₂ R' C' := by
    intro a ha b hb hcf
    obtain ⟨_, t, hat⟩ := Finset.mem_filter.mp ha
    have hbt : embC b ∈ C_big' := (Finset.mem_filter.mp hb).2
    exact hp.no_conflicts (embR (a, t)) hat (embC b) hbt ⟨⟨hcf.1, rfl⟩, ⟨hcf.2, rfl, rfl⟩⟩
  have hretL : ∀ a ∈ R, (∀ b ∈ C, ¬ AsymConflict r₁ r₂ a b) → a ∈ R' := by
    intro a ha hnc
    refine Finset.mem_filter.mpr ⟨ha, ⟨z0, hp.retain_left (embR (a, z0))
      (Finset.mem_map.mpr ⟨(a, z0), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩) ?_⟩⟩
    intro x hx hcf
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
    exact hnc b hb ⟨hcf.1.1, hcf.2.1⟩
  have hretR : ∀ b ∈ C, (∀ a ∈ R, ¬ AsymConflict r₁ r₂ a b) → b ∈ C' := by
    intro b hb hnc
    refine Finset.mem_filter.mpr ⟨hb, hp.retain_right (embC b)
      (Finset.mem_map.mpr ⟨b, hb, rfl⟩) ?_⟩
    intro x hx hcf
    obtain ⟨⟨a, t⟩, hat, rfl⟩ := Finset.mem_map.mp hx
    exact hnc a (Finset.mem_product.mp hat).1 ⟨hcf.1.1, hcf.2.1⟩
  have hdelR_sub : ((R \ R') ×ˢ (Finset.univ : Finset (Fin k))).map embR ⊆ R_big \ R_big' := by
    intro x hx
    obtain ⟨⟨a, t⟩, hat, rfl⟩ := Finset.mem_map.mp hx
    have haDiff : a ∈ R \ R' := (Finset.mem_product.mp hat).1
    obtain ⟨haR, haNotR'⟩ := Finset.mem_sdiff.mp haDiff
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr
      ⟨(a, t), Finset.mem_product.mpr ⟨haR, Finset.mem_univ _⟩, rfl⟩, ?_⟩
    intro hin
    exact haNotR' (Finset.mem_filter.mpr ⟨haR, ⟨t, hin⟩⟩)
  have hdelR_card : k * (R \ R').card ≤ (R_big \ R_big').card := by
    have hc := Finset.card_le_card hdelR_sub
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hc
    exact hc
  have hdelC_eq : C_big \ C_big' = (C \ C').map embC := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_map, C_big, C', Finset.mem_filter]
    constructor
    · rintro ⟨⟨b, hbC, rfl⟩, hnot⟩
      exact ⟨b, ⟨hbC, fun h => hnot h.2⟩, rfl⟩
    · rintro ⟨b, ⟨hbC, hnot⟩, rfl⟩
      exact ⟨⟨b, hbC, rfl⟩, fun hin => hnot ⟨hbC, hin⟩⟩
  have hH_sub : asymH r₁' r₂' R_big C_big ⊆
      ((asymH r₁ r₂ R C) ×ˢ (Finset.univ : Finset (Fin k))).map embR := by
    intro h hh
    simp only [asymH, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    obtain ⟨i', j', hRmem, hCmem, h1, h2⟩ := hh
    obtain ⟨⟨⟨p0, j0⟩, t0⟩, hpt, hEqR⟩ := Finset.mem_map.mp hRmem
    obtain ⟨⟨i0, s0⟩, his, hEqC⟩ := Finset.mem_map.mp hCmem
    have hpR : (p0, j0) ∈ R := (Finset.mem_product.mp hpt).1
    have hfst : (p0, t0) = h.1 := congrArg Prod.fst hEqR
    have hsnd : (j0, z0) = j' := congrArg Prod.snd hEqR
    have hcfst : (i0, z0) = i' := congrArg Prod.fst hEqC
    have hcsnd : (s0, z0) = h.2 := congrArg Prod.snd hEqC
    have hh_eq : h = embR ((p0, s0), t0) := Prod.ext hfst.symm hcsnd.symm
    rw [hh_eq]
    refine Finset.mem_map.mpr ⟨((p0, s0), t0), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    simp only [asymH, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨i0, j0, hpR, his, ?_, ?_⟩
    · have h1' : r₁ h.1.1 i'.1 := h1.1
      rw [← hfst, ← hcfst] at h1'; exact h1'
    · have h2' : r₂ h.2.1 j'.1 := h2.1
      rw [← hcsnd, ← hsnd] at h2'; exact h2'
  have hH_card : (asymH r₁' r₂' R_big C_big).card ≤ k * (asymH r₁ r₂ R C).card := by
    have hc := Finset.card_le_card hH_sub
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hc
    exact hc
  have hZ_sub : asymUncoveredZ r₁' r₂' R_big C_big R_big' C_big' ⊆
      (asymUncoveredZ r₁ r₂ R C R' C').map embC := by
    intro z hz
    simp only [asymUncoveredZ, Finset.mem_filter, Finset.mem_inter,
      OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage,
      OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage] at hz
    obtain ⟨⟨⟨p', hp'R, hr1⟩, ⟨s', hs'C, hr2⟩⟩, hnotCov⟩ := hz
    obtain ⟨⟨⟨p0, j0⟩, t0⟩, hpt, hEqR⟩ := Finset.mem_map.mp hp'R
    obtain ⟨⟨i0, s0⟩, his, hEqC⟩ := Finset.mem_map.mp hs'C
    have hpR : (p0, j0) ∈ R := (Finset.mem_product.mp hpt).1
    have hp'eq : (p0, t0) = p' := congrArg Prod.fst hEqR
    have hz2eq : (j0, z0) = z.2 := congrArg Prod.snd hEqR
    have hz1eq : (i0, z0) = z.1 := congrArg Prod.fst hEqC
    have hs'eq : (s0, z0) = s' := congrArg Prod.snd hEqC
    have hz_eq : z = embC (i0, j0) := Prod.ext hz1eq.symm hz2eq.symm
    rw [hz_eq] at hnotCov ⊢
    refine Finset.mem_map.mpr ⟨(i0, j0), ?_, rfl⟩
    simp only [asymUncoveredZ, Finset.mem_filter, Finset.mem_inter,
      OAI.SeymourSecondNeighborhood.Pruning.mem_leftImage,
      OAI.SeymourSecondNeighborhood.Pruning.mem_rightImage]
    refine ⟨⟨⟨p0, hpR, ?_⟩, ⟨s0, his, ?_⟩⟩, ?_⟩
    · have := hr1.1; rw [← hp'eq, ← hz1eq] at this; exact this
    · have := hr2.1; rw [← hs'eq, ← hz2eq] at this; exact this
    · rintro (⟨p1, hp1R', hp1r⟩ | ⟨s1, hs1C', hs1r⟩)
      · obtain ⟨_, t1, ht1⟩ := Finset.mem_filter.mp hp1R'
        exact hnotCov (Or.inl ⟨(p1, t1), ht1, ⟨hp1r, rfl⟩⟩)
      · have hs1' : embC (i0, s1) ∈ C_big' := (Finset.mem_filter.mp hs1C').2
        exact hnotCov (Or.inr ⟨(s1, z0), hs1', ⟨hs1r, rfl, rfl⟩⟩)
  have hZ_card : (asymUncoveredZ r₁' r₂' R_big C_big R_big' C_big').card ≤
      (asymUncoveredZ r₁ r₂ R C R' C').card := by
    have hc := Finset.card_le_card hZ_sub
    rw [Finset.card_map] at hc
    exact hc
  refine ⟨R', C', hsubR, hsubC, hconf, hretL, hretR, ?_⟩
  have hdel := hp.deletion_bound
  rw [hdelC_eq, Finset.card_map] at hdel
  omega

/-- **Maximal `q`-Free Admissibility Pinning (All `q`):**
    On any digraph satisfying `ShortReturnComplete D q`, every `(D, outBall D (q - 1))`-admissible
    pair `(P, Q)` forces `N⁺(p) ⊆ {j} ∪ N⁺(j)` for all `(p, j) ∈ P` and
    `N⁻(i) ⊆ {s} ∪ N⁻(s)` for all `(i, s) ∈ Q`. -/
theorem asymAdmissible_shortReturnComplete_pinning {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    (hcomp : ShortReturnComplete D q) {P Q : Finset (V × V)}
    (hadm : AsymAdmissible D (fun x y => y ∈ outBall D (q - 1) x) P Q) :
    (∀ p j, (p, j) ∈ P → outN D p ⊆ insert j (outN D j)) ∧
    (∀ i s, (i, s) ∈ Q → inN D i ⊆ insert s (inN D s)) := by
  classical
  have hB_iff : ∀ u v : V, u ≠ v → ¬ D v u → v ∈ outBall D (q - 1) u := by
    intro u v hne hnot
    rcases hcomp u v with hvu | ⟨k, hkq, hw⟩
    · exact False.elim (hnot hvu)
    · cases k with
      | zero => exact False.elim (hne hw)
      | succ k' =>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k' + 1, by omega, by omega, hw⟩
  constructor
  · intro p j hpj x hx
    have hpx : D p x := mem_outN.mp hx
    by_cases hxj : x = j
    · exact Finset.mem_insert.mpr (Or.inl hxj)
    · refine Finset.mem_insert.mpr (Or.inr (mem_outN.mpr ?_))
      by_contra hnjx
      have hB : j ∈ outBall D (q - 1) x := hB_iff x j hxj hnjx
      have hdiag : (x, x) ∈ Q := hadm.diag_right (OAI.SeymourSecondNeighborhood.Extremal.diagonal_mem x)
      exact hadm.compatible (p, j) hpj (x, x) hdiag ⟨hpx, hB⟩
  · intro i s his y hy
    have hyi : D y i := mem_inN.mp hy
    by_cases hys : y = s
    · exact Finset.mem_insert.mpr (Or.inl hys)
    · refine Finset.mem_insert.mpr (Or.inr (mem_inN.mpr ?_))
      by_contra hnys
      have hB : y ∈ outBall D (q - 1) s := hB_iff s y (Ne.symm hys) hnys
      have hdiag : (y, y) ∈ P := hadm.diag_left (OAI.SeymourSecondNeighborhood.Extremal.diagonal_mem y)
      exact hadm.compatible (y, y) hdiag (i, s) his ⟨hyi, hB⟩

private lemma walk_revAdj_iff {V : Type*} (D : V → V → Prop) :
    ∀ (k : ℕ) (u v : V), hasWalk (revAdj D) k u v ↔ hasWalk D k v u := by
  have hconcat : ∀ (k : ℕ) (x y z : V), hasWalk D k x y → D y z → hasWalk D (k + 1) x z := by
    intro k; induction k with
    | zero => intro x y z hxy hyz; subst hxy; exact ⟨z, hyz, rfl⟩
    | succ k ih => intro x y z ⟨w, hxw, hwy⟩ hyz; exact ⟨w, hxw, ih w y z hwy hyz⟩
  have hrev_concat : ∀ (k : ℕ) (x y z : V), hasWalk (revAdj D) k x y → revAdj D y z →
      hasWalk (revAdj D) (k + 1) x z := by
    intro k; induction k with
    | zero => intro x y z hxy hyz; subst hxy; exact ⟨z, hyz, rfl⟩
    | succ k ih => intro x y z ⟨w, hxw, hwy⟩ hyz; exact ⟨w, hxw, ih w y z hwy hyz⟩
  intro k; induction k with
  | zero => intro u v; exact eq_comm
  | succ k ih =>
    intro u v
    constructor
    · rintro ⟨w, huw, hwv⟩
      exact hconcat k v w u ((ih w v).mp hwv) huw
    · rintro ⟨w, hvw, hwu⟩
      exact hrev_concat k u w v ((ih u w).mpr hwu) hvw

private lemma disjoint_outBall_revOutBall {V : Type*} [Fintype V] {D : V → V → Prop}
    {a b : ℕ} (hf : IsQFree D (a + b)) (v : V) :
    Disjoint (outBall D a v) (outBall (revAdj D) b v) := by
  classical
  rw [Finset.disjoint_left]
  intro u hua hub
  obtain ⟨_, k₁, hk1_lo, hk1_hi, hw1⟩ := Finset.mem_filter.mp hua
  obtain ⟨_, k₂, hk2_lo, hk2_hi, hw2⟩ := Finset.mem_filter.mp hub
  have hw2' : hasWalk D k₂ u v := (walk_revAdj_iff D k₂ v u).mp hw2
  have hw := (walk_split_at D k₁ k₂ v v).mp ⟨u, hw1, hw2'⟩
  exact hf (k₁ + k₂) (by omega) (by omega) v hw

private lemma not_mem_outBall_self {V : Type*} [Fintype V] {D : V → V → Prop}
    {a q : ℕ} (haq : a ≤ q) (hf : IsQFree D q) (v : V) :
    v ∉ outBall D a v := by
  classical
  intro hv
  obtain ⟨_, k, hk1, hka, hw⟩ := Finset.mem_filter.mp hv
  exact hf k hk1 (hka.trans haq) v hw

/-- **Exact Literal `CH(q)` Bridge from the All-`q` Sullivan Ball Inequality (`|B_{q-1}⁻(v)| ≥ (q - 1) |N⁺(v)|`):**
    Any vertex `v` in a least literal `CH(q)` counterexample satisfying
    `(q - 1) |N⁺(v)| ≤ |B_{q-1}⁻(v)|` immediately yields a contradiction. -/
theorem LeastLiteralCHCounterexample.false_of_sullivan_allq {q r n : ℕ}
    (O : LeastLiteralCHCounterexample q r n)
    (hsull : ∃ v : Fin n, (q - 1) * (outN O.adj v).card ≤ (outBall (revAdj O.adj) (q - 1) v).card) :
    False := by
  classical
  obtain ⟨v, hv⟩ := hsull
  have h1 : outN O.adj v ⊆ outBall O.adj 1 v := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, le_rfl, ⟨u, mem_outN.mp hu, rfl⟩⟩
  have hq : 3 ≤ q := O.hq
  have hfree1 : IsQFree O.adj (1 + (q - 1)) := by
    have hEq : 1 + (q - 1) = q := by omega
    rw [hEq]; exact O.hfree
  have hdisj : Disjoint (outBall O.adj 1 v) (outBall (revAdj O.adj) (q - 1) v) :=
    disjoint_outBall_revOutBall (a := 1) (b := q - 1) hfree1 v
  have hsub : outBall O.adj 1 v ∪ outBall (revAdj O.adj) (q - 1) v ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hu with h | h
    · exact not_mem_outBall_self (by omega : 1 ≤ q) O.hfree u h
    · exact not_mem_outBall_self (by omega : q - 1 ≤ q) (isQFree_revAdj O.hfree) u h
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hcard
  have h1c := Finset.card_le_card h1
  have hdeg := O.hdeg v
  have hnq := O.hnq
  have hn := O.hn
  have hqr : q * r = r + (q - 1) * r := by
    calc q * r = (1 + (q - 1)) * r := by congr 1; omega
    _ = r + (q - 1) * r := by rw [add_mul, one_mul]
  have hmul_deg : (q - 1) * r ≤ (q - 1) * (outN O.adj v).card := Nat.mul_le_mul_left (q - 1) hdeg
  omega

/-- **Exact Literal `CH(3)` Bridge from Sullivan's Second Conjecture (`|B₂⁻(v)| ≥ 2 |N⁺(v)|`):** -/
theorem LeastLiteralCHCounterexample.false_of_sullivan2_q3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n)
    (hsull : ∃ v : Fin n, 2 * (outN O.adj v).card ≤ (outBall (revAdj O.adj) 2 v).card) :
    False :=
  O.false_of_sullivan_allq hsull

/-- **Exact Literal `CH(2k+1)` Bridge from the Odd Symmetric Ball Inequality (`M_{2k+1,sym}`):** -/
theorem LeastLiteralCHCounterexample.false_of_sym_odd_allq {k r n : ℕ}
    (O : LeastLiteralCHCounterexample (2 * k + 1) r n)
    (hsym : ∃ v : Fin n, 2 * (2 * k + 1) * (outN O.adj v).card ≤
      (outBall O.adj (k + 1) v).card + (outBall (revAdj O.adj) (k + 1) v).card +
      (outBall O.adj k v).card + (outBall (revAdj O.adj) k v).card) :
    False := by
  classical
  obtain ⟨v, hv⟩ := hsym
  have hbound1 : (outBall O.adj k v).card + (outBall (revAdj O.adj) (k + 1) v).card ≤ n - 1 := by
    have hfree1 : IsQFree O.adj (k + (k + 1)) := by
      have hEq : k + (k + 1) = 2 * k + 1 := by omega
      rw [hEq]; exact O.hfree
    have hdisj := disjoint_outBall_revOutBall (a := k) (b := k + 1) hfree1 v
    have hsub : outBall O.adj k v ∪ outBall (revAdj O.adj) (k + 1) v ⊆ Finset.univ.erase v := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.mp hu with h | h
      · exact not_mem_outBall_self (by omega : k ≤ 2 * k + 1) O.hfree u h
      · exact not_mem_outBall_self (by omega : k + 1 ≤ 2 * k + 1) (isQFree_revAdj O.hfree) u h
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hbound2 : (outBall O.adj (k + 1) v).card + (outBall (revAdj O.adj) k v).card ≤ n - 1 := by
    have hfree2 : IsQFree O.adj ((k + 1) + k) := by
      have hEq : (k + 1) + k = 2 * k + 1 := by omega
      rw [hEq]; exact O.hfree
    have hdisj := disjoint_outBall_revOutBall (a := k + 1) (b := k) hfree2 v
    have hsub : outBall O.adj (k + 1) v ∪ outBall (revAdj O.adj) k v ⊆ Finset.univ.erase v := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.mp hu with h | h
      · exact not_mem_outBall_self (by omega : k + 1 ≤ 2 * k + 1) O.hfree u h
      · exact not_mem_outBall_self (by omega : k ≤ 2 * k + 1) (isQFree_revAdj O.hfree) u h
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hmul_deg : 2 * (2 * k + 1) * r ≤ 2 * (2 * k + 1) * (outN O.adj v).card :=
    Nat.mul_le_mul_left (2 * (2 * k + 1)) (O.hdeg v)
  have hmul_nq : 2 * n ≤ 2 * ((2 * k + 1) * r) := Nat.mul_le_mul_left 2 O.hnq
  have hassoc : 2 * (2 * k + 1) * r = 2 * ((2 * k + 1) * r) := Nat.mul_assoc 2 (2 * k + 1) r
  have hn := O.hn
  omega

/-- **Exact Literal `CH(3)` Bridge from the Symmetric 3-Ball Inequality (`M3_sym`):**
    Any vertex `v` in a least literal `CH(3)` counterexample satisfying
    `6 |N⁺(v)| ≤ |B₂⁺(v)| + |B₂⁻(v)| + |N⁺(v)| + |N⁻(v)|` immediately yields a contradiction. -/
theorem LeastLiteralCHCounterexample.false_of_sym3_q3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n)
    (hsym : ∃ v : Fin n, 6 * (outN O.adj v).card ≤
      (outBall O.adj 2 v).card + (outBall (revAdj O.adj) 2 v).card +
      (outN O.adj v).card + (inN O.adj v).card) :
    False := by
  classical
  obtain ⟨v, hv⟩ := hsym
  have h1out : outN O.adj v ⊆ outBall O.adj 1 v := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, le_rfl, ⟨u, mem_outN.mp hu, rfl⟩⟩
  have h1in : inN O.adj v ⊆ outBall (revAdj O.adj) 1 v := fun u hu => by
    have huv : O.adj u v := mem_inN.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, le_rfl, ⟨u, huv, rfl⟩⟩
  have h1oc := Finset.card_le_card h1out
  have h1ic := Finset.card_le_card h1in
  refine O.false_of_sym_odd_allq (k := 1) ⟨v, ?_⟩
  change 6 * (outN O.adj v).card ≤
    (outBall O.adj 2 v).card + (outBall (revAdj O.adj) 2 v).card +
    (outBall O.adj 1 v).card + (outBall (revAdj O.adj) 1 v).card
  omega

/-- **Exact Literal `CH(2k)` Bridge from the Even Symmetric Ball Inequality (`M_{2k,sym}`):**
    Any vertex `v` in a least literal `CH(2k)` counterexample satisfying
    `2k |N⁺(v)| ≤ |B_k⁺(v)| + |B_k⁻(v)|` immediately yields a contradiction. -/
theorem LeastLiteralCHCounterexample.false_of_sym_even_allq {k r n : ℕ}
    (O : LeastLiteralCHCounterexample (2 * k) r n)
    (hsym : ∃ v : Fin n, (2 * k) * (outN O.adj v).card ≤
      (outBall O.adj k v).card + (outBall (revAdj O.adj) k v).card) :
    False := by
  classical
  obtain ⟨v, hv⟩ := hsym
  have hfree2 : IsQFree O.adj (k + k) := by
    have hEq : k + k = 2 * k := by omega
    rw [hEq]; exact O.hfree
  have hdisj := disjoint_outBall_revOutBall (a := k) (b := k) hfree2 v
  have hsub : outBall O.adj k v ∪ outBall (revAdj O.adj) k v ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hu with h | h
    · exact not_mem_outBall_self (by omega : k ≤ 2 * k) O.hfree u h
    · exact not_mem_outBall_self (by omega : k ≤ 2 * k) (isQFree_revAdj O.hfree) u h
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hc
  have hmul_deg : (2 * k) * r ≤ (2 * k) * (outN O.adj v).card :=
    Nat.mul_le_mul_left (2 * k) (O.hdeg v)
  have hnq := O.hnq
  have hn := O.hn
  omega

/-- **Exact Literal `CH(4)` Bridge from the Symmetric 2-Ball Inequality (`M4_sym`):** -/
theorem LeastLiteralCHCounterexample.false_of_sym4_q4 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 4 r n)
    (hsym : ∃ v : Fin n, 4 * (outN O.adj v).card ≤
      (outBall O.adj 2 v).card + (outBall (revAdj O.adj) 2 v).card) :
    False :=
  O.false_of_sym_even_allq (k := 2) hsym

/-! ### Part 12: Master Quadratic Form `Mquad`, Weighted Conjecture E,
    Behzad–Chartrand–Wall at `q = 4`, and Tournament Fisher-Lottery Unification -/

private lemma mem_exactSecondN {V : Type*} [Fintype V] {D : V → V → Prop} {i k : V} :
    k ∈ exactSecondN D i ↔ k ≠ i ∧ ¬ D i k ∧ ∃ j, D i j ∧ D j k := by
  classical
  simp [exactSecondN]

private lemma exactSecondN_revAdj_iff {V : Type*} [Fintype V] (D : V → V → Prop) (u v : V) :
    u ∈ exactSecondN (revAdj D) v ↔ v ∈ exactSecondN D u := by
  simp only [mem_exactSecondN, revAdj]
  constructor
  · rintro ⟨huv, hnot, w, hwv, huw⟩
    exact ⟨huv.symm, hnot, w, huw, hwv⟩
  · rintro ⟨hvu, hnot, w, huw, hwv⟩
    exact ⟨hvu.symm, hnot, w, hwv, huw⟩

private lemma sum_card_exactSecondN_revAdj {V : Type*} [Fintype V] (D : V → V → Prop) :
    (∑ v : V, (exactSecondN (revAdj D) v).card) = ∑ u : V, (exactSecondN D u).card := by
  classical
  have h1 : ∀ v : V, (exactSecondN (revAdj D) v).card =
      ∑ u : V, if u ∈ exactSecondN (revAdj D) v then 1 else 0 := fun v => by
    simp
  have h2 : ∀ u : V, (exactSecondN D u).card =
      ∑ v : V, if v ∈ exactSecondN D u then 1 else 0 := fun u => by
    simp
  simp_rw [h1, h2, exactSecondN_revAdj_iff]
  exact Finset.sum_comm

private lemma outN_card_add_exactSecondN_le_outBall2 {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (v : V) :
    (outN D v).card + (exactSecondN D v).card ≤ (outBall D 2 v).card := by
  classical
  have hdisj : Disjoint (outN D v) (exactSecondN D v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (mem_exactSecondN.mp hu2).2.1 (mem_outN.mp hu1)
  have hsub : outN D v ∪ exactSecondN D v ⊆ outBall D 2 v := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by decide, by decide, ⟨u, mem_outN.mp h, rfl⟩⟩
    · obtain ⟨_, _, w, hvw, hwu⟩ := mem_exactSecondN.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 2, by decide, by decide, ⟨w, hvw, u, hwu, rfl⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-- **Exact Behzad–Chartrand–Wall `q = 4` Bridge from Conjecture E (`∑ |N^{++}(v)| ≥ |E|`):**
    Every `r`-regular `4`-free digraph on `n ≤ 4r` vertices satisfying Conjecture E
    immediately yields `False` (hence `n ≥ 4r + 1` for all `r ≥ 1`). -/
theorem regular4Free_false_of_conjectureE {r n : ℕ} (hn : 0 < n) (hnq : n ≤ 4 * r)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 4)
    (hreg : ∀ v : Fin n, (outN D v).card = r ∧ (inN D v).card = r)
    (hconjE : n * r ≤ ∑ v : Fin n, (exactSecondN D v).card) :
    False := by
  classical
  have hpack : ∀ v : Fin n,
      (outBall D 2 v).card + (outBall (revAdj D) 2 v).card ≤ n - 1 := by
    intro v
    have hdisj := disjoint_outBall_revOutBall (a := 2) (b := 2) hfree v
    have hsub : outBall D 2 v ∪ outBall (revAdj D) 2 v ⊆ Finset.univ.erase v := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.mp hu with h | h
      · exact not_mem_outBall_self (by decide : 2 ≤ 4) hfree u h
      · exact not_mem_outBall_self (by decide : 2 ≤ 4) (isQFree_revAdj hfree) u h
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hin_eq : ∀ v : Fin n, (outN (revAdj D) v).card = (inN D v).card := by
    intro v; congr 1
  have hpoint : ∀ v : Fin n,
      2 * r + (exactSecondN D v).card + (exactSecondN (revAdj D) v).card ≤ n - 1 := by
    intro v
    have h1 := outN_card_add_exactSecondN_le_outBall2 D v
    have h2 := outN_card_add_exactSecondN_le_outBall2 (revAdj D) v
    rw [hin_eq v] at h2
    have hr1 := (hreg v).1
    have hr2 := (hreg v).2
    have hp := hpack v
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ => hpoint v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [sum_card_exactSecondN_revAdj D] at hsum
  have hlt : n * (n - 1) < n * (4 * r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hn
  have h4 : n * (4 * r) = 2 * (n * r) + 2 * (n * r) := by ring
  have h2 : n * (2 * r) = 2 * (n * r) := by ring
  omega

/-- **Exact Behzad–Chartrand–Wall `q = 4` Bridge from Master Conjecture Q (`Mquad`):**
    On any `r`-regular `4`-free digraph, the imbalance term `∑ (d⁺ - d⁻)²` vanishes, so
    unweighted `Mquad` (`2 ∑ |N^{++}| + ∑ (d⁺ - d⁻)² ≥ 2|E|`) directly forces `n ≥ 4r + 1`. -/
theorem regular4Free_false_of_Mquad {r n : ℕ} (hn : 0 < n) (hnq : n ≤ 4 * r)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 4)
    (hreg : ∀ v : Fin n, (outN D v).card = r ∧ (inN D v).card = r)
    (hmquad : (2 : ℝ) * (n * r : ℕ) ≤
      2 * (∑ v : Fin n, ((exactSecondN D v).card : ℝ)) +
      ∑ v : Fin n, (((outN D v).card : ℝ) - ((inN D v).card : ℝ)) ^ 2) :
    False := by
  have hzero : (∑ v : Fin n, (((outN D v).card : ℝ) - ((inN D v).card : ℝ)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [(hreg v).1, (hreg v).2, sub_self, zero_pow (by decide)]
  rw [hzero, add_zero] at hmquad
  have hcast : ((n * r : ℕ) : ℝ) ≤ ((∑ v : Fin n, (exactSecondN D v).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    linarith
  exact regular4Free_false_of_conjectureE hn hnq D hfree hreg (Nat.cast_le.mp hcast)

/-- **Weighted Conjecture E for All Undirected-Triangle-Free (e.g. Bipartite) Eulerian Digraphs:**
    For every oriented graph `D` with no transitive triangles (`D u v → D v z → ¬ D u z`) and
    every nonnegative Eulerian weight vector `w ≥ 0` (`A w = Aᵀ w`),
    `wᵀ N₂ w ≥ wᵀ A w`. Proof via Gibbs' inequality `log x ≤ x - 1` on the conserved
    circulation `F(u, v) = w u * w v * 1_{D u v}`. -/
theorem conjectureE_of_no_transitive_triangle_eulerian {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (heul : ∀ v, (∑ y ∈ outN D v, w y) = ∑ x ∈ inN D v, w x) :
    (∑ u : V, ∑ v ∈ outN D u, w u * w v) ≤ ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z := by
  classical
  let d : V → ℝ := fun u => ∑ y ∈ outN D u, w y
  let F : V → V → ℝ := fun u v => if D u v then w u * w v else 0
  let L : V → ℝ := fun u => if 0 < d u then Real.log (d u) else 0
  have hd_nonneg : ∀ u, 0 ≤ d u := fun u => Finset.sum_nonneg (fun y _ => hw y)
  have hF_nonneg : ∀ u v, 0 ≤ F u v := fun u v => by
    dsimp [F]; split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  have hF_zero_of_du : ∀ u v, d u = 0 → F u v = 0 := by
    intro u v hdu
    dsimp [F]
    split_ifs with huv
    · have hv0 : w v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw y)).mp hdu v (mem_outN.mpr huv)
      rw [hv0, mul_zero]
    · rfl
  have hF_zero_of_dv : ∀ u v, d v = 0 → F u v = 0 := by
    intro u v hdv
    dsimp [F]
    split_ifs with huv
    · dsimp only [d] at hdv
      rw [heul v] at hdv
      have hu0 : w u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hw x)).mp hdv u (mem_inN.mpr huv)
      rw [hu0, zero_mul]
    · rfl
  have hpoint : ∀ u v : V,
      F u v * (1 + L v - L u) ≤ if 0 < d u then F u v * (d v / d u) else 0 := by
    intro u v
    by_cases hdu : 0 < d u
    · by_cases hdv : 0 < d v
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hdv hdu)
        rw [Real.log_div hdv.ne' hdu.ne'] at hlog
        have hineq : 1 + L v - L u ≤ d v / d u := by
          dsimp [L]; simp only [hdv, hdu, ↓reduceIte]; linarith
        simpa only [hdu, ↓reduceIte] using mul_le_mul_of_nonneg_left hineq (hF_nonneg u v)
      · have hdv0 : d v = 0 := le_antisymm (not_lt.mp hdv) (hd_nonneg v)
        simp [hF_zero_of_dv u v hdv0]
    · have hdu0 : d u = 0 := le_antisymm (not_lt.mp hdu) (hd_nonneg u)
      simp [hF_zero_of_du u v hdu0]
  have hrow_step : ∀ u : V,
      (∑ v : V, if 0 < d u then F u v * (d v / d u) else 0) ≤
        ∑ z ∈ exactSecondN D u, w u * w z := by
    intro u
    by_cases hdu : 0 < d u
    · simp only [hdu, ↓reduceIte]
      have hsub_le : ∀ v : V, F u v * (d v / d u) ≤
          F u v * ((∑ z ∈ exactSecondN D u, w z) / d u) := by
        intro v
        by_cases huv : D u v
        · have hsub : outN D v ⊆ exactSecondN D u := by
            intro z hz
            have hvz : D v z := mem_outN.mp hz
            refine mem_exactSecondN.mpr ⟨?_, ht u v z huv hvz, v, huv, hvz⟩
            rintro rfl
            exact hf 2 (by decide) (by decide) z ⟨v, huv, z, hvz, rfl⟩
          have hdv_le : d v ≤ ∑ z ∈ exactSecondN D u, w z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdv_le hdu.le) (hF_nonneg u v)
        · simp [F, huv]
      calc (∑ v : V, F u v * (d v / d u))
          ≤ ∑ v : V, F u v * ((∑ z ∈ exactSecondN D u, w z) / d u) :=
            Finset.sum_le_sum (fun v _ => hsub_le v)
        _ = (∑ v : V, F u v) * ((∑ z ∈ exactSecondN D u, w z) / d u) := by
            rw [← Finset.sum_mul]
        _ = (w u * d u) * ((∑ z ∈ exactSecondN D u, w z) / d u) := by
            congr 1
            simp only [F, d, outN, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
        _ = w u * (∑ z ∈ exactSecondN D u, w z) := by
            field_simp [hdu.ne']
        _ = ∑ z ∈ exactSecondN D u, w u * w z := by
            rw [Finset.mul_sum]
    · simp only [hdu, ↓reduceIte, Finset.sum_const_zero]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (hw u) (hw z))
  have hsum_all : (∑ u : V, ∑ v : V, F u v * (1 + L v - L u)) ≤
      ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z :=
    (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v).trans
      (Finset.sum_le_sum fun u _ => hrow_step u)
  have hbal : (∑ u : V, ∑ v : V, F u v * L v) = ∑ u : V, ∑ v : V, F u v * L u := by
    rw [Finset.sum_comm (f := fun u v => F u v * L v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h1 : (∑ u : V, F u v) = w v * (∑ u ∈ inN D v, w u) := by
      simp only [F, inN, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, mul_comm]
    have h2 : (∑ u : V, F v u) = w v * d v := by
      simp only [F, d, outN, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [h1, h2]
    dsimp only [d]
    rw [heul v]
  have hsplit : (∑ u : V, ∑ v : V, F u v * (1 + L v - L u)) =
      (∑ u : V, ∑ v : V, F u v) + (∑ u : V, ∑ v : V, F u v * L v) -
        ∑ u : V, ∑ v : V, F u v * L u := by
    have hterm : ∀ u v : V, F u v * (1 + L v - L u) = F u v + F u v * L v - F u v * L u :=
      fun u v => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hE_eq : (∑ u : V, ∑ v : V, F u v) = ∑ u : V, ∑ v ∈ outN D u, w u * w v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [F, outN, Finset.sum_filter]
  rw [hsplit, hbal, add_sub_cancel_right, hE_eq] at hsum_all
  exact hsum_all

/-- **Unconditional Behzad–Chartrand–Wall at `q = 4` for Every Undirected-Triangle-Free
    (in particular, Every Bipartite) Regular Digraph (All `r ≥ 1`):** -/
theorem bcw_q4_of_no_transitive_triangle {r n : ℕ} (hn : 0 < n)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 4)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (hreg : ∀ v : Fin n, (outN D v).card = r ∧ (inN D v).card = r) :
    4 * r < n := by
  by_contra hle
  push Not at hle
  have hfree2 : IsQFree D 2 := fun k hk1 hk2 => hfree k hk1 (by omega)
  have heul : ∀ v : Fin n, (∑ y ∈ outN D v, (1 : ℝ)) = ∑ x ∈ inN D v, (1 : ℝ) := by
    intro v
    simp [(hreg v).1, (hreg v).2]
  have hE := conjectureE_of_no_transitive_triangle_eulerian D hfree2 ht
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) heul
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hE
  have hsum_out : (∑ u : Fin n, ((outN D u).card : ℝ)) = (n * r : ℕ) := by
    simp_rw [fun u => (hreg u).1]
    simp
  rw [hsum_out, ← Nat.cast_sum] at hE
  exact regular4Free_false_of_conjectureE hn hle D hfree hreg (Nat.cast_le.mp hE)

/-- Master quadratic form `Q(D, w) = 2 wᵀ (N₂ - A) w + ‖(A - Aᵀ) w‖₂²`. -/
noncomputable def mquad {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ) : ℝ :=
  2 * (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
  2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) +
  ∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2

/-- **Exact Sum-of-Squares Identity for Master Conjecture Q on Every Transitive Tournament `T_k`:**
    For every `k : ℕ` and every signed weight vector `w : Fin k → ℝ`,
    `mquad (· < ·) w = ∑ r : Fin (k - 1), (∑ a ≤ r, w a - ∑ b > r, w b)² ≥ 0`. -/
theorem Mquad_transitive_tournament (k : ℕ) (w : Fin k → ℝ) :
    (∑ i : Fin k, ((∑ j : Fin k, if i < j then w j else 0) -
                   (∑ j : Fin k, if j < i then w j else 0)) ^ 2) -
      2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) =
    ∑ r : Fin (k - 1), ((∑ a : Fin k, if a.val ≤ r.val then w a else 0) -
                        (∑ b : Fin k, if r.val < b.val then w b else 0)) ^ 2 := by
  let sgn : ℕ → ℕ → ℝ := fun i a => if i < a then 1 else if a < i then -1 else 0
  let chi : ℕ → ℕ → ℝ := fun r a => if a ≤ r then 1 else -1
  have h1var : ∀ (m a : ℕ), a < m + 1 →
      (∑ i ∈ Finset.range (m + 1), sgn i a) = -(∑ r ∈ Finset.range m, chi r a) := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have ha0 : a = 0 := by omega
      subst ha0
      simp [sgn]
    | succ m ih =>
      intro a ha
      rw [Finset.sum_range_succ (f := fun i => sgn i a),
          Finset.sum_range_succ (f := fun r => chi r a)]
      by_cases ham : a = m + 1
      · subst ham
        have hL : (∑ i ∈ Finset.range (m + 1), sgn i (m + 1)) = ((m + 1 : ℕ) : ℝ) := by
          have : ∀ i ∈ Finset.range (m + 1), sgn i (m + 1) = 1 := fun i hi => by
            have hlt : i < m + 1 := Finset.mem_range.mp hi
            simp [sgn, hlt]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hR : (∑ r ∈ Finset.range m, chi r (m + 1)) = -((m : ℕ) : ℝ) := by
          have : ∀ r ∈ Finset.range m, chi r (m + 1) = -1 := fun r hr => by
            have hlt : r < m := Finset.mem_range.mp hr
            dsimp [chi]; split_ifs <;> first | rfl | omega
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hsL : sgn (m + 1) (m + 1) = 0 := by simp [sgn]
        have hcL : chi m (m + 1) = -1 := by dsimp [chi]; split_ifs <;> first | rfl | omega
        rw [hL, hR, hsL, hcL]
        push_cast; ring
      · have ha' : a < m + 1 := by omega
        have hsL : sgn (m + 1) a = -1 := by dsimp [sgn]; split_ifs <;> first | rfl | omega
        have hcL : chi m a = 1 := by dsimp [chi]; split_ifs <;> first | rfl | omega
        rw [hsL, hcL, ih a ha']; ring
  have hcoeff_nat : ∀ (m a b : ℕ), a < m → b < m →
      (∑ i ∈ Finset.range m, sgn i a * sgn i b) - (if a ≠ b then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.range (m - 1), chi r a * chi r b := by
    intro m
    induction m with
    | zero => intro a _ ha; omega
    | succ m ih =>
      cases m with
      | zero =>
        intro a b ha hb
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0; subst hb0
        simp [sgn]
      | succ m =>
        intro a b ha hb
        change (∑ i ∈ Finset.range (m + 1 + 1), sgn i a * sgn i b) - (if a ≠ b then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.range (m + 1), chi r a * chi r b
        rw [Finset.sum_range_succ (f := fun i => sgn i a * sgn i b),
            Finset.sum_range_succ (f := fun r => chi r a * chi r b)]
        by_cases ham : a = m + 1
        · subst ham
          by_cases hbm : b = m + 1
          · subst hbm
            have hL : (∑ i ∈ Finset.range (m + 1), sgn i (m + 1) * sgn i (m + 1)) =
                ((m + 1 : ℕ) : ℝ) := by
              have : ∀ i ∈ Finset.range (m + 1), sgn i (m + 1) * sgn i (m + 1) = 1 := fun i hi => by
                have hlt : i < m + 1 := Finset.mem_range.mp hi
                simp [sgn, hlt]
              rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            have hR : (∑ r ∈ Finset.range m, chi r (m + 1) * chi r (m + 1)) = ((m : ℕ) : ℝ) := by
              have : ∀ r ∈ Finset.range m, chi r (m + 1) * chi r (m + 1) = 1 := fun r hr => by
                have hlt : r < m := Finset.mem_range.mp hr
                dsimp [chi]; split_ifs <;> first | omega | ring
              rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            have hsL : sgn (m + 1) (m + 1) * sgn (m + 1) (m + 1) = 0 := by simp [sgn]
            have hcL : chi m (m + 1) * chi m (m + 1) = 1 := by
              dsimp [chi]; split_ifs <;> first | omega | ring
            rw [hL, hR, hsL, hcL]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte]
            push_cast; ring
          · have hb' : b < m + 1 := by omega
            have hL : (∑ i ∈ Finset.range (m + 1), sgn i (m + 1) * sgn i b) =
                ∑ i ∈ Finset.range (m + 1), sgn i b := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hlt : i < m + 1 := Finset.mem_range.mp hi
              have h1 : sgn i (m + 1) = 1 := by simp [sgn, hlt]
              rw [h1, one_mul]
            have hR : (∑ r ∈ Finset.range m, chi r (m + 1) * chi r b) =
                -(∑ r ∈ Finset.range m, chi r b) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hlt : r < m := Finset.mem_range.mp hr
              have h1 : chi r (m + 1) = -1 := by dsimp [chi]; split_ifs <;> first | rfl | omega
              rw [h1]; ring
            have hsL : sgn (m + 1) (m + 1) * sgn (m + 1) b = 0 := by simp [sgn]
            have hcL : chi m (m + 1) * chi m b = -1 := by
              dsimp [chi]; split_ifs <;> first | omega | ring
            rw [hL, hR, hsL, hcL, h1var m b hb']
            split_ifs with hne
            · ring
            · exact absurd (Ne.symm hbm) hne
        · have ha' : a < m + 1 := by omega
          by_cases hbm : b = m + 1
          · subst hbm
            have hL : (∑ i ∈ Finset.range (m + 1), sgn i a * sgn i (m + 1)) =
                ∑ i ∈ Finset.range (m + 1), sgn i a := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hlt : i < m + 1 := Finset.mem_range.mp hi
              have h1 : sgn i (m + 1) = 1 := by simp [sgn, hlt]
              rw [h1, mul_one]
            have hR : (∑ r ∈ Finset.range m, chi r a * chi r (m + 1)) =
                -(∑ r ∈ Finset.range m, chi r a) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hlt : r < m := Finset.mem_range.mp hr
              have h1 : chi r (m + 1) = -1 := by dsimp [chi]; split_ifs <;> first | rfl | omega
              rw [h1]; ring
            have hsL : sgn (m + 1) a * sgn (m + 1) (m + 1) = 0 := by simp [sgn]
            have hcL : chi m a * chi m (m + 1) = -1 := by
              dsimp [chi]; split_ifs <;> first | omega | ring
            rw [hL, hR, hsL, hcL, h1var m a ha']
            split_ifs with hne
            · ring
            · exact absurd ham hne
          · have hb' : b < m + 1 := by omega
            have hsL : sgn (m + 1) a * sgn (m + 1) b = 1 := by
              dsimp [sgn]; split_ifs <;> first | omega | ring
            have hcL : chi m a * chi m b = 1 := by
              dsimp [chi]; split_ifs <;> first | omega | ring
            have hih := ih a b ha' hb'
            simp only [Nat.add_sub_cancel] at hih
            rw [hsL, hcL]
            linarith
  have hcoeff : ∀ (a b : Fin k),
      (∑ i : Fin k, sgn i.val a.val * sgn i.val b.val) - (if a ≠ b then (1 : ℝ) else 0) =
        ∑ r : Fin (k - 1), chi r.val a.val * chi r.val b.val := by
    intro a b
    rw [Fin.sum_univ_eq_sum_range (fun i => sgn i a.val * sgn i b.val),
        Fin.sum_univ_eq_sum_range (fun r => chi r a.val * chi r b.val)]
    have hne : (a ≠ b) ↔ (a.val ≠ b.val) := by simp [Fin.ext_iff]
    simp only [hne]
    exact hcoeff_nat k a.val b.val a.isLt b.isLt
  have hlhs_lin : ∀ i : Fin k,
      (∑ j : Fin k, if i < j then w j else 0) - (∑ j : Fin k, if j < i then w j else 0) =
        ∑ a : Fin k, sgn i.val a.val * w a := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [sgn]
    rcases lt_trichotomy i a with h | rfl | h
    · have h1 : i.val < a.val := h
      have h2 : ¬ a < i := not_lt.mpr h.le
      simp only [h, h1, h2, ↓reduceIte]; ring
    · have h1 : ¬ i < i := lt_irrefl i
      have h2 : ¬ i.val < i.val := lt_irrefl _
      simp only [h1, h2, ↓reduceIte]; ring
    · have h1 : ¬ i < a := not_lt.mpr h.le
      have h2 : ¬ i.val < a.val := h1
      have h3 : a.val < i.val := h
      simp only [h, h1, h2, h3, ↓reduceIte]; ring
  have hrhs_lin : ∀ r : Fin (k - 1),
      (∑ a : Fin k, if a.val ≤ r.val then w a else 0) -
      (∑ b : Fin k, if r.val < b.val then w b else 0) =
        ∑ a : Fin k, chi r.val a.val * w a := by
    intro r
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [chi]
    by_cases h : a.val ≤ r.val
    · have h' : ¬ r.val < a.val := not_lt.mpr h
      simp only [h, h', ↓reduceIte]; ring
    · have h' : r.val < a.val := lt_of_not_ge h
      simp only [h, h', ↓reduceIte]; ring
  have h2ab : 2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) =
      ∑ a : Fin k, ∑ b : Fin k, (if a ≠ b then (1 : ℝ) else 0) * (w a * w b) := by
    have hsym : (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) =
        ∑ a : Fin k, ∑ b : Fin k, if b < a then w a * w b else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have hadd : 2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) =
        (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) +
        (∑ a : Fin k, ∑ b : Fin k, if b < a then w a * w b else 0) := by linarith
    rw [hadd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · simp
    · simp [h, not_lt.mpr h.le, h.ne']
  simp_rw [hlhs_lin, hrhs_lin]
  rw [h2ab]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hswapL : (∑ i : Fin k, ∑ a : Fin k, ∑ b : Fin k, sgn i.val a.val * w a * (sgn i.val b.val * w b)) =
      ∑ a : Fin k, ∑ b : Fin k, (∑ i : Fin k, sgn i.val a.val * sgn i.val b.val) * (w a * w b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hswapR : (∑ r : Fin (k - 1), ∑ a : Fin k, ∑ b : Fin k, chi r.val a.val * w a * (chi r.val b.val * w b)) =
      ∑ a : Fin k, ∑ b : Fin k, (∑ r : Fin (k - 1), chi r.val a.val * chi r.val b.val) * (w a * w b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hswapL, hswapR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sub_mul, hcoeff a b]

/-- **Exact Laplacian + Common-Neighbor Decomposition of Master Conjecture Q (`A² = N₂`):**
    For every oriented graph `D` with no transitive triangles and at most one directed 2-path
    between any pair of vertices (e.g. undirected girth ≥ 5), and every `w ≥ 0`,
    `mquad D w ≥ 0` via an explicit sum of squared arc differences plus nonnegative common-neighbor
    products. -/
theorem Mquad_of_no_triangle_diamond {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (hdiam : ∀ u z v₁ v₂, D u v₁ → D v₁ z → D u v₂ → D v₂ z → v₁ = v₂)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    0 ≤ mquad D w := by
  classical
  have hcross : (∑ v : V, (∑ y ∈ outN D v, w y) * (∑ x ∈ inN D v, w x)) =
      ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z := by
    have h1 : (∑ v : V, (∑ y ∈ outN D v, w y) * (∑ x ∈ inN D v, w x)) =
        ∑ u : V, ∑ z : V, ∑ v : V, if D u v ∧ D v z then w u * w z else 0 := by
      trans (∑ v : V, ∑ u : V, ∑ z : V, if D u v ∧ D v z then w u * w z else 0)
      · refine Finset.sum_congr rfl fun v _ => ?_
        simp only [outN, inN, Finset.sum_filter]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
        by_cases h1 : D u v <;> by_cases h2 : D v z <;> simp [h1, h2, mul_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfilt : (∑ z ∈ exactSecondN D u, w u * w z) =
        ∑ z : V, if z ∈ exactSecondN D u then w u * w z else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext z; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ exactSecondN D u
    · simp only [hz, ↓reduceIte]
      obtain ⟨_, _, v0, huv0, hv0z⟩ := mem_exactSecondN.mp hz
      rw [Finset.sum_eq_single v0]
      · simp only [huv0, hv0z, and_self, ↓reduceIte]
      · intro v _ hvne
        have hnot : ¬ (D u v ∧ D v z) := fun ⟨huv, hvz⟩ =>
          hvne (hdiam u z v v0 huv hvz huv0 hv0z)
        simp only [hnot, ↓reduceIte]
      · intro hv0; exact absurd (Finset.mem_univ v0) hv0
    · simp only [hz, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro v _
      have hnot : ¬ (D u v ∧ D v z) := by
        rintro ⟨huv, hvz⟩
        apply hz
        refine mem_exactSecondN.mpr ⟨?_, ht u v z huv hvz, v, huv, hvz⟩
        rintro rfl
        exact hf 2 (by decide) (by decide) z ⟨v, huv, z, hvz, rfl⟩
      simp only [hnot, ↓reduceIte]
  have hsq_split : ∀ (S : Finset V),
      (∑ x ∈ S, w x) ^ 2 =
        (∑ x ∈ S, (w x) ^ 2) + ∑ x ∈ S, ∑ y ∈ S, if x ≠ y then w x * w y else 0 := by
    intro S
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsplit : (∑ y ∈ S, w x * w y) =
        (w x * w x) + ∑ y ∈ S, if x ≠ y then w x * w y else 0 := by
      have : (∑ y ∈ S, w x * w y) =
          (∑ y ∈ S, if x = y then w x * w y else 0) +
          (∑ y ∈ S, if x ≠ y then w x * w y else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h]
      rw [this]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [Ne.symm hyx]
      · intro hx'; exact absurd hx hx'
    rw [hsplit, sq]
  have hdiag_out : (∑ v : V, ∑ y ∈ outN D v, (w y) ^ 2) =
      ∑ u : V, ∑ v ∈ outN D u, (w v) ^ 2 := rfl
  have hdiag_in : (∑ v : V, ∑ x ∈ inN D v, (w x) ^ 2) =
      ∑ u : V, ∑ v ∈ outN D u, (w u) ^ 2 := by
    simp only [inN, outN, Finset.sum_filter]
    exact Finset.sum_comm
  have hexpand : mquad D w =
      (∑ u : V, ∑ v ∈ outN D u, (w u - w v) ^ 2) +
      (∑ v : V, ∑ y1 ∈ outN D v, ∑ y2 ∈ outN D v, if y1 ≠ y2 then w y1 * w y2 else 0) +
      (∑ v : V, ∑ x1 ∈ inN D v, ∑ x2 ∈ inN D v, if x1 ≠ x2 then w x1 * w x2 else 0) := by
    unfold mquad
    have hsub_sq : (∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2) =
        (∑ v : V, (∑ y ∈ outN D v, w y) ^ 2) +
        (∑ v : V, (∑ x ∈ inN D v, w x) ^ 2) -
        2 * (∑ v : V, (∑ y ∈ outN D v, w y) * (∑ x ∈ inN D v, w x)) := by
      have hterm : ∀ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2 =
          (∑ y ∈ outN D v, w y) ^ 2 + (∑ x ∈ inN D v, w x) ^ 2 -
            2 * ((∑ y ∈ outN D v, w y) * (∑ x ∈ inN D v, w x)) := fun v => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsub_sq, hcross]
    simp_rw [hsq_split, Finset.sum_add_distrib]
    rw [hdiag_out, hdiag_in]
    have hlap : (∑ u : V, ∑ v ∈ outN D u, (w u - w v) ^ 2) =
        (∑ u : V, ∑ v ∈ outN D u, (w u) ^ 2) +
        (∑ u : V, ∑ v ∈ outN D u, (w v) ^ 2) -
        2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) := by
      have hterm : ∀ u v : V, (w u - w v) ^ 2 = (w u) ^ 2 + (w v) ^ 2 - 2 * (w u * w v) :=
        fun u v => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  rw [hexpand]
  have h1 : 0 ≤ ∑ u : V, ∑ v ∈ outN D u, (w u - w v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have h2 : 0 ≤ ∑ v : V, ∑ y1 ∈ outN D v, ∑ y2 ∈ outN D v, if y1 ≠ y2 then w y1 * w y2 else 0 :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun y1 _ => Finset.sum_nonneg fun y2 _ => by
      split_ifs
      · exact mul_nonneg (hw y1) (hw y2)
      · exact le_rfl
  have h3 : 0 ≤ ∑ v : V, ∑ x1 ∈ inN D v, ∑ x2 ∈ inN D v, if x1 ≠ x2 then w x1 * w x2 else 0 :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => by
      split_ifs
      · exact mul_nonneg (hw x1) (hw x2)
      · exact le_rfl
  linarith

/-- **Fisher-Lottery Unification on All Finite Tournaments:**
    On any finite tournament `T`, any skew-symmetric Fisher equilibrium `p ≥ 0`
    (`p(N⁻(j)) ≤ p(N⁺(j))` for all `j`, with equality whenever `p j > 0`) simultaneously
    certifies dual Sullivan-1 (`p(N⁻(j)) ≤ p(N^{++}(j))`), dual SNC (`p(N⁻(j)) ≤ p(N^{--}(j))`),
    dual Sullivan-2 (`2 p(N⁻(j)) ≤ p(B₂⁺(j))`), and dual `M(c)` for every `c ≥ 1`
    (including `M4_sym` at `c = 2` and `M3_sym` at `c = 3`). -/
theorem sullivan_and_sym_of_fisher_tournament {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T]
    (hori : OAI.SeymourSecondNeighborhood.IsOriented T)
    (htourn : ∀ u v : V, u ≠ v → T u v ∨ T v u)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hfish : ∀ j, (∑ i ∈ inN T j, p i) ≤ ∑ i ∈ outN T j, p i)
    (heq : ∀ j, 0 < p j → (∑ i ∈ inN T j, p i) = ∑ i ∈ outN T j, p i)
    (j : V) :
    (∑ i ∈ inN T j, p i) ≤ (∑ i ∈ exactSecondN T j, p i) ∧
    (∑ i ∈ inN T j, p i) ≤ (∑ i ∈ exactSecondN (revAdj T) j, p i) ∧
    2 * (∑ i ∈ inN T j, p i) ≤ (∑ i ∈ outBall T 2 j, p i) ∧
    ∀ c : ℝ, 1 ≤ c →
      (c + 1) * (∑ i ∈ inN T j, p i) ≤
        (∑ i ∈ exactSecondN T j, p i) + (∑ i ∈ exactSecondN (revAdj T) j, p i) +
          (c - 1) * (∑ i ∈ outN T j, p i) := by
  classical
  have hbal_mul : ∀ v : V,
      p v * (∑ u ∈ outN T v, p u) = p v * (∑ u ∈ inN T v, p u) := by
    intro v
    rcases eq_or_lt_of_le (hp v) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [heq v hpos]
  have hcancel : ∀ (S : Finset V),
      (∑ x ∈ S, ∑ y ∈ S, if T x y then p x * p y else 0) =
        ∑ x ∈ S, ∑ y ∈ S, if T y x then p x * p y else 0 := by
    intro S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      split_ifs <;> ring
  have hsull1 : (∑ i ∈ inN T j, p i) ≤ ∑ i ∈ exactSecondN T j, p i := by
    let Y := inN T j
    let Y1 := Y ∩ exactSecondN T j
    let Y0 := Y \ exactSecondN T j
    have hY_split : (∑ i ∈ Y, p i) = (∑ i ∈ Y1, p i) + ∑ i ∈ Y0, p i := by
      have hdisj : Disjoint Y1 Y0 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hun : Y1 ∪ Y0 = Y := by
        ext x; simp only [Y1, Y0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hun]
    have hY1_le : (∑ i ∈ Y1, p i) ≤ ∑ i ∈ exactSecondN T j, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun x _ _ => hp x)
    rcases eq_or_lt_of_le (Finset.sum_nonneg (s := Y0) (fun x _ => hp x)) with h0 | hpos
    · rw [hY_split, ← h0, add_zero]; exact hY1_le
    · have hsum_eq : (∑ y ∈ Y0, p y * ∑ u ∈ outN T y, p u) =
          ∑ y ∈ Y0, p y * ∑ u ∈ inN T y, p u :=
        Finset.sum_congr rfl fun y _ => hbal_mul y
      have hout_lb : ∀ y ∈ Y0,
          (∑ u ∈ outN T y, p u) ≥ (∑ z ∈ Y0, if T y z then p z else 0) +
            (p j + ∑ x ∈ outN T j, p x) := by
        intro y hy
        have hy_in : T y j := mem_inN.mp (Finset.mem_sdiff.mp hy).1
        have hy_not2 : y ∉ exactSecondN T j := (Finset.mem_sdiff.mp hy).2
        have hY0_sub : Y0.filter (T y) ⊆ outN T y := fun z hz =>
          mem_outN.mpr (Finset.mem_filter.mp hz).2
        have hj_mem : j ∈ outN T y := mem_outN.mpr hy_in
        have hX_sub : outN T j ⊆ outN T y := by
          intro x hx
          have hjx : T j x := mem_outN.mp hx
          have hxy : x ≠ y := by
            rintro rfl; exact hori.asymmetric hjx hy_in
          rcases htourn y x hxy.symm with hyx | hxy'
          · exact mem_outN.mpr hyx
          · exfalso; apply hy_not2
            refine mem_exactSecondN.mpr ⟨?_, ?_, x, hjx, hxy'⟩
            · rintro rfl; exact hori.loopless y hy_in
            · intro hjy; exact hori.asymmetric hy_in hjy
        have hd1 : Disjoint (Y0.filter (T y)) (insert j (outN T j)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hz_in : T z j := mem_inN.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).1
          rcases Finset.mem_insert.mp hz2 with rfl | hzx
          · exact hori.loopless z hz_in
          · exact hori.asymmetric hz_in (mem_outN.mp hzx)
        have hj_notX : j ∉ outN T j := fun h => hori.loopless j (mem_outN.mp h)
        have hun_sub : Y0.filter (T y) ∪ insert j (outN T j) ⊆ outN T y :=
          Finset.union_subset hY0_sub (Finset.insert_subset_iff.mpr ⟨hj_mem, hX_sub⟩)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hun_sub (fun u _ _ => hp u)
        rw [Finset.sum_union hd1, Finset.sum_insert hj_notX, Finset.sum_filter] at hle
        exact hle
      have hin_ub : ∀ y ∈ Y0,
          (∑ u ∈ inN T y, p u) ≤ (∑ z ∈ Y0, if T z y then p z else 0) + ∑ u ∈ Y1, p u := by
        intro y hy
        have hy_in : T y j := mem_inN.mp (Finset.mem_sdiff.mp hy).1
        have hy_not2 : y ∉ exactSecondN T j := (Finset.mem_sdiff.mp hy).2
        have hsub : inN T y ⊆ Y0.filter (fun z => T z y) ∪ Y1 := by
          intro u hu
          have huy : T u y := mem_inN.mp hu
          by_cases huY0 : u ∈ Y0
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨huY0, huy⟩))
          · have huj : u ≠ j := by rintro rfl; exact hori.asymmetric huy hy_in
            have huY : u ∈ Y := by
              rcases htourn u j huj with h1 | h2
              · exact mem_inN.mpr h1
              · exfalso; apply hy_not2
                refine mem_exactSecondN.mpr ⟨?_, ?_, u, h2, huy⟩
                · rintro rfl; exact hori.loopless y hy_in
                · intro hjy; exact hori.asymmetric hy_in hjy
            refine Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨huY, ?_⟩))
            by_contra hu_not2
            exact huY0 (Finset.mem_sdiff.mpr ⟨huY, hu_not2⟩)
        have hdisj : Disjoint (Y0.filter (fun z => T z y)) Y1 := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_inter.mp h2).2
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hp u)
        rw [Finset.sum_union hdisj, Finset.sum_filter] at hle
        exact hle
      have hLHS : (∑ y ∈ Y0, ∑ z ∈ Y0, if T y z then p y * p z else 0) +
          (∑ y ∈ Y0, p y) * (p j + ∑ x ∈ outN T j, p x) ≤
            ∑ y ∈ Y0, p y * ∑ u ∈ outN T y, p u := by
        calc (∑ y ∈ Y0, ∑ z ∈ Y0, if T y z then p y * p z else 0) +
              (∑ y ∈ Y0, p y) * (p j + ∑ x ∈ outN T j, p x)
            = ∑ y ∈ Y0, p y * ((∑ z ∈ Y0, if T y z then p z else 0) +
                (p j + ∑ x ∈ outN T j, p x)) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              symm; rw [mul_add, Finset.mul_sum]; simp [mul_ite]
          _ ≤ ∑ y ∈ Y0, p y * ∑ u ∈ outN T y, p u :=
              Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hout_lb y hy) (hp y)
      have hRHS : (∑ y ∈ Y0, p y * ∑ u ∈ inN T y, p u) ≤
          (∑ y ∈ Y0, ∑ z ∈ Y0, if T z y then p y * p z else 0) +
          (∑ y ∈ Y0, p y) * (∑ u ∈ Y1, p u) := by
        calc (∑ y ∈ Y0, p y * ∑ u ∈ inN T y, p u)
            ≤ ∑ y ∈ Y0, p y * ((∑ z ∈ Y0, if T z y then p z else 0) + ∑ u ∈ Y1, p u) :=
              Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hin_ub y hy) (hp y)
          _ = (∑ y ∈ Y0, ∑ z ∈ Y0, if T z y then p y * p z else 0) +
              (∑ y ∈ Y0, p y) * (∑ u ∈ Y1, p u) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [mul_add, Finset.mul_sum]; simp [mul_ite]
      have hmid : (∑ y ∈ Y0, p y) * (p j + ∑ x ∈ outN T j, p x) ≤
          (∑ y ∈ Y0, p y) * (∑ u ∈ Y1, p u) := by
        have hc := hcancel Y0
        linarith
      have hdiv := le_of_mul_le_mul_left hmid hpos
      have hf := hfish j
      have hpj := hp j
      linarith
  have hsnc : (∑ i ∈ inN T j, p i) ≤ ∑ i ∈ exactSecondN (revAdj T) j, p i := by
    let X := outN T j
    let X1 := X ∩ exactSecondN (revAdj T) j
    let X0 := X \ exactSecondN (revAdj T) j
    have hX_split : (∑ i ∈ X, p i) = (∑ i ∈ X1, p i) + ∑ i ∈ X0, p i := by
      have hdisj : Disjoint X1 X0 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hun : X1 ∪ X0 = X := by
        ext x; simp only [X1, X0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hun]
    have hX1_le : (∑ i ∈ X1, p i) ≤ ∑ i ∈ exactSecondN (revAdj T) j, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun x _ _ => hp x)
    rcases eq_or_lt_of_le (Finset.sum_nonneg (s := X0) (fun x _ => hp x)) with h0 | hpos
    · have hf := hfish j
      rw [hX_split, ← h0, add_zero] at hf
      exact hf.trans hX1_le
    · have hsum_eq : (∑ x ∈ X0, p x * ∑ u ∈ inN T x, p u) =
          ∑ x ∈ X0, p x * ∑ u ∈ outN T x, p u :=
        Finset.sum_congr rfl fun x _ => (hbal_mul x).symm
      have hin_lb : ∀ x ∈ X0,
          (∑ u ∈ inN T x, p u) ≥ (∑ z ∈ X0, if T z x then p z else 0) +
            (p j + ∑ y ∈ inN T j, p y) := by
        intro x hx
        have hjx : T j x := mem_outN.mp (Finset.mem_sdiff.mp hx).1
        have hx_not2 : x ∉ exactSecondN (revAdj T) j := (Finset.mem_sdiff.mp hx).2
        have hX0_sub : X0.filter (fun z => T z x) ⊆ inN T x := fun z hz =>
          mem_inN.mpr (Finset.mem_filter.mp hz).2
        have hj_mem : j ∈ inN T x := mem_inN.mpr hjx
        have hY_sub : inN T j ⊆ inN T x := by
          intro y hy
          have hyj : T y j := mem_inN.mp hy
          have hyx : y ≠ x := by rintro rfl; exact hori.asymmetric hjx hyj
          rcases htourn y x hyx with h1 | h2
          · exact mem_inN.mpr h1
          · exfalso; apply hx_not2
            refine mem_exactSecondN.mpr ⟨?_, ?_, y, hyj, h2⟩
            · rintro rfl; exact hori.loopless x hjx
            · intro hxj; exact hori.asymmetric hjx hxj
        have hd1 : Disjoint (X0.filter (fun z => T z x)) (insert j (inN T j)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hjz : T j z := mem_outN.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).1
          rcases Finset.mem_insert.mp hz2 with rfl | hzy
          · exact hori.loopless z hjz
          · exact hori.asymmetric hjz (mem_inN.mp hzy)
        have hj_notY : j ∉ inN T j := fun h => hori.loopless j (mem_inN.mp h)
        have hun_sub : X0.filter (fun z => T z x) ∪ insert j (inN T j) ⊆ inN T x :=
          Finset.union_subset hX0_sub (Finset.insert_subset_iff.mpr ⟨hj_mem, hY_sub⟩)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hun_sub (fun u _ _ => hp u)
        rw [Finset.sum_union hd1, Finset.sum_insert hj_notY, Finset.sum_filter] at hle
        exact hle
      have hout_ub : ∀ x ∈ X0,
          (∑ u ∈ outN T x, p u) ≤ (∑ z ∈ X0, if T x z then p z else 0) + ∑ u ∈ X1, p u := by
        intro x hx
        have hjx : T j x := mem_outN.mp (Finset.mem_sdiff.mp hx).1
        have hx_not2 : x ∉ exactSecondN (revAdj T) j := (Finset.mem_sdiff.mp hx).2
        have hsub : outN T x ⊆ X0.filter (T x) ∪ X1 := by
          intro u hu
          have hxu : T x u := mem_outN.mp hu
          by_cases huX0 : u ∈ X0
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨huX0, hxu⟩))
          · have hju : j ≠ u := by rintro rfl; exact hori.asymmetric hjx hxu
            have huX : u ∈ X := by
              rcases htourn j u hju with h1 | h2
              · exact mem_outN.mpr h1
              · exfalso; apply hx_not2
                refine mem_exactSecondN.mpr ⟨?_, ?_, u, h2, hxu⟩
                · rintro rfl; exact hori.loopless x hjx
                · intro hxj; exact hori.asymmetric hjx hxj
            refine Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨huX, ?_⟩))
            by_contra hu_not2
            exact huX0 (Finset.mem_sdiff.mpr ⟨huX, hu_not2⟩)
        have hdisj : Disjoint (X0.filter (T x)) X1 := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_inter.mp h2).2
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hp u)
        rw [Finset.sum_union hdisj, Finset.sum_filter] at hle
        exact hle
      have hLHS : (∑ x ∈ X0, ∑ z ∈ X0, if T z x then p x * p z else 0) +
          (∑ x ∈ X0, p x) * (p j + ∑ y ∈ inN T j, p y) ≤
            ∑ x ∈ X0, p x * ∑ u ∈ inN T x, p u := by
        calc (∑ x ∈ X0, ∑ z ∈ X0, if T z x then p x * p z else 0) +
              (∑ x ∈ X0, p x) * (p j + ∑ y ∈ inN T j, p y)
            = ∑ x ∈ X0, p x * ((∑ z ∈ X0, if T z x then p z else 0) +
                (p j + ∑ y ∈ inN T j, p y)) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              symm; rw [mul_add, Finset.mul_sum]; simp [mul_ite]
          _ ≤ ∑ x ∈ X0, p x * ∑ u ∈ inN T x, p u :=
              Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hin_lb x hx) (hp x)
      have hRHS : (∑ x ∈ X0, p x * ∑ u ∈ outN T x, p u) ≤
          (∑ x ∈ X0, ∑ z ∈ X0, if T x z then p x * p z else 0) +
          (∑ x ∈ X0, p x) * (∑ u ∈ X1, p u) := by
        calc (∑ x ∈ X0, p x * ∑ u ∈ outN T x, p u)
            ≤ ∑ x ∈ X0, p x * ((∑ z ∈ X0, if T x z then p z else 0) + ∑ u ∈ X1, p u) :=
              Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hout_ub x hx) (hp x)
          _ = (∑ x ∈ X0, ∑ z ∈ X0, if T x z then p x * p z else 0) +
              (∑ x ∈ X0, p x) * (∑ u ∈ X1, p u) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_add, Finset.mul_sum]; simp [mul_ite]
      have hmid : (∑ x ∈ X0, p x) * (p j + ∑ y ∈ inN T j, p y) ≤
          (∑ x ∈ X0, p x) * (∑ u ∈ X1, p u) := by
        have hc := hcancel X0
        linarith
      have hdiv := le_of_mul_le_mul_left hmid hpos
      have hpj := hp j
      linarith
  have hsull2 : 2 * (∑ i ∈ inN T j, p i) ≤ ∑ i ∈ outBall T 2 j, p i := by
    have hdisj : Disjoint (outN T j) (exactSecondN T j) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (mem_exactSecondN.mp hu2).2.1 (mem_outN.mp hu1)
    have hsub : outN T j ∪ exactSecondN T j ⊆ outBall T 2 j := by
      intro u hu
      rcases Finset.mem_union.mp hu with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by decide, by decide, ⟨u, mem_outN.mp h, rfl⟩⟩
      · obtain ⟨_, _, w, hjw, hwu⟩ := mem_exactSecondN.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 2, by decide, by decide, ⟨w, hjw, u, hwu, rfl⟩⟩
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hp u)
    rw [Finset.sum_union hdisj] at hsum_le
    have hf := hfish j
    linarith
  refine ⟨hsull1, hsnc, hsull2, ?_⟩
  intro c hc
  have hcm1 : 0 ≤ c - 1 := by linarith
  have hf := mul_le_mul_of_nonneg_left (hfish j) hcm1
  linarith

/-! ### Part 13: Prime Cayley Hall Matching & All-`q` CH, Degree-Imbalance Proofs of
    Sullivan-2 / `CH(3)` without Transitive Triangles, Weak-Order Tournament `Mquad`,
    and Support Monotonicity -/

section Part13

open scoped Pointwise

/-- **Prime-Order Abelian Cayley Hall Matching Theorem:**
    For every prime `p`, every asymmetric subset `S ⊆ ZMod p` (`0 ∉ S` and `S ∩ (-S) = ∅`),
    and every `T ⊆ S`, `|T| ≤ |(T + S) \ S|`.
    In particular (`T = S`), every prime-order Cayley oriented graph satisfies both
    Seymour's Second Neighborhood Conjecture and Conjecture E. -/
theorem abelian_cayley_hall_prime {p : ℕ} (hp : p.Prime)
    (S T : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ S)
    (hasym : ∀ x ∈ S, -x ∉ S) (hTS : T ⊆ S) :
    T.card ≤ ((T + S) \ S).card := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hTe : T = ∅
  · subst hTe; simp
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
  have hS : S.Nonempty := hT.mono hTS
  have h0TS : (0 : ZMod p) ∉ T + S := by
    intro hmem
    obtain ⟨t, ht, s, hs, hts⟩ := Finset.mem_add.mp hmem
    have hseq : s = -t := eq_neg_of_add_eq_zero_right hts
    rw [hseq] at hs
    exact hasym t (hTS ht) hs
  have hlt : (T + S).card < p := by
    have hss : T + S ⊂ (Finset.univ : Finset (ZMod p)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro heq
      exact h0TS (heq ▸ Finset.mem_univ (0 : ZMod p))
    have hc := Finset.card_lt_card hss
    simpa [ZMod.card p] using hc
  by_cases hsub : S ⊆ T + S
  · let T0 : Finset (ZMod p) := insert 0 T
    have h0T : (0 : ZMod p) ∉ T := fun h => h0 (hTS h)
    have hT0_card : T0.card = T.card + 1 := Finset.card_insert_of_notMem h0T
    have hT0_eq : T0 + S = T + S := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hx
        rcases Finset.mem_insert.mp ha with rfl | haT
        · rw [zero_add]; exact hsub hs
        · exact Finset.add_mem_add haT hs
      · exact Finset.add_subset_add_right (Finset.subset_insert 0 T)
    have hcd := ZMod.cauchy_davenport hp (Finset.insert_nonempty (0 : ZMod p) T) hS
    rw [hT0_eq, hT0_card] at hcd
    have hcd' : T.card + 1 + S.card - 1 ≤ (T + S).card := by
      rcases min_le_iff.mp hcd with hp_le | hle
      · omega
      · exact hle
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    omega
  · obtain ⟨s0, hs0S, hs0not⟩ := Finset.not_subset.mp hsub
    have hinter_lt : ((T + S) ∩ S).card < S.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩)
      intro heq
      have : s0 ∈ (T + S) ∩ S := heq.symm ▸ hs0S
      exact hs0not (Finset.mem_inter.mp this).1
    have hcd := ZMod.cauchy_davenport hp hT hS
    have hcd' : T.card + S.card - 1 ≤ (T + S).card := by
      rcases min_le_iff.mp hcd with hp_le | hle
      · omega
      · exact hle
    have hsdiff := Finset.card_sdiff_add_card_inter (T + S) S
    omega

private lemma hasWalk_snoc {V : Type*} {D : V → V → Prop} {l : ℕ} {u v w : V}
    (hw : hasWalk D l u v) (hvw : D v w) :
    hasWalk D (l + 1) u w := by
  induction l generalizing u with
  | zero =>
    subst hw
    exact ⟨w, hvw, rfl⟩
  | succ l ih =>
    obtain ⟨x, hux, hxv⟩ := hw
    exact ⟨x, hux, ih hxv⟩

/-- **Unconditional All-`q` Caccetta–Häggkvist / Behzad–Chartrand–Wall for Prime-Order Cayley Digraphs:**
    For every prime `p`, every `q ≥ 1`, and every `S ⊆ ZMod p` whose Cayley digraph
    `u → v ↔ v - u ∈ S` has no directed cycle of length `1 ≤ l ≤ q`, we have `q * |S| < p`. -/
theorem abelian_cayley_CH_allq_prime {p q : ℕ} (hp : p.Prime) (hq : 1 ≤ q)
    (S : Finset (ZMod p))
    (hfree : IsQFree (fun u v : ZMod p => v - u ∈ S) q) :
    q * S.card < p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hSe : S = ∅
  · subst hSe; simpa using hp.pos
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
  let D : ZMod p → ZMod p → Prop := fun u v => v - u ∈ S
  let S0 : Finset (ZMod p) := insert 0 S
  let A : ℕ → Finset (ZMod p) := Nat.rec S (fun _ prev => prev + S0)
  have hwalk : ∀ (k : ℕ) (x : ZMod p), x ∈ A k →
      ∃ l, 1 ≤ l ∧ l ≤ k + 1 ∧ hasWalk D l 0 x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      refine ⟨1, le_rfl, le_rfl, x, ?_, rfl⟩
      simpa [D, A] using hx
    | succ k ih =>
      intro x hx
      obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨l, hl1, hl2, hwa⟩ := ih a ha
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · exact ⟨l, hl1, by omega, by simpa using hwa⟩
      · refine ⟨l + 1, by omega, by omega, hasWalk_snoc hwa ?_⟩
        simpa [D] using hsS
  have h0A : ∀ k : ℕ, k + 1 ≤ q → (0 : ZMod p) ∉ A k := by
    intro k hk hmem
    obtain ⟨l, hl1, hl2, hwl⟩ := hwalk k 0 hmem
    exact hfree l hl1 (by omega) 0 hwl
  have h0S : (0 : ZMod p) ∉ S := h0A 0 hq
  have hS0_card : S0.card = S.card + 1 := Finset.card_insert_of_notMem h0S
  have hgrow : ∀ k : ℕ, k + 1 ≤ q → (k + 1) * S.card ≤ (A k).card ∧ (A k).Nonempty := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by simp [A], hS⟩
    | succ k ih =>
      intro hk
      obtain ⟨hcard_prev, hne_prev⟩ := ih (by omega)
      have h0next : (0 : ZMod p) ∉ A (k + 1) := h0A (k + 1) hk
      have hlt : (A (k + 1)).card < p := by
        have hss : A (k + 1) ⊂ (Finset.univ : Finset (ZMod p)) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
          intro heq
          exact h0next (heq ▸ Finset.mem_univ (0 : ZMod p))
        have hc := Finset.card_lt_card hss
        simpa [ZMod.card p] using hc
      have hcd := ZMod.cauchy_davenport hp hne_prev (Finset.insert_nonempty (0 : ZMod p) S)
      change min p ((A k).card + S0.card - 1) ≤ (A (k + 1)).card at hcd
      rw [hS0_card] at hcd
      have hcd' : (A k).card + (S.card + 1) - 1 ≤ (A (k + 1)).card := by
        rcases min_le_iff.mp hcd with hp_le | hle
        · omega
        · exact hle
      have hne_next : (A (k + 1)).Nonempty :=
        hne_prev.add (Finset.insert_nonempty (0 : ZMod p) S)
      refine ⟨?_, hne_next⟩
      have hmul : (k + 1 + 1) * S.card = (k + 1) * S.card + S.card := by ring
      omega
  have hfinal := (hgrow (q - 1) (by omega)).1
  have h0last : (0 : ZMod p) ∉ A (q - 1) := h0A (q - 1) (by omega)
  have hlt : (A (q - 1)).card < p := by
    have hss : A (q - 1) ⊂ (Finset.univ : Finset (ZMod p)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro heq
      exact h0last (heq ▸ Finset.mem_univ (0 : ZMod p))
    have hc := Finset.card_lt_card hss
    simpa [ZMod.card p] using hc
  have hqeq : q - 1 + 1 = q := by omega
  rw [hqeq] at hfinal
  omega

end Part13

private lemma inN_subset_exactSecondN_revAdj_of_no_trans {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z) {u v : V} (huv : D u v) :
    inN D u ⊆ exactSecondN (revAdj D) v := by
  intro x hx
  have hxu : D x u := mem_inN.mp hx
  refine mem_exactSecondN.mpr ⟨?_, ?_, u, huv, hxu⟩
  · rintro rfl
    exact hf 2 (by decide) (by decide) u ⟨x, huv, u, hxu, rfl⟩
  · exact ht x u v hxu huv

private lemma sum_inN_card_eq_sum_outN_card {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] :
    (∑ v : V, (inN D v).card) = ∑ u : V, (outN D u).card := by
  have h1 : ∀ v : V, (inN D v).card = ∑ u : V, if D u v then 1 else 0 := fun v => by
    simp [inN]
  have h2 : ∀ u : V, (outN D u).card = ∑ v : V, if D u v then 1 else 0 := fun u => by
    simp [outN]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- **Exact Quadratic Degree-Imbalance Inequality (`β = 1`) for Sullivan-2 without Transitive Triangles:**
    On every `r`-out-regular oriented graph `D` with no transitive triangles,
    `∑ v, (d⁻(v) - r)² ≤ ∑ v, d⁻(v) * (|N^{--}(v)| + d⁻(v) - 2r)`. -/
theorem sullivan2_beta1_outRegular_no_transitive_triangle {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    {r : ℕ} (hreg : ∀ u : V, (outN D u).card = r) :
    (∑ v : V, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2) ≤
      ∑ v : V, ((inN D v).card : ℝ) *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) := by
  have hstep : ∀ v : V,
      (∑ u ∈ inN D v, ((inN D u).card : ℝ)) ≤
        ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ) := by
    intro v
    calc (∑ u ∈ inN D v, ((inN D u).card : ℝ))
        ≤ ∑ _u ∈ inN D v, ((exactSecondN (revAdj D) v).card : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact Nat.cast_le.mpr (Finset.card_le_card
            (inN_subset_exactSecondN_revAdj_of_no_trans D hf ht (mem_inN.mp hu)))
      _ = ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ) := by
          simp
  have hsum_step : (∑ v : V, ∑ u ∈ inN D v, ((inN D u).card : ℝ)) ≤
      ∑ v : V, ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ) :=
    Finset.sum_le_sum fun v _ => hstep v
  have hswap : (∑ v : V, ∑ u ∈ inN D v, ((inN D u).card : ℝ)) =
      (r : ℝ) * ∑ u : V, ((inN D u).card : ℝ) := by
    have h1 : (∑ v : V, ∑ u ∈ inN D v, ((inN D u).card : ℝ)) =
        ∑ u : V, ∑ v : V, if D u v then ((inN D u).card : ℝ) else 0 := by
      simp_rw [inN, Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    change (∑ _v ∈ outN D u, ((inN D u).card : ℝ)) = (r : ℝ) * ((inN D u).card : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul, hreg u]
  have htot : (∑ v : V, ((inN D v).card : ℝ)) = (Fintype.card V : ℝ) * (r : ℝ) := by
    have hnat : (∑ v : V, (inN D v).card) = Fintype.card V * r := by
      rw [sum_inN_card_eq_sum_outN_card]
      simp_rw [hreg]
      simp
    exact_mod_cast hnat
  have hlhs : (∑ v : V, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2) =
      (∑ v : V, ((inN D v).card : ℝ) ^ 2) - 2 * (r : ℝ) * (∑ v : V, ((inN D v).card : ℝ)) +
        (Fintype.card V : ℝ) * (r : ℝ) ^ 2 := by
    have hterm : ∀ v : V, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2 =
        ((inN D v).card : ℝ) ^ 2 - 2 * (r : ℝ) * ((inN D v).card : ℝ) + (r : ℝ) ^ 2 :=
      fun v => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have hrhs : (∑ v : V, ((inN D v).card : ℝ) *
      (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ))) =
      (∑ v : V, ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ)) +
      (∑ v : V, ((inN D v).card : ℝ) ^ 2) -
      2 * (r : ℝ) * (∑ v : V, ((inN D v).card : ℝ)) := by
    have hterm : ∀ v : V, ((inN D v).card : ℝ) *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) =
        ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ) +
          ((inN D v).card : ℝ) ^ 2 - 2 * (r : ℝ) * ((inN D v).card : ℝ) :=
      fun v => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlhs, hrhs]
  rw [hswap] at hsum_step
  have hrr : (r : ℝ) * (∑ v : V, ((inN D v).card : ℝ)) = (Fintype.card V : ℝ) * (r : ℝ) ^ 2 := by
    rw [htot]; ring
  linarith

/-- **Exact Cubic Degree-Imbalance Identity (`β = 2`) for Sullivan-2 without Transitive Triangles:**
    On every `r`-out-regular oriented graph `D` with no transitive triangles, letting `δ(v) = d⁻(v) - r`,
    `(1/2) ∑_{u→v} (δ(u) + δ(v))² + (1/2) ∑ v, (r + d⁻(v)) δ(v)² ≤ ∑ v, d⁻(v)² (|N^{--}(v)| + d⁻(v) - 2r)`. -/
theorem sullivan2_beta2_outRegular_no_transitive_triangle {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    {r : ℕ} (hreg : ∀ u : V, (outN D u).card = r) :
    (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ outN D u,
        ((((inN D u).card : ℝ) - (r : ℝ)) + (((inN D v).card : ℝ) - (r : ℝ))) ^ 2) +
    (1 / 2 : ℝ) * (∑ v : V, ((r : ℝ) + ((inN D v).card : ℝ)) *
        (((inN D v).card : ℝ) - (r : ℝ)) ^ 2) ≤
      ∑ v : V, ((inN D v).card : ℝ) ^ 2 *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) := by
  let d : V → ℝ := fun v => ((inN D v).card : ℝ)
  let δ : V → ℝ := fun v => d v - (r : ℝ)
  have hd_eq : ∀ v : V, d v = (r : ℝ) + δ v := fun v => by dsimp [δ]; ring
  have hsum_δ : (∑ v : V, δ v) = 0 := by
    have htot : (∑ v : V, d v) = (Fintype.card V : ℝ) * (r : ℝ) := by
      have hnat : (∑ v : V, (inN D v).card) = Fintype.card V * r := by
        rw [sum_inN_card_eq_sum_outN_card]
        simp_rw [hreg]; simp
      dsimp only [d]
      exact_mod_cast hnat
    dsimp [δ]
    rw [Finset.sum_sub_distrib, htot]
    simp
  have hstep : ∀ v : V,
      (∑ u ∈ inN D v, d v * d u) ≤
        (d v) ^ 2 * ((exactSecondN (revAdj D) v).card : ℝ) := by
    intro v
    calc (∑ u ∈ inN D v, d v * d u)
        = d v * (∑ u ∈ inN D v, d u) := by rw [Finset.mul_sum]
      _ ≤ d v * (d v * ((exactSecondN (revAdj D) v).card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc (∑ u ∈ inN D v, d u)
              ≤ ∑ _u ∈ inN D v, ((exactSecondN (revAdj D) v).card : ℝ) := by
                refine Finset.sum_le_sum fun u hu => ?_
                exact Nat.cast_le.mpr (Finset.card_le_card
                  (inN_subset_exactSecondN_revAdj_of_no_trans D hf ht (mem_inN.mp hu)))
            _ = d v * ((exactSecondN (revAdj D) v).card : ℝ) := by simp [d]
      _ = (d v) ^ 2 * ((exactSecondN (revAdj D) v).card : ℝ) := by ring
  have hsum_edge : (∑ v : V, ∑ u ∈ inN D v, d v * d u) =
      ∑ u : V, ∑ v ∈ outN D u, d u * d v := by
    simp only [inN, outN, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hsum_step : (∑ u : V, ∑ v ∈ outN D u, d u * d v) ≤
      ∑ v : V, (d v) ^ 2 * ((exactSecondN (revAdj D) v).card : ℝ) := by
    rw [← hsum_edge]
    exact Finset.sum_le_sum fun v _ => hstep v
  have hedge_f : ∀ f : V → ℝ, (∑ u : V, ∑ _v ∈ outN D u, f u) = (r : ℝ) * ∑ u : V, f u := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hreg u]
  have hedge_g : ∀ g : V → ℝ, (∑ u : V, ∑ v ∈ outN D u, g v) = ∑ v : V, d v * g v := by
    intro g
    trans (∑ v : V, ∑ _u ∈ inN D v, g v)
    · simp only [outN, inN, Finset.sum_filter]
      exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
  have hsq_edge : (∑ u : V, ∑ v ∈ outN D u, (δ u + δ v) ^ 2) =
      (∑ v : V, ((r : ℝ) + d v) * (δ v) ^ 2) + 2 * (∑ u : V, ∑ v ∈ outN D u, δ u * δ v) := by
    have hterm : ∀ u v : V, (δ u + δ v) ^ 2 = (δ u) ^ 2 + (δ v) ^ 2 + 2 * (δ u * δ v) :=
      fun u v => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hedge_f (fun u => (δ u) ^ 2), hedge_g (fun v => (δ v) ^ 2), Finset.mul_sum,
        ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  have hdu_dv : (∑ u : V, ∑ v ∈ outN D u, d u * d v) =
      (Fintype.card V : ℝ) * (r : ℝ) ^ 3 + (r : ℝ) * (∑ v : V, (δ v) ^ 2) +
        (∑ u : V, ∑ v ∈ outN D u, δ u * δ v) := by
    have hterm : ∀ u v : V, d u * d v = (r : ℝ) ^ 2 + (r : ℝ) * δ u + (r : ℝ) * δ v + δ u * δ v := by
      intro u v; rw [hd_eq u, hd_eq v]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ u : V, ∑ _v ∈ outN D u, (r : ℝ) ^ 2) = (Fintype.card V : ℝ) * (r : ℝ) ^ 3 := by
      rw [hedge_f (fun _ => (r : ℝ) ^ 2)]; simp; ring
    have h2 : (∑ u : V, ∑ _v ∈ outN D u, (r : ℝ) * δ u) = 0 := by
      rw [hedge_f (fun u => (r : ℝ) * δ u), ← Finset.mul_sum, hsum_δ, mul_zero, mul_zero]
    have h3 : (∑ u : V, ∑ v ∈ outN D u, (r : ℝ) * δ v) = (r : ℝ) * (∑ v : V, (δ v) ^ 2) := by
      rw [hedge_g (fun v => (r : ℝ) * δ v)]
      have hterm2 : ∀ v : V, d v * ((r : ℝ) * δ v) = (r : ℝ) ^ 2 * δ v + (r : ℝ) * (δ v) ^ 2 := by
        intro v; rw [hd_eq v]; ring
      simp_rw [hterm2, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_δ, mul_zero, zero_add]
    rw [h1, h2, h3]; ring
  have hcube : (∑ v : V, (d v) ^ 2 * (d v - 2 * (r : ℝ))) =
      -(Fintype.card V : ℝ) * (r : ℝ) ^ 3 + (r : ℝ) * (∑ v : V, (δ v) ^ 2) +
        (∑ v : V, (δ v) ^ 3) := by
    have hterm : ∀ v : V, (d v) ^ 2 * (d v - 2 * (r : ℝ)) =
        -(r : ℝ) ^ 3 - (r : ℝ) ^ 2 * δ v + (r : ℝ) * (δ v) ^ 2 + (δ v) ^ 3 := by
      intro v; rw [hd_eq v]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_δ]
    simp
  have hcomb : (∑ v : V, ((r : ℝ) + d v) * (δ v) ^ 2) =
      2 * (r : ℝ) * (∑ v : V, (δ v) ^ 2) + (∑ v : V, (δ v) ^ 3) := by
    have hterm : ∀ v : V, ((r : ℝ) + d v) * (δ v) ^ 2 =
        2 * (r : ℝ) * (δ v) ^ 2 + (δ v) ^ 3 := by
      intro v; rw [hd_eq v]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_split : (∑ v : V, (d v) ^ 2 *
      (((exactSecondN (revAdj D) v).card : ℝ) + d v - 2 * (r : ℝ))) =
      (∑ v : V, (d v) ^ 2 * ((exactSecondN (revAdj D) v).card : ℝ)) +
      (∑ v : V, (d v) ^ 2 * (d v - 2 * (r : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  change (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ outN D u, (δ u + δ v) ^ 2) +
      (1 / 2 : ℝ) * (∑ v : V, ((r : ℝ) + d v) * (δ v) ^ 2) ≤
      ∑ v : V, (d v) ^ 2 * (((exactSecondN (revAdj D) v).card : ℝ) + d v - 2 * (r : ℝ))
  rw [hrhs_split, hsq_edge, hcube]
  linarith

/-- **Unconditional Sullivan-2 and Literal `CH(3)` for Every `r`-Out-Regular Digraph without
    Transitive Triangles (in particular, Every Bipartite / Undirected-Triangle-Free Digraph):** -/
theorem ch3_outRegular_no_transitive_triangle {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 3)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (hreg : ∀ u : Fin n, (outN D u).card = r) :
    (∃ v : Fin n, 2 * r ≤ (outBall (revAdj D) 2 v).card) ∧ 3 * r < n := by
  classical
  have hfree2 : IsQFree D 2 := fun k hk1 hk2 => hfree k hk1 (by omega)
  have hineq := sullivan2_beta1_outRegular_no_transitive_triangle D hfree2 ht hreg
  have hnonneg : 0 ≤ ∑ v : Fin n, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have hsum_ge : (0 : ℝ) ≤ ∑ v : Fin n, ((inN D v).card : ℝ) *
      (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) :=
    hnonneg.trans hineq
  have hex_v : ∃ v : Fin n, 2 * r ≤ (exactSecondN (revAdj D) v).card + (inN D v).card := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ v : Fin n,
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) < 0 := by
      intro v
      have hv := hall v
      have hcast : (((exactSecondN (revAdj D) v).card + (inN D v).card : ℕ) : ℝ) <
          ((2 * r : ℕ) : ℝ) := Nat.cast_lt.mpr hv
      push_cast at hcast
      linarith
    have hsum_pos : (0 : ℕ) < ∑ v : Fin n, (inN D v).card := by
      rw [sum_inN_card_eq_sum_outN_card]
      simp_rw [hreg]
      simp [Nat.mul_pos hn hr]
    obtain ⟨v0, _, hv0_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    have hsum_lt : (∑ v : Fin n, ((inN D v).card : ℝ) *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ))) < 0 := by
      refine (Finset.sum_lt_sum (s := Finset.univ)
          (f := fun v => ((inN D v).card : ℝ) *
            (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)))
          (g := fun _ => (0 : ℝ))
          (fun v _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hlt_all v).le)
          ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0_pos)) (hlt_all v0)⟩).trans_eq (by simp)
    linarith
  obtain ⟨v, hv⟩ := hex_v
  have hin_eq : (outN (revAdj D) v).card = (inN D v).card := by congr 1
  have hb2 := outN_card_add_exactSecondN_le_outBall2 (revAdj D) v
  rw [hin_eq] at hb2
  have hsull : 2 * r ≤ (outBall (revAdj D) 2 v).card := by omega
  refine ⟨⟨v, hsull⟩, ?_⟩
  have h1out : outN D v ⊆ outBall D 1 v := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, le_rfl, ⟨u, mem_outN.mp hu, rfl⟩⟩
  have hfree12 : IsQFree D (1 + 2) := hfree
  have hdisj := disjoint_outBall_revOutBall (a := 1) (b := 2) hfree12 v
  have hsub : outBall D 1 v ∪ outBall (revAdj D) 2 v ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hu with h | h
    · exact not_mem_outBall_self (by decide : 1 ≤ 3) hfree u h
    · exact not_mem_outBall_self (by decide : 2 ≤ 3) (isQFree_revAdj hfree) u h
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hc
  have h1c := Finset.card_le_card h1out
  rw [hreg v] at h1c
  omega

/-- **Master Conjecture Q (`mquad ≥ 0`) on Every Weak-Order Tournament:**
    For every finite tournament `T` partitioned into a transitive ordering of nonempty
    3-cycle-covered strong components `comp : V → Fin m`, and every nonnegative weight `w ≥ 0`,
    `0 ≤ mquad T w` via Cauchy–Schwarz + skew-symmetry reduction to `Mquad_transitive_tournament`. -/
theorem Mquad_weak_order_tournament {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (T : V → V → Prop) [DecidableRel T]
    (hori : OAI.SeymourSecondNeighborhood.IsOriented T)
    (htourn : ∀ u v : V, u ≠ v → T u v ∨ T v u)
    (comp : V → Fin m) (hsurj : Function.Surjective comp)
    (hord : ∀ u v : V, comp u < comp v → T u v)
    (htri : ∀ u v : V, comp u = comp v → T u v → ∃ z : V, T v z ∧ T z u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    0 ≤ mquad T w := by
  classical
  let C : Fin m → Finset V := fun a => Finset.univ.filter (fun v => comp v = a)
  let W : Fin m → ℝ := fun a => ∑ v ∈ C a, w v
  have hW_nonneg : ∀ a, 0 ≤ W a := fun a => Finset.sum_nonneg fun v _ => hw v
  have hcomp_le_of_T : ∀ {u v : V}, T u v → comp u ≤ comp v := by
    intro u v huv
    by_contra hlt
    exact hori.asymmetric huv (hord v u (lt_of_not_ge hlt))
  -- Step 1: exact cross-block reduction of `2 wᵀ(N₂ - A) w`.
  have hpair : ∀ u v : V,
      ((if v ∈ exactSecondN T u then (1 : ℝ) else 0) +
       (if u ∈ exactSecondN T v then (1 : ℝ) else 0) -
       (if T u v then (1 : ℝ) else 0) -
       (if T v u then (1 : ℝ) else 0)) =
      if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0 := by
    intro u v
    rcases lt_trichotomy (comp u) (comp v) with hlt | heq | hgt
    · have huv : T u v := hord u v hlt
      have hvu : ¬ T v u := fun h => hori.asymmetric huv h
      have hnot1 : v ∉ exactSecondN T u := fun h => (mem_exactSecondN.mp h).2.1 huv
      have hnot2 : u ∉ exactSecondN T v := by
        intro h
        obtain ⟨_, _, z, hvz, hzu⟩ := mem_exactSecondN.mp h
        have h1 := hcomp_le_of_T hvz
        have h2 := hcomp_le_of_T hzu
        exact absurd (lt_of_lt_of_le hlt h1) (not_lt.mpr h2)
      simp only [hlt, huv, hvu, hnot1, hnot2, ↓reduceIte]; ring
    · have h1 : ¬ comp u < comp v := by rw [heq]; exact lt_irrefl _
      have h2 : ¬ comp v < comp u := by rw [heq]; exact lt_irrefl _
      by_cases huv_eq : u = v
      · subst huv_eq
        have hnoT : ¬ T u u := hori.loopless u
        have hnoN2 : u ∉ exactSecondN T u := fun h => (mem_exactSecondN.mp h).1 rfl
        simp only [h1, hnoT, hnoN2, ↓reduceIte]; ring
      · rcases htourn u v huv_eq with huv | hvu
        · have hnotvu : ¬ T v u := fun h => hori.asymmetric huv h
          have hnot1 : v ∉ exactSecondN T u := fun h => (mem_exactSecondN.mp h).2.1 huv
          obtain ⟨z, hvz, hzu⟩ := htri u v heq huv
          have hmem2 : u ∈ exactSecondN T v := mem_exactSecondN.mpr ⟨huv_eq, hnotvu, z, hvz, hzu⟩
          simp only [h1, h2, huv, hnotvu, hnot1, hmem2, ↓reduceIte]; ring
        · have hnotuv : ¬ T u v := fun h => hori.asymmetric hvu h
          have hnot2 : u ∉ exactSecondN T v := fun h => (mem_exactSecondN.mp h).2.1 hvu
          obtain ⟨z, huz, hzv⟩ := htri v u heq.symm hvu
          have hmem1 : v ∈ exactSecondN T u :=
            mem_exactSecondN.mpr ⟨Ne.symm huv_eq, hnotuv, z, huz, hzv⟩
          simp only [h1, h2, hvu, hnotuv, hnot2, hmem1, ↓reduceIte]; ring
    · have hvu : T v u := hord v u hgt
      have huv : ¬ T u v := fun h => hori.asymmetric hvu h
      have hnot2 : u ∉ exactSecondN T v := fun h => (mem_exactSecondN.mp h).2.1 hvu
      have hnot1 : v ∉ exactSecondN T u := by
        intro h
        obtain ⟨_, _, z, huz, hzv⟩ := mem_exactSecondN.mp h
        have h1 := hcomp_le_of_T huz
        have h2 := hcomp_le_of_T hzv
        exact absurd (lt_of_lt_of_le hgt h1) (not_lt.mpr h2)
      have hnotlt : ¬ comp u < comp v := not_lt.mpr hgt.le
      simp only [hnotlt, hgt, hvu, huv, hnot1, hnot2, ↓reduceIte]; ring
  have hlin_part :
      2 * (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) -
      2 * (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
      -(2 * ∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) := by
    have hN2_sym : 2 * (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) =
        ∑ u : V, ∑ v : V,
          ((if v ∈ exactSecondN T u then (1 : ℝ) else 0) +
           (if u ∈ exactSecondN T v then (1 : ℝ) else 0)) * (w u * w v) := by
      have h1 : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) =
          ∑ u : V, ∑ v : V, (if v ∈ exactSecondN T u then (1 : ℝ) else 0) * (w u * w v) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hf : (∑ v ∈ exactSecondN T u, w u * w v) =
            ∑ v : V, if v ∈ exactSecondN T u then w u * w v else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl); ext x; simp
        rw [hf]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have h2 : (∑ u : V, ∑ v : V, (if v ∈ exactSecondN T u then (1 : ℝ) else 0) * (w u * w v)) =
          ∑ u : V, ∑ v : V, (if u ∈ exactSecondN T v then (1 : ℝ) else 0) * (w u * w v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [h1, two_mul]; conv_lhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hA_sym : 2 * (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
        ∑ u : V, ∑ v : V,
          ((if T u v then (1 : ℝ) else 0) + (if T v u then (1 : ℝ) else 0)) * (w u * w v) := by
      have h1 : (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
          ∑ u : V, ∑ v : V, (if T u v then (1 : ℝ) else 0) * (w u * w v) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [outN, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have h2 : (∑ u : V, ∑ v : V, (if T u v then (1 : ℝ) else 0) * (w u * w v)) =
          ∑ u : V, ∑ v : V, (if T v u then (1 : ℝ) else 0) * (w u * w v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [h1, two_mul]; conv_lhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hcomb : 2 * (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) -
        2 * (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
        ∑ u : V, ∑ v : V,
          (if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0) *
            (w u * w v) := by
      rw [hN2_sym, hA_sym, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sub_mul, ← hpair u v]; ring
    rw [hcomb]
    have hfib : (∑ u : V, ∑ v : V,
        (if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0) *
          (w u * w v)) =
        ∑ a : Fin m, ∑ b : Fin m,
          (if a < b then (-1 : ℝ) else if b < a then (-1 : ℝ) else 0) * (W a * W b) := by
      have houter : ∀ f : V → ℝ, (∑ u : V, f u) = ∑ a : Fin m, ∑ u ∈ C a, f u := fun f =>
        (Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) f).symm
      rw [houter]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [houter (f := fun v => _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hinner : ∀ u ∈ C a, ∀ v ∈ C b,
          (if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0) *
            (w u * w v) =
          (if a < b then (-1 : ℝ) else if b < a then (-1 : ℝ) else 0) * (w u * w v) := by
        intro u hu v hv
        rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      calc (∑ u ∈ C a, ∑ v ∈ C b,
              (if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0) *
                (w u * w v))
          = ∑ u ∈ C a, ∑ v ∈ C b,
              (if a < b then (-1 : ℝ) else if b < a then (-1 : ℝ) else 0) * (w u * w v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hinner u hu v hv
        _ = (if a < b then (-1 : ℝ) else if b < a then (-1 : ℝ) else 0) * (W a * W b) := by
            dsimp [W]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hfib]
    have hsym : (∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if b < a then W a * W b else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    have h2W : -(2 * ∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) =
        -(∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) -
         (∑ a : Fin m, ∑ b : Fin m, if b < a then W a * W b else 0) := by linarith
    rw [h2W, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]
  -- Step 2: per-component Cauchy–Schwarz lower bound `T_a² ≤ ∑_{v ∈ C a} s(v)²`.
  let s : V → ℝ := fun v => (∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x)
  let Tscore : Fin m → ℝ := fun a =>
    (∑ b : Fin m, if a < b then W b else 0) - (∑ b : Fin m, if b < a then W b else 0)
  have hcomp_sq : ∀ a : Fin m, (Tscore a) ^ 2 ≤ ∑ v ∈ C a, (s v) ^ 2 := by
    intro a
    have hs_decomp : ∀ v ∈ C a,
        s v = Tscore a +
          ((∑ y ∈ C a, if T v y then w y else 0) - (∑ x ∈ C a, if T x v then w x else 0)) := by
      intro v hv
      have hva : comp v = a := (Finset.mem_filter.mp hv).2
      have hfibV : ∀ f : V → ℝ, (∑ y : V, f y) = ∑ b : Fin m, ∑ y ∈ C b, f y := fun f =>
        (Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) f).symm
      have hout : (∑ y ∈ outN T v, w y) =
          (∑ b : Fin m, if a < b then W b else 0) + (∑ y ∈ C a, if T v y then w y else 0) := by
        simp only [outN, Finset.sum_filter]
        rw [hfibV]
        have hpart : ∀ b : Fin m, (∑ y ∈ C b, if T v y then w y else 0) =
            (if a < b then W b else 0) +
              (if b = a then ∑ y ∈ C a, if T v y then w y else 0 else 0) := by
          intro b
          rcases lt_trichotomy a b with hab | rfl | hba
          · have hne : b ≠ a := hab.ne'
            simp only [hab, hne, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyv : T v y := hord v y (by rw [hva, (Finset.mem_filter.mp hy).2]; exact hab)
            simp [hyv]
          · simp
          · have hnot : ¬ a < b := not_lt.mpr hba.le
            have hne : b ≠ a := hba.ne
            simp only [hnot, hne, ↓reduceIte, add_zero]
            apply Finset.sum_eq_zero
            intro y hy
            have hyT : ¬ T v y := fun h =>
              hori.asymmetric h (hord y v (by rw [hva, (Finset.mem_filter.mp hy).2]; exact hba))
            simp [hyT]
        rw [Finset.sum_congr rfl (fun b _ => hpart b), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hin : (∑ x ∈ inN T v, w x) =
          (∑ b : Fin m, if b < a then W b else 0) + (∑ x ∈ C a, if T x v then w x else 0) := by
        simp only [inN, Finset.sum_filter]
        rw [hfibV]
        have hpart : ∀ b : Fin m, (∑ x ∈ C b, if T x v then w x else 0) =
            (if b < a then W b else 0) +
              (if b = a then ∑ x ∈ C a, if T x v then w x else 0 else 0) := by
          intro b
          rcases lt_trichotomy b a with hba | rfl | hab
          · have hne : b ≠ a := hba.ne
            simp only [hba, hne, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxv : T x v := hord x v (by rw [hva, (Finset.mem_filter.mp hx).2]; exact hba)
            simp [hxv]
          · simp
          · have hnot : ¬ b < a := not_lt.mpr hab.le
            have hne : b ≠ a := hab.ne'
            simp only [hnot, hne, ↓reduceIte, add_zero]
            apply Finset.sum_eq_zero
            intro x hx
            have hxT : ¬ T x v := fun h =>
              hori.asymmetric h (hord v x (by rw [hva, (Finset.mem_filter.mp hx).2]; exact hab))
            simp [hxT]
        rw [Finset.sum_congr rfl (fun b _ => hpart b), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      dsimp [s, Tscore]
      linarith
    rcases eq_or_lt_of_le (hW_nonneg a) with hW0 | hWpos
    · obtain ⟨v0, hv0⟩ := hsurj a
      have hv0C : v0 ∈ C a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
      have hw0 : ∀ y ∈ C a, w y = 0 := fun y hy =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hw z)).mp hW0.symm y hy
      have hsv0 : s v0 = Tscore a := by
        rw [hs_decomp v0 hv0C]
        have hz1 : (∑ y ∈ C a, if T v0 y then w y else 0) = 0 :=
          Finset.sum_eq_zero fun y hy => by simp [hw0 y hy]
        have hz2 : (∑ x ∈ C a, if T x v0 then w x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [hw0 x hx]
        rw [hz1, hz2]; ring
      rw [← hsv0]
      exact Finset.single_le_sum (fun v _ => sq_nonneg (s v)) hv0C
    · have hskew : (∑ v ∈ C a, w v *
          ((∑ y ∈ C a, if T v y then w y else 0) - (∑ x ∈ C a, if T x v then w x else 0))) = 0 := by
        have h1 : (∑ v ∈ C a, ∑ y ∈ C a, if T v y then w v * w y else 0) =
            ∑ v ∈ C a, ∑ x ∈ C a, if T x v then w v * w x else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by
            split_ifs <;> ring
        have h2 : (∑ v ∈ C a, w v * ((∑ y ∈ C a, if T v y then w y else 0) -
            (∑ x ∈ C a, if T x v then w x else 0))) =
            (∑ v ∈ C a, ∑ y ∈ C a, if T v y then w v * w y else 0) -
            (∑ v ∈ C a, ∑ x ∈ C a, if T x v then w v * w x else 0) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
        rw [h2, h1, sub_self]
      have hws : (∑ v ∈ C a, w v * s v) = W a * Tscore a := by
        calc (∑ v ∈ C a, w v * s v)
            = ∑ v ∈ C a, (w v * Tscore a + w v *
                ((∑ y ∈ C a, if T v y then w y else 0) -
                 (∑ x ∈ C a, if T x v then w x else 0))) := by
              refine Finset.sum_congr rfl fun v hv => by rw [hs_decomp v hv, mul_add]
          _ = (∑ v ∈ C a, w v * Tscore a) + 0 := by rw [Finset.sum_add_distrib, hskew]
          _ = W a * Tscore a := by rw [add_zero, ← Finset.sum_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (C a) w s
      rw [hws] at hcs
      have hsq_le : (∑ v ∈ C a, (w v) ^ 2) ≤ (W a) ^ 2 := by
        dsimp [W]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun v hv => ?_
        rw [sq, Finset.mul_sum]
        exact Finset.single_le_sum (fun y _ => mul_nonneg (hw v) (hw y)) hv
      have hmul_le : (W a) ^ 2 * (Tscore a) ^ 2 ≤ (W a) ^ 2 * ∑ v ∈ C a, (s v) ^ 2 := by
        calc (W a) ^ 2 * (Tscore a) ^ 2
            = (W a * Tscore a) ^ 2 := by ring
          _ ≤ (∑ v ∈ C a, (w v) ^ 2) * (∑ v ∈ C a, (s v) ^ 2) := hcs
          _ ≤ (W a) ^ 2 * (∑ v ∈ C a, (s v) ^ 2) :=
              mul_le_mul_of_nonneg_right hsq_le (Finset.sum_nonneg fun v _ => sq_nonneg _)
      exact le_of_mul_le_mul_left hmul_le (sq_pos_of_pos hWpos)
  -- Step 3: combine with `Mquad_transitive_tournament`.
  have hsum_sq : (∑ a : Fin m, (Tscore a) ^ 2) ≤ ∑ v : V, (s v) ^ 2 := by
    calc (∑ a : Fin m, (Tscore a) ^ 2)
        ≤ ∑ a : Fin m, ∑ v ∈ C a, (s v) ^ 2 := Finset.sum_le_sum fun a _ => hcomp_sq a
      _ = ∑ v : V, (s v) ^ 2 :=
          Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _) (fun v => (s v) ^ 2)
  have htrans := Mquad_transitive_tournament m W
  have htrans_nonneg : 0 ≤ (∑ a : Fin m, (Tscore a) ^ 2) -
      2 * (∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) := by
    rw [htrans]
    exact Finset.sum_nonneg fun r _ => sq_nonneg _
  unfold mquad
  change 0 ≤ (2 * (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) -
      2 * (∑ u : V, ∑ v ∈ outN T u, w u * w v)) + ∑ v : V, (s v) ^ 2
  rw [hlin_part]
  linarith

/-- **Exact Hereditarity / Support Monotonicity of Master Conjecture Q (`mquad`):**
    If `w ≥ 0` vanishes outside `S`, then `mquad` on the induced digraph `D[S]` is `≤ mquad D w`.
    Hence any minimum-order counterexample to `mquad ≥ 0` has strictly positive weights everywhere. -/
theorem Mquad_support_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hsupp : ∀ v, v ∉ S → w v = 0) :
    mquad (fun u v : {x // x ∈ S} => D u.1 v.1) (fun u => w u.1) ≤ mquad D w := by
  classical
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u v => D u.1 v.1
  let ws : {x // x ∈ S} → ℝ := fun u => w u.1
  have hsum_sub : ∀ f : V → ℝ, (∀ v, v ∉ S → f v = 0) →
      (∑ u : {x // x ∈ S}, f u.1) = ∑ v : V, f v := by
    intro f hf
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := f)]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hvS
    exact hf v hvS
  have hA_eq : (∑ u : {x // x ∈ S}, ∑ v ∈ outN Ds u, ws u * ws v) =
      ∑ u : V, ∑ v ∈ outN D u, w u * w v := by
    simp only [outN, Finset.sum_filter, Ds, ws]
    calc (∑ u : {x // x ∈ S}, ∑ v : {x // x ∈ S}, if D u.1 v.1 then w u.1 * w v.1 else 0)
        = ∑ u : {x // x ∈ S}, ∑ v : V, if D u.1 v then w u.1 * w v else 0 :=
          Finset.sum_congr rfl fun u _ =>
            hsum_sub (fun v => if D u.1 v then w u.1 * w v else 0) (fun v hv => by simp [hsupp v hv])
      _ = ∑ u : V, ∑ v : V, if D u v then w u * w v else 0 :=
          hsum_sub (fun u => ∑ v : V, if D u v then w u * w v else 0) (fun u hu =>
            Finset.sum_eq_zero fun v _ => by simp [hsupp u hu])
  have hN2_le : (∑ u : {x // x ∈ S}, ∑ z ∈ exactSecondN Ds u, ws u * ws z) ≤
      ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z := by
    have h1 : ∀ u : {x // x ∈ S},
        (∑ z ∈ exactSecondN Ds u, ws u * ws z) ≤ ∑ z ∈ exactSecondN D u.1, w u.1 * w z := by
      intro u
      have hfilt1 : (∑ z ∈ exactSecondN Ds u, ws u * ws z) =
          ∑ z : {x // x ∈ S}, if z ∈ exactSecondN Ds u then w u.1 * w z.1 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl); ext z; simp
      have hfilt2 : (∑ z ∈ exactSecondN D u.1, w u.1 * w z) =
          ∑ z : V, if z ∈ exactSecondN D u.1 then w u.1 * w z else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl); ext z; simp
      rw [hfilt1, hfilt2, ← hsum_sub (fun z => if z ∈ exactSecondN D u.1 then w u.1 * w z else 0)
          (fun z hz => by simp [hsupp z hz])]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hzs : z ∈ exactSecondN Ds u
      · obtain ⟨hne, hnot, m, hum, hmz⟩ := mem_exactSecondN.mp hzs
        have hzd : z.1 ∈ exactSecondN D u.1 :=
          mem_exactSecondN.mpr ⟨fun h => hne (Subtype.ext h), hnot, m.1, hum, hmz⟩
        simp [hzs, hzd]
      · simp only [hzs, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (hw u.1) (hw z.1)
        · exact le_rfl
    calc (∑ u : {x // x ∈ S}, ∑ z ∈ exactSecondN Ds u, ws u * ws z)
        ≤ ∑ u : {x // x ∈ S}, ∑ z ∈ exactSecondN D u.1, w u.1 * w z :=
          Finset.sum_le_sum fun u _ => h1 u
      _ = ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z :=
          hsum_sub (fun u => ∑ z ∈ exactSecondN D u, w u * w z) (fun u hu =>
            Finset.sum_eq_zero fun z _ => by simp [hsupp u hu])
  have hsq_le : (∑ v : {x // x ∈ S}, ((∑ y ∈ outN Ds v, ws y) - (∑ x ∈ inN Ds v, ws x)) ^ 2) ≤
      ∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2 := by
    have hdeg_eq : ∀ v : {x // x ∈ S},
        ((∑ y ∈ outN Ds v, ws y) - (∑ x ∈ inN Ds v, ws x)) ^ 2 =
          ((∑ y ∈ outN D v.1, w y) - (∑ x ∈ inN D v.1, w x)) ^ 2 := by
      intro v
      have hout : (∑ y ∈ outN Ds v, ws y) = ∑ y ∈ outN D v.1, w y := by
        simp only [outN, Finset.sum_filter, Ds, ws]
        exact hsum_sub (fun y => if D v.1 y then w y else 0) (fun y hy => by simp [hsupp y hy])
      have hin : (∑ x ∈ inN Ds v, ws x) = ∑ x ∈ inN D v.1, w x := by
        simp only [inN, Finset.sum_filter, Ds, ws]
        exact hsum_sub (fun x => if D x v.1 then w x else 0) (fun x hx => by simp [hsupp x hx])
      rw [hout, hin]
    simp_rw [hdeg_eq]
    rw [Finset.univ_eq_attach,
        Finset.sum_attach (s := S) (f := fun v => ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  unfold mquad
  change 2 * (∑ u : {x // x ∈ S}, ∑ v ∈ exactSecondN Ds u, ws u * ws v) -
      2 * (∑ u : {x // x ∈ S}, ∑ v ∈ outN Ds u, ws u * ws v) +
      (∑ v : {x // x ∈ S}, ((∑ y ∈ outN Ds v, ws y) - (∑ x ∈ inN Ds v, ws x)) ^ 2) ≤ _
  linarith

/-- **Exact Literal `CH(3)` Bridge from Scale-Invariant Ratio-Tilt Sullivan-2 (`sup_β`):**
    If any nonnegative weighting `p ≥ 0` (not identically zero — e.g. `p v = (d⁻(v)/d⁺(v))^β`)
    gives nonnegative average of `|B₂⁻(v)| - 2|N⁺(v)|` on a least literal `CH(3)` counterexample,
    then `False`. -/
theorem LeastLiteralCHCounterexample.false_of_weighted_sullivan2_q3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n)
    (p : Fin n → ℝ) (hp : ∀ v, 0 ≤ p v) (hp_pos : 0 < ∑ v : Fin n, p v)
    (havg : 0 ≤ ∑ v : Fin n, p v *
      (((outBall (revAdj O.adj) 2 v).card : ℝ) - 2 * ((outN O.adj v).card : ℝ))) :
    False := by
  refine O.false_of_sullivan2_q3 ?_
  by_contra hall
  push Not at hall
  have hlt_all : ∀ v : Fin n,
      (((outBall (revAdj O.adj) 2 v).card : ℝ) - 2 * ((outN O.adj v).card : ℝ)) < 0 := by
    intro v
    have hc : ((outBall (revAdj O.adj) 2 v).card : ℝ) < ((2 * (outN O.adj v).card : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (hall v)
    push_cast at hc
    linarith
  obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp_pos)
  have hlt_sum : (∑ v : Fin n, p v *
      (((outBall (revAdj O.adj) 2 v).card : ℝ) - 2 * ((outN O.adj v).card : ℝ))) < 0 := by
    refine (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun v => p v *
        (((outBall (revAdj O.adj) 2 v).card : ℝ) - 2 * ((outN O.adj v).card : ℝ)))
      (g := fun _ => (0 : ℝ))
      (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp v) (hlt_all v).le)
      ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
        (lt_of_le_of_ne (hp v0) (Ne.symm hv0)) (hlt_all v0)⟩).trans_eq (by simp)
  linarith

/-- **Exact Literal `CH(3)` Bridge from Scale-Invariant Ratio-Tilt `M3_sym` (`sup_β`):** -/
theorem LeastLiteralCHCounterexample.false_of_weighted_sym3_q3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n)
    (p : Fin n → ℝ) (hp : ∀ v, 0 ≤ p v) (hp_pos : 0 < ∑ v : Fin n, p v)
    (havg : 0 ≤ ∑ v : Fin n, p v *
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) +
       ((outN O.adj v).card : ℝ) + ((inN O.adj v).card : ℝ) - 6 * ((outN O.adj v).card : ℝ))) :
    False := by
  refine O.false_of_sym3_q3 ?_
  by_contra hall
  push Not at hall
  have hlt_all : ∀ v : Fin n,
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) +
       ((outN O.adj v).card : ℝ) + ((inN O.adj v).card : ℝ) - 6 * ((outN O.adj v).card : ℝ)) < 0 := by
    intro v
    have hc : (((outBall O.adj 2 v).card + (outBall (revAdj O.adj) 2 v).card +
        (outN O.adj v).card + (inN O.adj v).card : ℕ) : ℝ) < ((6 * (outN O.adj v).card : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (hall v)
    push_cast at hc
    linarith
  obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp_pos)
  have hlt_sum : (∑ v : Fin n, p v *
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) +
       ((outN O.adj v).card : ℝ) + ((inN O.adj v).card : ℝ) - 6 * ((outN O.adj v).card : ℝ))) < 0 := by
    refine (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun v => p v *
        (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) +
         ((outN O.adj v).card : ℝ) + ((inN O.adj v).card : ℝ) - 6 * ((outN O.adj v).card : ℝ)))
      (g := fun _ => (0 : ℝ))
      (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp v) (hlt_all v).le)
      ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
        (lt_of_le_of_ne (hp v0) (Ne.symm hv0)) (hlt_all v0)⟩).trans_eq (by simp)
  linarith

/-- **Exact Literal `CH(4)` Bridge from Scale-Invariant Ratio-Tilt `M4_sym` (`sup_β`):** -/
theorem LeastLiteralCHCounterexample.false_of_weighted_sym4_q4 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 4 r n)
    (p : Fin n → ℝ) (hp : ∀ v, 0 ≤ p v) (hp_pos : 0 < ∑ v : Fin n, p v)
    (havg : 0 ≤ ∑ v : Fin n, p v *
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) -
       4 * ((outN O.adj v).card : ℝ))) :
    False := by
  refine O.false_of_sym4_q4 ?_
  by_contra hall
  push Not at hall
  have hlt_all : ∀ v : Fin n,
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) -
       4 * ((outN O.adj v).card : ℝ)) < 0 := by
    intro v
    have hc : (((outBall O.adj 2 v).card + (outBall (revAdj O.adj) 2 v).card : ℕ) : ℝ) <
        ((4 * (outN O.adj v).card : ℕ) : ℝ) := Nat.cast_lt.mpr (hall v)
    push_cast at hc
    linarith
  obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp_pos)
  have hlt_sum : (∑ v : Fin n, p v *
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) -
       4 * ((outN O.adj v).card : ℝ))) < 0 := by
    refine (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun v => p v *
        (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) -
         4 * ((outN O.adj v).card : ℝ)))
      (g := fun _ => (0 : ℝ))
      (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp v) (hlt_all v).le)
      ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
        (lt_of_le_of_ne (hp v0) (Ne.symm hv0)) (hlt_all v0)⟩).trans_eq (by simp)
  linarith

/-! ### Part 14: Shifted Master Conjecture Q, Exact Modular Substitution, and `QBQ` / `normUsqShift` Unification

Two exact shift-invariant quadratic functionals with zero-loss modular substitution:
1. `mquadShift D w c = 2 wᵀ (N₂ - A) w + ∑_v (s_v - c)² - c²` (closes Behzad–Chartrand–Wall at `q = 4`):
   - exact additive identity under arbitrary modular substitution `D₀[x₀ ← H]` of oriented graphs,
   - universal 3-line shift lift whenever `wᵀ A w ≤ wᵀ N₂ w` (including all 3-cycle-covered tournaments),
   - universal tournament closure whenever the free arcs form a vertex-disjoint matching (including all
     single-free-arc tournaments of arbitrary order),
   - exact rational SOS closure of the unique `|F| = 3` prime 5-tournament (`N`-poset).
2. `normUsqShift q D w t = ∑_u (t - q (A w)_u)² - t² + (∑ w)² - ∑ w²` (cleanest quadratic descendant of
   `QBQ` / `W-SPEC-BQ` / `POS-NORM-USQ(q)`):
   - 3-line direct contradiction killing `LeastLiteralCHCounterexample q r n` for ALL `q ≥ 3, r ≥ 1`,
   - exact additive identity under arbitrary modular substitution `D₀[x₀ ← H]`,
   - unconditional closure on every directed `(q + 1)`-cycle `C_{q+1}` (all `q ≥ 1`, all signed `w`, all `t`),
   - exact `q = 3` unification identity linking `normUsqShift 3 D w W` directly to `2 wᵀ (N₂ - A) w`. -/

/-- Shifted Master Conjecture Q functional:
    `2 wᵀ (N₂ - A) w + ∑_v (s_v - c)² - c²`, where `s_v = (A w)_v - (Aᵀ w)_v`. -/
noncomputable def mquadShift {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : ℝ) : ℝ :=
  2 * (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
  2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) +
  (∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x) - c) ^ 2) - c ^ 2

theorem mquadShift_zero {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    mquadShift D w 0 = mquad D w := by
  unfold mquadShift mquad
  simp

/-- Exact Behzad–Chartrand–Wall `q = 4` bridge from `mquadShift` at `c = 0`. -/
theorem regular4Free_false_of_mquadShift {r n : ℕ} (hn : 0 < n) (hnq : n ≤ 4 * r)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 4)
    (hreg : ∀ v : Fin n, (outN D v).card = r ∧ (inN D v).card = r)
    (hshift : 0 ≤ mquadShift D (fun _ => 1) 0) :
    False := by
  rw [mquadShift_zero] at hshift
  unfold mquad at hshift
  have hout : (∑ u : Fin n, ∑ _v ∈ outN D u, (1 : ℝ) * 1) = ((n * r : ℕ) : ℝ) := by
    simp [hreg, Nat.cast_mul]
  have hn2 : (∑ u : Fin n, ∑ _v ∈ exactSecondN D u, (1 : ℝ) * 1) =
      ∑ u : Fin n, ((exactSecondN D u).card : ℝ) := by
    simp
  have hsq : (∑ v : Fin n, ((∑ _y ∈ outN D v, (1 : ℝ)) - ∑ _x ∈ inN D v, (1 : ℝ)) ^ 2) =
      ∑ v : Fin n, (((outN D v).card : ℝ) - ((inN D v).card : ℝ)) ^ 2 := by
    simp
  rw [hout, hn2, hsq] at hshift
  exact regular4Free_false_of_Mquad hn hnq D hfree hreg (by linarith)

private lemma sum_outN_eq {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (u : V) (f : V → ℝ) :
    (∑ v ∈ outN D u, f v) = ∑ v : V, if D u v then f v else 0 := by
  rw [outN, Finset.sum_filter]

private lemma sum_inN_eq {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (v : V) (f : V → ℝ) :
    (∑ u ∈ inN D v, f u) = ∑ u : V, if D u v then f u else 0 := by
  rw [inN, Finset.sum_filter]

/-- Orientation-reversal symmetry of `mquadShift`: reversing `D` and negating `c` preserves `mquadShift`. -/
theorem mquadShift_revAdj {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : ℝ) :
    mquadShift (revAdj D) w (-c) = mquadShift D w c := by
  unfold mquadShift
  have hn2 : (∑ u : V, ∑ v ∈ exactSecondN (revAdj D) u, w u * w v) =
      ∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v := by
    classical
    have h1 : ∀ u : V, (∑ v ∈ exactSecondN (revAdj D) u, w u * w v) =
        ∑ v : V, if v ∈ exactSecondN (revAdj D) u then w u * w v else 0 := fun u => by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have h2 : ∀ u : V, (∑ v ∈ exactSecondN D u, w u * w v) =
        ∑ v : V, if v ∈ exactSecondN D u then w u * w v else 0 := fun u => by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    simp_rw [h1, h2, exactSecondN_revAdj_iff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      split_ifs <;> ring
  have hA : (∑ u : V, ∑ v ∈ outN (revAdj D) u, w u * w v) =
      ∑ u : V, ∑ v ∈ outN D u, w u * w v := by
    have h1 : ∀ u : V, (∑ v ∈ outN (revAdj D) u, w u * w v) =
        ∑ v : V, if D v u then w u * w v else 0 := fun u => sum_outN_eq (revAdj D) u _
    have h2 : ∀ u : V, (∑ v ∈ outN D u, w u * w v) =
        ∑ v : V, if D u v then w u * w v else 0 := fun u => sum_outN_eq D u _
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      split_ifs <;> ring
  have hsq : (∑ v : V, ((∑ y ∈ outN (revAdj D) v, w y) - (∑ x ∈ inN (revAdj D) v, w x) - (-c)) ^ 2) =
      ∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x) - c) ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have ho : outN (revAdj D) v = inN D v := by ext u; simp [mem_outN, mem_inN, revAdj]
    have hi : inN (revAdj D) v = outN D v := by ext u; simp [mem_outN, mem_inN, revAdj]
    rw [ho, hi]
    ring
  rw [hn2, hA, hsq]
  ring

/-- Modular / lexicographic substitution `D₀[x₀ ← H]` on vertex set `{u : V₀ // u ≠ x₀} ⊕ U`. -/
def substAdj {V₀ U : Type*} (D₀ : V₀ → V₀ → Prop) (x₀ : V₀) (H : U → U → Prop) :
    ({u : V₀ // u ≠ x₀} ⊕ U) → ({u : V₀ // u ≠ x₀} ⊕ U) → Prop
  | Sum.inl u, Sum.inl v => D₀ u.1 v.1
  | Sum.inl u, Sum.inr _ => D₀ u.1 x₀
  | Sum.inr _, Sum.inl v => D₀ x₀ v.1
  | Sum.inr a, Sum.inr b => H a b

instance substAdj_decidableRel {V₀ U : Type*} (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀]
    (x₀ : V₀) (H : U → U → Prop) [DecidableRel H] :
    DecidableRel (substAdj D₀ x₀ H) := fun a b => by
  cases a <;> cases b <;> dsimp [substAdj] <;> infer_instance

/-- Quotient weight on `V₀` induced by a weight `w` on `{u : V₀ // u ≠ x₀} ⊕ U`. -/
def substWeight {V₀ U : Type*} [Fintype U] [DecidableEq V₀] (x₀ : V₀)
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (v : V₀) : ℝ :=
  if h : v = x₀ then ∑ a : U, w (Sum.inr a) else w (Sum.inl ⟨v, h⟩)

private lemma sum_ne_add_at {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (x₀ : V₀) (f : V₀ → ℝ) :
    (∑ u : {u : V₀ // u ≠ x₀}, f u.1) + f x₀ = ∑ v : V₀, f v := by
  have h1 : (∑ u : {u : V₀ // u ≠ x₀}, f u.1) = ∑ v ∈ Finset.univ.erase x₀, f v := by
    rw [← Finset.sum_subtype (Finset.univ.erase x₀) (fun v => by simp)]
  rw [h1, Finset.sum_erase_add Finset.univ f (Finset.mem_univ x₀)]

/-- **Exact Modular Substitution Identity for `mquadShift` (All Oriented Graphs):**
    For any oriented base `D₀` (`IsQFree D₀ 2`), any vertex `x₀`, and any nonempty `H`,
    `mquadShift (D₀[x₀ ← H]) w c = mquadShift D₀ w₀ c + mquadShift H (w ∘ inr) (c - s₀(x₀))`. -/
theorem mquadShift_subst_eq {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] [Nonempty U]
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (hf₀ : IsQFree D₀ 2)
    (x₀ : V₀) (H : U → U → Prop) [DecidableRel H]
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (c : ℝ) :
    mquadShift (substAdj D₀ x₀ H) w c =
      mquadShift D₀ (substWeight x₀ w) c +
      mquadShift H (fun a => w (Sum.inr a))
        (c - ((∑ y ∈ outN D₀ x₀, substWeight x₀ w y) - ∑ x ∈ inN D₀ x₀, substWeight x₀ w x)) := by
  classical
  let D := substAdj D₀ x₀ H
  let w₀ := substWeight x₀ w
  let wH : U → ℝ := fun a => w (Sum.inr a)
  let WH : ℝ := ∑ a : U, wH a
  have hw₀_x : w₀ x₀ = WH := by simp [w₀, substWeight, WH, wH]
  have hw₀_ne : ∀ u : {u : V₀ // u ≠ x₀}, w₀ u.1 = w (Sum.inl u) := fun u => by
    simp [w₀, substWeight, u.2]
  have hirr₀ : ∀ v : V₀, ¬ D₀ v v := fun v hv => hf₀ 1 (by decide) (by decide) v ⟨v, hv, rfl⟩
  have hasym₀ : ∀ u v : V₀, D₀ u v → ¬ D₀ v u := fun u v huv hvu =>
    hf₀ 2 (by decide) (by decide) u ⟨v, huv, u, hvu, rfl⟩
  have hU_nonempty : ∃ a : U, True := ⟨Classical.arbitrary U, trivial⟩
  -- 1. Out-degrees and in-degrees in `D`
  have hout_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ y ∈ outN D (Sum.inl u), w y) = ∑ y ∈ outN D₀ u.1, w₀ y := by
    intro u
    rw [sum_outN_eq D, sum_outN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ u.1 v then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases hux : D₀ u.1 x₀
      · simp [hux, hw₀_x, WH, wH]
      · simp [hux]
  have hin_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ x ∈ inN D (Sum.inl u), w x) = ∑ x ∈ inN D₀ u.1, w₀ x := by
    intro u
    rw [sum_inN_eq D, sum_inN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ v u.1 then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases hxu : D₀ x₀ u.1
      · simp [hxu, hw₀_x, WH, wH]
      · simp [hxu]
  have hout_inr : ∀ a : U,
      (∑ y ∈ outN D (Sum.inr a), w y) =
        (∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b := by
    intro a
    rw [sum_outN_eq D, sum_outN_eq D₀, sum_outN_eq H, Fintype.sum_sum_type]
    dsimp only [D, substAdj]
    congr 1
    rw [← sum_ne_add_at x₀ (fun v => if D₀ x₀ v then w₀ v else 0)]
    simp only [hirr₀ x₀, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  have hin_inr : ∀ a : U,
      (∑ x ∈ inN D (Sum.inr a), w x) =
        (∑ x ∈ inN D₀ x₀, w₀ x) + ∑ b ∈ inN H a, wH b := by
    intro a
    rw [sum_inN_eq D, sum_inN_eq D₀, sum_inN_eq H, Fintype.sum_sum_type]
    dsimp only [D, substAdj]
    congr 1
    rw [← sum_ne_add_at x₀ (fun v => if D₀ v x₀ then w₀ v else 0)]
    simp only [hirr₀ x₀, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  -- 2. Arc-sum decomposition: `wᵀ A_D w = w₀ᵀ A_{D₀} w₀ + wHᵀ A_H wH`
  have hA_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, ∑ v ∈ outN D u, w u * w v) =
      (∑ u : V₀, ∑ v ∈ outN D₀ u, w₀ u * w₀ v) + ∑ a : U, ∑ b ∈ outN H a, wH a * wH b := by
    have hpullD : ∀ u, (∑ v ∈ outN D u, w u * w v) = w u * ∑ v ∈ outN D u, w v :=
      fun u => (Finset.mul_sum _ _ _).symm
    have hpull0 : ∀ u, (∑ v ∈ outN D₀ u, w₀ u * w₀ v) = w₀ u * ∑ v ∈ outN D₀ u, w₀ v :=
      fun u => (Finset.mul_sum _ _ _).symm
    have hpullH : ∀ a, (∑ b ∈ outN H a, wH a * wH b) = wH a * ∑ b ∈ outN H a, wH b :=
      fun a => (Finset.mul_sum _ _ _).symm
    simp_rw [hpullD, hpull0, hpullH]
    rw [Fintype.sum_sum_type]
    simp_rw [hout_inl, hout_inr]
    rw [← sum_ne_add_at x₀ (fun u => w₀ u * ∑ v ∈ outN D₀ u, w₀ v)]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, w (Sum.inl u) * ∑ v ∈ outN D₀ u.1, w₀ v) =
        ∑ u : {u : V₀ // u ≠ x₀}, w₀ u.1 * ∑ v ∈ outN D₀ u.1, w₀ v :=
      Finset.sum_congr rfl fun u _ => by rw [hw₀_ne u]
    have h2 : (∑ a : U, w (Sum.inr a) * ((∑ v ∈ outN D₀ x₀, w₀ v) + ∑ b ∈ outN H a, wH b)) =
        w₀ x₀ * (∑ v ∈ outN D₀ x₀, w₀ v) + ∑ a : U, wH a * ∑ b ∈ outN H a, wH b := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hw₀_x]
    rw [h1, h2]
    ring
  -- 3. Exact second-neighborhood characterization in `D`
  have hN2_inl_inl : ∀ u v : {u : V₀ // u ≠ x₀},
      Sum.inl v ∈ exactSecondN D (Sum.inl u) ↔ v.1 ∈ exactSecondN D₀ u.1 := by
    intro u v
    rw [mem_exactSecondN, mem_exactSecondN]
    constructor
    · rintro ⟨hne, hnot, m, hum, hmv⟩
      refine ⟨fun h => hne (by congr 1; exact Subtype.ext h), hnot, ?_⟩
      cases m with
      | inl z => exact ⟨z.1, hum, hmv⟩
      | inr _ => exact ⟨x₀, hum, hmv⟩
    · rintro ⟨hne, hnot, z, huz, hzv⟩
      refine ⟨fun h => hne (by injection h with h'; exact congrArg Subtype.val h'), hnot, ?_⟩
      by_cases hz : z = x₀
      · subst hz
        obtain ⟨a, _⟩ := hU_nonempty
        exact ⟨Sum.inr a, huz, hzv⟩
      · exact ⟨Sum.inl ⟨z, hz⟩, huz, hzv⟩
  have hN2_inl_inr : ∀ (u : {u : V₀ // u ≠ x₀}) (a : U),
      Sum.inr a ∈ exactSecondN D (Sum.inl u) ↔ x₀ ∈ exactSecondN D₀ u.1 := by
    intro u a
    rw [mem_exactSecondN, mem_exactSecondN]
    constructor
    · rintro ⟨_, hnot, m, hum, hma⟩
      refine ⟨u.2.symm, hnot, ?_⟩
      cases m with
      | inl z => exact ⟨z.1, hum, hma⟩
      | inr _ => exact absurd hum hnot
    · rintro ⟨_, hnot, z, huz, hzx⟩
      refine ⟨Sum.inr_ne_inl, hnot, ?_⟩
      have hz : z ≠ x₀ := fun h => by rw [h] at hzx; exact hirr₀ x₀ hzx
      exact ⟨Sum.inl ⟨z, hz⟩, huz, hzx⟩
  have hN2_inr_inl : ∀ (a : U) (v : {u : V₀ // u ≠ x₀}),
      Sum.inl v ∈ exactSecondN D (Sum.inr a) ↔ v.1 ∈ exactSecondN D₀ x₀ := by
    intro a v
    rw [mem_exactSecondN, mem_exactSecondN]
    constructor
    · rintro ⟨_, hnot, m, ham, hmv⟩
      refine ⟨v.2, hnot, ?_⟩
      cases m with
      | inl z => exact ⟨z.1, ham, hmv⟩
      | inr _ => exact absurd hmv hnot
    · rintro ⟨_, hnot, z, hxz, hzv⟩
      refine ⟨Sum.inl_ne_inr, hnot, ?_⟩
      have hz : z ≠ x₀ := fun h => by rw [h] at hxz; exact hirr₀ x₀ hxz
      exact ⟨Sum.inl ⟨z, hz⟩, hxz, hzv⟩
  have hN2_inr_inr : ∀ a b : U,
      Sum.inr b ∈ exactSecondN D (Sum.inr a) ↔ b ∈ exactSecondN H a := by
    intro a b
    rw [mem_exactSecondN, mem_exactSecondN]
    constructor
    · rintro ⟨hne, hnot, m, ham, hmb⟩
      refine ⟨fun h => hne (by rw [h]), hnot, ?_⟩
      cases m with
      | inl z => exact absurd hmb (hasym₀ x₀ z.1 ham)
      | inr c => exact ⟨c, ham, hmb⟩
    · rintro ⟨hne, hnot, c, hac, hcb⟩
      exact ⟨fun h => hne (by injection h), hnot, Sum.inr c, hac, hcb⟩
  have hN2_self_x₀ : x₀ ∉ exactSecondN D₀ x₀ := fun h => (mem_exactSecondN.mp h).1 rfl
  -- 4. Second-neighborhood weighted sum decomposition
  have hN2_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ v ∈ exactSecondN D (Sum.inl u), w v) = ∑ v ∈ exactSecondN D₀ u.1, w₀ v := by
    intro u
    have hfilt1 : (∑ v ∈ exactSecondN D (Sum.inl u), w v) =
        ∑ v : {u : V₀ // u ≠ x₀} ⊕ U, if v ∈ exactSecondN D (Sum.inl u) then w v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have hfilt2 : (∑ v ∈ exactSecondN D₀ u.1, w₀ v) =
        ∑ v : V₀, if v ∈ exactSecondN D₀ u.1 then w₀ v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    rw [hfilt1, hfilt2, Fintype.sum_sum_type, ← sum_ne_add_at x₀]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by simp only [hN2_inl_inl, hw₀_ne v]
    · by_cases hx : x₀ ∈ exactSecondN D₀ u.1
      · simp [hN2_inl_inr, hx, hw₀_x, WH, wH]
      · simp [hN2_inl_inr, hx]
  have hN2_inr : ∀ a : U,
      (∑ v ∈ exactSecondN D (Sum.inr a), w v) =
        (∑ v ∈ exactSecondN D₀ x₀, w₀ v) + ∑ b ∈ exactSecondN H a, wH b := by
    intro a
    have hfilt1 : (∑ v ∈ exactSecondN D (Sum.inr a), w v) =
        ∑ v : {u : V₀ // u ≠ x₀} ⊕ U, if v ∈ exactSecondN D (Sum.inr a) then w v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have hfilt2 : (∑ v ∈ exactSecondN D₀ x₀, w₀ v) =
        ∑ v : V₀, if v ∈ exactSecondN D₀ x₀ then w₀ v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have hfilt3 : (∑ b ∈ exactSecondN H a, wH b) =
        ∑ b : U, if b ∈ exactSecondN H a then wH b else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext b; simp
    rw [hfilt1, hfilt2, hfilt3, Fintype.sum_sum_type]
    congr 1
    · rw [← sum_ne_add_at x₀]
      simp only [hN2_self_x₀, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun v _ => by simp only [hN2_inr_inl, hw₀_ne v]
    · refine Finset.sum_congr rfl fun b _ => by simp only [hN2_inr_inr, wH]
  have hN2_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, ∑ v ∈ exactSecondN D u, w u * w v) =
      (∑ u : V₀, ∑ v ∈ exactSecondN D₀ u, w₀ u * w₀ v) +
      ∑ a : U, ∑ b ∈ exactSecondN H a, wH a * wH b := by
    have hpullD : ∀ u, (∑ v ∈ exactSecondN D u, w u * w v) = w u * ∑ v ∈ exactSecondN D u, w v :=
      fun u => (Finset.mul_sum _ _ _).symm
    have hpull0 : ∀ u, (∑ v ∈ exactSecondN D₀ u, w₀ u * w₀ v) = w₀ u * ∑ v ∈ exactSecondN D₀ u, w₀ v :=
      fun u => (Finset.mul_sum _ _ _).symm
    have hpullH : ∀ a, (∑ b ∈ exactSecondN H a, wH a * wH b) = wH a * ∑ b ∈ exactSecondN H a, wH b :=
      fun a => (Finset.mul_sum _ _ _).symm
    simp_rw [hpullD, hpull0, hpullH]
    rw [Fintype.sum_sum_type]
    simp_rw [hN2_inl, hN2_inr]
    rw [← sum_ne_add_at x₀ (fun u => w₀ u * ∑ v ∈ exactSecondN D₀ u, w₀ v)]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, w (Sum.inl u) * ∑ v ∈ exactSecondN D₀ u.1, w₀ v) =
        ∑ u : {u : V₀ // u ≠ x₀}, w₀ u.1 * ∑ v ∈ exactSecondN D₀ u.1, w₀ v :=
      Finset.sum_congr rfl fun u _ => by rw [hw₀_ne u]
    have h2 : (∑ a : U, w (Sum.inr a) *
          ((∑ v ∈ exactSecondN D₀ x₀, w₀ v) + ∑ b ∈ exactSecondN H a, wH b)) =
        w₀ x₀ * (∑ v ∈ exactSecondN D₀ x₀, w₀ v) + ∑ a : U, wH a * ∑ b ∈ exactSecondN H a, wH b := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hw₀_x]
    rw [h1, h2]
    ring
  -- 5. Shifted score-squared cancellation
  let s₀ : V₀ → ℝ := fun v => (∑ y ∈ outN D₀ v, w₀ y) - ∑ x ∈ inN D₀ v, w₀ x
  let sH : U → ℝ := fun a => (∑ y ∈ outN H a, wH y) - ∑ x ∈ inN H a, wH x
  have hsq_eq : (∑ v : {u : V₀ // u ≠ x₀} ⊕ U,
        ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x) - c) ^ 2) - c ^ 2 =
      ((∑ v : V₀, (s₀ v - c) ^ 2) - c ^ 2) +
      ((∑ a : U, (sH a - (c - s₀ x₀)) ^ 2) - (c - s₀ x₀) ^ 2) := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀},
          ((∑ y ∈ outN D (Sum.inl u), w y) - (∑ x ∈ inN D (Sum.inl u), w x) - c) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (s₀ u.1 - c) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hout_inl u, hin_inl u]
    have h2 : (∑ a : U,
          ((∑ y ∈ outN D (Sum.inr a), w y) - (∑ x ∈ inN D (Sum.inr a), w x) - c) ^ 2) =
        ∑ a : U, (sH a - (c - s₀ x₀)) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by
        rw [hout_inr a, hin_inr a]
        dsimp only [sH, s₀]; ring
    rw [h1, h2, ← sum_ne_add_at x₀ (fun v => (s₀ v - c) ^ 2)]
    ring
  unfold mquadShift
  change 2 * (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, ∑ v ∈ exactSecondN D u, w u * w v) -
      2 * (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, ∑ v ∈ outN D u, w u * w v) +
      (∑ v : {u : V₀ // u ≠ x₀} ⊕ U, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x) - c) ^ 2) - c ^ 2 =
    (2 * (∑ u : V₀, ∑ v ∈ exactSecondN D₀ u, w₀ u * w₀ v) -
      2 * (∑ u : V₀, ∑ v ∈ outN D₀ u, w₀ u * w₀ v) +
      (∑ v : V₀, (s₀ v - c) ^ 2) - c ^ 2) +
    (2 * (∑ a : U, ∑ b ∈ exactSecondN H a, wH a * wH b) -
      2 * (∑ a : U, ∑ b ∈ outN H a, wH a * wH b) +
      (∑ a : U, (sH a - (c - s₀ x₀)) ^ 2) - (c - s₀ x₀) ^ 2)
  linarith [hN2_eq, hA_eq, hsq_eq]

/-- Modular substitution preserves `0 ≤ mquadShift` with zero loss. -/
theorem mquadShift_subst_nonneg {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] [Nonempty U]
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (hf₀ : IsQFree D₀ 2)
    (x₀ : V₀) (H : U → U → Prop) [DecidableRel H]
    (hD₀ : ∀ w₀ : V₀ → ℝ, (∀ v, 0 ≤ w₀ v) → ∀ c, 0 ≤ mquadShift D₀ w₀ c)
    (hH : ∀ wH : U → ℝ, (∀ a, 0 ≤ wH a) → ∀ c, 0 ≤ mquadShift H wH c)
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift (substAdj D₀ x₀ H) w c := by
  rw [mquadShift_subst_eq D₀ hf₀ x₀ H w c]
  have hw₀ : ∀ v : V₀, 0 ≤ substWeight x₀ w v := fun v => by
    unfold substWeight
    split_ifs
    · exact Finset.sum_nonneg fun a _ => hw (Sum.inr a)
    · exact hw _
  exact add_nonneg (hD₀ _ hw₀ c) (hH _ (fun a => hw (Sum.inr a)) _)

/-- Base case: on the 2-vertex single arc `0 → 1`, `mquadShift = (w 0 - w 1 + c)² ≥ 0`
    for ALL signed `w : Fin 2 → ℝ` and ALL `c : ℝ`. -/
theorem mquadShift_arc2 (w : Fin 2 → ℝ) (c : ℝ) :
    0 ≤ mquadShift (fun i j : Fin 2 => i < j) w c := by
  classical
  have heq : mquadShift (fun i j : Fin 2 => i < j) w c = (w 0 - w 1 + c) ^ 2 := by
    unfold mquadShift
    have hn2 : ∀ i : Fin 2, exactSecondN (fun a b : Fin 2 => a < b) i = ∅ := by
      intro i; ext j
      simp only [mem_exactSecondN, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, k, hik, hkj⟩
      omega
    have ho0 : outN (fun a b : Fin 2 => a < b) 0 = {1} := by decide
    have ho1 : outN (fun a b : Fin 2 => a < b) 1 = ∅ := by decide
    have hi0 : inN (fun a b : Fin 2 => a < b) 0 = ∅ := by decide
    have hi1 : inN (fun a b : Fin 2 => a < b) 1 = {0} := by decide
    simp [Fin.sum_univ_two, hn2, ho0, ho1, hi0, hi1]
    ring
  rw [heq]
  exact sq_nonneg _

/-- Base case: on any edgeless digraph on a nonempty vertex set, `mquadShift ≥ 0`. -/
theorem mquadShift_empty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (w : V → ℝ) (c : ℝ) :
    0 ≤ mquadShift (fun _ _ : V => False) w c := by
  classical
  unfold mquadShift
  have hn2 : ∀ u : V, exactSecondN (fun _ _ : V => False) u = ∅ := fun u => by
    ext v; simp [mem_exactSecondN]
  have ho : ∀ u : V, outN (fun _ _ : V => False) u = ∅ := fun u => by
    ext v; simp [outN]
  have hi : ∀ u : V, inN (fun _ _ : V => False) u = ∅ := fun u => by
    ext v; simp [inN]
  simp only [hn2, ho, hi, Finset.sum_empty, Finset.sum_const_zero, mul_zero, sub_zero, zero_add,
    zero_sub, neg_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  nlinarith [sq_nonneg c]

/-- Universal skew-symmetry identity: `∑_v w_v ((A w)_v - (Aᵀ w)_v) = 0` for EVERY digraph. -/
private lemma sum_weight_mul_score_eq_zero {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    (∑ v : V, w v * ((∑ y ∈ outN D v, w y) - ∑ x ∈ inN D v, w x)) = 0 := by
  have h1 : (∑ v : V, w v * ∑ y ∈ outN D v, w y) =
      ∑ v : V, ∑ y : V, if D v y then w v * w y else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, sum_outN_eq]
  have h2 : (∑ v : V, w v * ∑ x ∈ inN D v, w x) =
      ∑ v : V, ∑ x : V, if D x v then w x * w v else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, sum_inN_eq]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]
  rw [Finset.sum_comm (f := fun v x => if D x v then w x * w v else 0), sub_self]

/-- **Universal 3-Line Shift Lift:**
    Whenever `wᵀ A w ≤ wᵀ N₂ w` on a nonempty digraph with `w ≥ 0`, `mquadShift D w c ≥ 0`
    for EVERY real shift `c`. Proof: skew-symmetry `∑ w_v s_v = 0` gives some `j` with
    `s_j ≤ 0` (when `c ≥ 0`) or `s_j ≥ 0` (when `c ≤ 0`), so `(s_j - c)² ≥ c²` at that vertex alone. -/
theorem mquadShift_of_conjectureE_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ)
    (hE : (∑ u : V, ∑ v ∈ outN D u, w u * w v) ≤ ∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) :
    0 ≤ mquadShift D w c := by
  let s : V → ℝ := fun v => (∑ y ∈ outN D v, w y) - ∑ x ∈ inN D v, w x
  have hskew : (∑ v : V, w v * s v) = 0 := sum_weight_mul_score_eq_zero D w
  have hex : ∃ j : V, c ^ 2 ≤ (s j - c) ^ 2 := by
    by_cases hc : 0 ≤ c
    · by_contra hno
      push Not at hno
      have hpos : ∀ v : V, 0 < s v := by
        intro v
        by_contra hv
        push Not at hv
        have : c ^ 2 ≤ (s v - c) ^ 2 := by nlinarith
        exact (hno v).not_ge this
      have hw0 : ∀ v : V, w v = 0 := by
        intro v
        by_contra hv
        have hwp : 0 < w v := lt_of_le_of_ne (hw v) (Ne.symm hv)
        have hlt : 0 < ∑ u : V, w u * s u := by
          refine (Finset.sum_lt_sum (s := Finset.univ)
            (f := fun _ => (0 : ℝ)) (g := fun u => w u * s u)
            (fun u _ => mul_nonneg (hw u) (hpos u).le)
            ⟨v, Finset.mem_univ v, mul_pos hwp (hpos v)⟩).trans_eq' (by simp)
        linarith
      let v0 : V := Classical.arbitrary V
      have hs0 : s v0 = 0 := by
        dsimp only [s]; simp [hw0]
      linarith [hpos v0]
    · push Not at hc
      by_contra hno
      push Not at hno
      have hneg : ∀ v : V, s v < 0 := by
        intro v
        by_contra hv
        push Not at hv
        have : c ^ 2 ≤ (s v - c) ^ 2 := by nlinarith
        exact (hno v).not_ge this
      have hw0 : ∀ v : V, w v = 0 := by
        intro v
        by_contra hv
        have hwp : 0 < w v := lt_of_le_of_ne (hw v) (Ne.symm hv)
        have hlt : (∑ u : V, w u * s u) < 0 := by
          refine (Finset.sum_lt_sum (s := Finset.univ)
            (f := fun u => w u * s u) (g := fun _ => (0 : ℝ))
            (fun u _ => mul_nonpos_of_nonneg_of_nonpos (hw u) (hneg u).le)
            ⟨v, Finset.mem_univ v, mul_neg_of_pos_of_neg hwp (hneg v)⟩).trans_eq (by simp)
        linarith
      let v0 : V := Classical.arbitrary V
      have hs0 : s v0 = 0 := by
        dsimp only [s]; simp [hw0]
      linarith [hneg v0]
  obtain ⟨j, hj⟩ := hex
  have hsum_sq : c ^ 2 ≤ ∑ v : V, (s v - c) ^ 2 :=
    le_trans hj (Finset.single_le_sum (fun v _ => sq_nonneg (s v - c)) (Finset.mem_univ j))
  unfold mquadShift
  change 0 ≤ 2 * (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
      2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) + (∑ v : V, (s v - c) ^ 2) - c ^ 2
  linarith

/-- Free arcs of a tournament `T`: arcs `u → v` not lying in any directed 3-cycle. -/
def freeArc {V : Type*} (T : V → V → Prop) (u v : V) : Prop :=
  T u v ∧ ¬ ∃ z : V, T v z ∧ T z u

/-- On any finite tournament `T`, `mquadShift T w c = ∑ (s_v - c)² - c² - 2 ∑_{freeArc T u v} w u * w v`. -/
private lemma tournament_mquadShift_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (w : V → ℝ) (c : ℝ) :
    mquadShift T w c =
      (∑ v : V, ((∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x) - c) ^ 2) - c ^ 2 -
      2 * ∑ u : V, ∑ v : V,
        haveI := Classical.propDecidable (freeArc T u v)
        if freeArc T u v then w u * w v else 0 := by
  classical
  have hdiff : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) -
      (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
      - ∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0 := by
    have h1 : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) =
        ∑ v : V, ∑ u : V, if T v u ∧ ∃ z, T u z ∧ T z v then w v * w u else 0 := by
      have hf1 : ∀ u : V, (∑ v ∈ exactSecondN T u, w u * w v) =
          ∑ v : V, if v ∈ exactSecondN T u then w u * w v else 0 := fun u => by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
      simp_rw [hf1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      have hiff : v ∈ exactSecondN T u ↔ T v u ∧ ∃ z, T u z ∧ T z v := by
        rw [mem_exactSecondN]
        constructor
        · rintro ⟨hne, hnot, z, huz, hzv⟩
          refine ⟨?_, z, huz, hzv⟩
          rcases htot u v hne.symm with h | h
          · exact absurd h hnot
          · exact h
        · rintro ⟨hvu, z, huz, hzv⟩
          exact ⟨fun h => hirr u (h ▸ hvu), fun huv => hasym v u hvu huv, z, huz, hzv⟩
      by_cases h : v ∈ exactSecondN T u
      · simp only [h, hiff.mp h, and_self, ↓reduceIte]; ring
      · simp only [h, mt hiff.mpr h, ↓reduceIte]
    have h2 : (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
        ∑ u : V, ∑ v : V, if T u v then w u * w v else 0 := by
      refine Finset.sum_congr rfl fun u _ => sum_outN_eq T u _
    rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : T u v
    · by_cases hcy : ∃ z, T v z ∧ T z u
      · simp [freeArc, huv, hcy]
      · simp [freeArc, huv, hcy]
    · simp [freeArc, huv]
  unfold mquadShift
  linarith

/-- On any finite tournament `T`, if `freeArc T u v` and `w ≥ 0`, then `s u - s v ≥ w u + w v`. -/
private lemma tournament_freeArc_score_diff {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z) {u v : V} (hfree : freeArc T u v) :
    w u + w v ≤ ((∑ y ∈ outN T u, w y) - ∑ x ∈ inN T u, w x) -
      ((∑ y ∈ outN T v, w y) - ∑ x ∈ inN T v, w x) := by
  have huv : T u v := hfree.1
  have hne : u ≠ v := fun h => hirr u (h ▸ huv)
  have hvu : ¬ T v u := hasym u v huv
  have hsc : ∀ a : V, ((∑ y ∈ outN T a, w y) - ∑ x ∈ inN T a, w x) =
      ∑ z : V, ((if T a z then w z else 0) - (if T z a then w z else 0)) := fun a => by
    rw [sum_outN_eq, sum_inN_eq, Finset.sum_sub_distrib]
  rw [hsc u, hsc v, ← Finset.sum_sub_distrib]
  let g : V → ℝ := fun z =>
    ((if T u z then w z else 0) - (if T z u then w z else 0)) -
    ((if T v z then w z else 0) - (if T z v then w z else 0))
  change w u + w v ≤ ∑ z : V, g z
  have hgu : g u = w u := by simp [g, hirr u, huv, hvu]
  have hgv : g v = w v := by simp [g, hirr v, huv, hvu]
  have hgnn : ∀ z : V, 0 ≤ g z := by
    intro z
    by_cases hzu : z = u
    · subst hzu; rw [hgu]; exact hw z
    by_cases hzv : z = v
    · subst hzv; rw [hgv]; exact hw z
    have hnot_cyc : ¬ (T v z ∧ T z u) := fun hc => hfree.2 ⟨z, hc⟩
    rcases htot u z (Ne.symm hzu) with huz | hzu'
    · rcases htot v z (Ne.symm hzv) with hvz | hzv'
      · simp [g, huz, hasym u z huz, hvz, hasym v z hvz]
      · simp only [g, huz, hasym u z huz, hasym z v hzv', hzv', ↓reduceIte, sub_zero, zero_sub,
          sub_neg_eq_add]
        linarith [hw z]
    · rcases htot v z (Ne.symm hzv) with hvz | hzv'
      · exact absurd ⟨hvz, hzu'⟩ hnot_cyc
      · simp [g, hasym z u hzu', hzu', hasym z v hzv', hzv']
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hgnn z)
  rw [Finset.sum_pair hne, hgu, hgv] at hle
  exact hle

/-- **Unconditional `mquadShift ≥ 0` on Every 3-Cycle-Covered Tournament (`F(T) = ∅`):**
    Covers `C_3`, all regular tournaments, and any tournament where every arc lies in a 3-cycle. -/
theorem mquadShift_of_threeCycleCovered_tournament {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (hcov : ∀ u v, T u v → ∃ z, T v z ∧ T z u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  classical
  have hno : ∀ u v : V, ¬ freeArc T u v := fun u v h => h.2 (hcov u v h.1)
  have heq := tournament_mquadShift_eq T hirr hasym htot w c
  have hzero : (∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [hno u v]
  have hE : (∑ u : V, ∑ v ∈ outN T u, w u * w v) ≤ ∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v := by
    have h0 := tournament_mquadShift_eq T hirr hasym htot w 0
    rw [hzero] at h0
    unfold mquadShift at h0
    linarith
  exact mquadShift_of_conjectureE_nonneg T w hw c hE

/-- Helper: universal single-pair algebraic bound for Case 3 of the free-arc matching theorem. -/
private lemma pair_shift_factorization {su sv wu wv c : ℝ}
    (hwu : 0 < wu) (hwv : 0 < wv) (hdiff : wu + wv ≤ su - sv)
    (hsum_pos : 0 < su + sv) (hwsum : wu * su + wv * sv ≤ 0) :
    0 ≤ (su - c) ^ 2 + (sv - c) ^ 2 - c ^ 2 - 2 * (wu * wv) := by
  have hsu : 0 < su := by linarith
  have ht_pos : 0 < -sv := by nlinarith
  let t : ℝ := -sv
  have hsu_gt_t : t < su := by dsimp only [t]; linarith
  have hadd : wu + wv ≤ su + t := by dsimp only [t]; linarith
  have hbal : wu * su ≤ wv * t := by dsimp only [t]; linarith
  have hw_lt : wu < wv := by nlinarith
  have hfac : su * t * (wu + wv) ^ 2 - wu * wv * (su + t) ^ 2 =
      (wv * t - wu * su) * (wv * su - wu * t) := by ring
  have hprod_nonneg : 0 ≤ (wv * t - wu * su) * (wv * su - wu * t) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hst_ge : wu * wv ≤ su * t := by
    have h1 : wu * wv * (wu + wv) ^ 2 ≤ wu * wv * (su + t) ^ 2 := by
      have hsq : (wu + wv) ^ 2 ≤ (su + t) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hwu.le hwv.le)
    have h2 : wu * wv * (wu + wv) ^ 2 ≤ su * t * (wu + wv) ^ 2 := by linarith
    have hpos : 0 < (wu + wv) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hid : (su - c) ^ 2 + (sv - c) ^ 2 - c ^ 2 - 2 * (wu * wv) =
      (su + sv - c) ^ 2 + 2 * (su * t - wu * wv) := by dsimp only [t]; ring
  rw [hid]
  linarith [sq_nonneg (su + sv - c)]

/-- Core `0 ≤ c` proof of `mquadShift_tournament_of_freeArc_matching`. -/
private lemma mquadShift_tournament_of_freeArc_matching_nonneg_c
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (M : Finset (V × V))
    (hM_free : ∀ p ∈ M, freeArc T p.1 p.2)
    (hM_cov : ∀ u v, freeArc T u v → (u, v) ∈ M)
    (hM_disj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ mquadShift T w c := by
  classical
  let s : V → ℝ := fun v => (∑ y ∈ outN T v, w y) - ∑ x ∈ inN T v, w x
  have hdiff : ∀ p ∈ M, w p.1 + w p.2 ≤ s p.1 - s p.2 := fun p hp =>
    tournament_freeArc_score_diff T hirr hasym htot w hw (hM_free p hp)
  have hne_pair : ∀ p ∈ M, p.1 ≠ p.2 := fun p hp h => hirr p.1 (h ▸ (hM_free p hp).1)
  let U : Finset V := M.biUnion fun p => ({p.1, p.2} : Finset V)
  have hpw_disj : (M : Set (V × V)).PairwiseDisjoint (fun p => ({p.1, p.2} : Finset V)) := by
    intro p hp q hq hpq
    have hd := hM_disj p hp q hq hpq
    change Disjoint ({p.1, p.2} : Finset V) ({q.1, q.2} : Finset V)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hd.1 h
    · exact hd.2.1 h
    · exact hd.2.2.1 h
    · exact hd.2.2.2 h
  have hsum_split : ∀ f : V → ℝ,
      (∑ v : V, f v) = (∑ v ∈ Finset.univ \ U, f v) + ∑ p ∈ M, (f p.1 + f p.2) := by
    intro f
    rw [← Finset.sum_sdiff (Finset.subset_univ U)]
    congr 1
    rw [Finset.sum_biUnion hpw_disj]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_pair (hne_pair p hp)
  have hF_sum : (∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0) =
      ∑ p ∈ M, w p.1 * w p.2 := by
    rw [← Fintype.sum_prod_type']
    have h1 : (∑ p : V × V, if freeArc T p.1 p.2 then w p.1 * w p.2 else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V => freeArc T p.1 p.2), w p.1 * w p.2 := by
      rw [Finset.sum_filter]
    rw [h1]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hM_cov u v h, fun h => hM_free (u, v) h⟩
  have hbase : mquadShift T w c =
      (∑ v ∈ Finset.univ \ U, (s v - c) ^ 2) +
      (∑ p ∈ M, ((s p.1 - c) ^ 2 + (s p.2 - c) ^ 2 - 2 * (w p.1 * w p.2))) - c ^ 2 := by
    rw [tournament_mquadShift_eq T hirr hasym htot w c, hF_sum]
    change (∑ v : V, (s v - c) ^ 2) - c ^ 2 - 2 * ∑ p ∈ M, w p.1 * w p.2 = _
    rw [hsum_split (fun v => (s v - c) ^ 2), Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hbase]
  let pm : V × V → ℝ := fun p => (s p.1 - c) ^ 2 + (s p.2 - c) ^ 2 - 2 * (w p.1 * w p.2)
  have hpm_nn : ∀ p ∈ M, 0 ≤ pm p := fun p hp => by
    have hd := hdiff p hp
    have hid : pm p = ((s p.1 + s p.2 - 2 * c) ^ 2 + (s p.1 - s p.2) ^ 2 - 4 * (w p.1 * w p.2)) / 2 := by
      dsimp only [pm]; ring
    rw [hid]
    have hsq1 : (w p.1 + w p.2) ^ 2 ≤ (s p.1 - s p.2) ^ 2 := by
      have hwsum : 0 ≤ w p.1 + w p.2 := add_nonneg (hw p.1) (hw p.2)
      nlinarith
    nlinarith [sq_nonneg (s p.1 + s p.2 - 2 * c), sq_nonneg (w p.1 - w p.2)]
  -- Case 1: some unmatched vertex has `s z ≤ 0`
  by_cases hC1 : ∃ z ∈ Finset.univ \ U, s z ≤ 0
  · obtain ⟨z, hz, hsz⟩ := hC1
    have hzc : c ^ 2 ≤ (s z - c) ^ 2 := by nlinarith
    have h1 : c ^ 2 ≤ ∑ v ∈ Finset.univ \ U, (s v - c) ^ 2 :=
      le_trans hzc (Finset.single_le_sum (fun v _ => sq_nonneg (s v - c)) hz)
    have h2 : 0 ≤ ∑ p ∈ M, pm p := Finset.sum_nonneg hpm_nn
    linarith
  -- Case 2: some matched pair has `s p.1 + s p.2 ≤ 0`
  by_cases hC2 : ∃ p ∈ M, s p.1 + s p.2 ≤ 0
  · obtain ⟨p, hp, hsp⟩ := hC2
    have hd := hdiff p hp
    have hpc : c ^ 2 ≤ pm p := by
      have hid : pm p - c ^ 2 =
          ((s p.1 + s p.2 - 2 * c) ^ 2 - 2 * c ^ 2 + (s p.1 - s p.2) ^ 2 - 4 * (w p.1 * w p.2)) / 2 := by
        dsimp only [pm]; ring
      have hsq1 : (w p.1 + w p.2) ^ 2 ≤ (s p.1 - s p.2) ^ 2 := by
        have hwsum : 0 ≤ w p.1 + w p.2 := add_nonneg (hw p.1) (hw p.2)
        nlinarith
      have hsq2 : 4 * c ^ 2 ≤ (s p.1 + s p.2 - 2 * c) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (w p.1 - w p.2)]
    have h1 : 0 ≤ ∑ v ∈ Finset.univ \ U, (s v - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : c ^ 2 ≤ ∑ q ∈ M, pm q := le_trans hpc (Finset.single_le_sum hpm_nn hp)
    linarith
  -- Case 3: every unmatched `z` has `0 < s z` and every pair has `0 < s p.1 + s p.2`
  push Not at hC1 hC2
  -- Subcase 3a: some pair has `s p.2 ≤ 0` and `(w p.1 = 0 ∨ w p.2 = 0)`
  by_cases h3a : ∃ p ∈ M, s p.2 ≤ 0 ∧ (w p.1 = 0 ∨ w p.2 = 0)
  · obtain ⟨p, hp, hsp2, hw0⟩ := h3a
    have hprod0 : w p.1 * w p.2 = 0 := by rcases hw0 with h | h <;> simp [h]
    have hpc : c ^ 2 ≤ pm p := by
      dsimp only [pm]; rw [hprod0]; nlinarith [sq_nonneg (s p.1 - c)]
    have h1 : 0 ≤ ∑ v ∈ Finset.univ \ U, (s v - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : c ^ 2 ≤ ∑ q ∈ M, pm q := le_trans hpc (Finset.single_le_sum hpm_nn hp)
    linarith
  -- Subcase 3b: some pair has `0 < w p.1 ∧ 0 < w p.2 ∧ w p.1 * s p.1 + w p.2 * s p.2 ≤ 0`
  by_cases h3b : ∃ p ∈ M, 0 < w p.1 ∧ 0 < w p.2 ∧ w p.1 * s p.1 + w p.2 * s p.2 ≤ 0
  · obtain ⟨p, hp, hwu, hwv, hwsum⟩ := h3b
    have hpc : c ^ 2 ≤ pm p := by
      have hf := pair_shift_factorization (c := c) hwu hwv (hdiff p hp) (hC2 p hp) hwsum
      dsimp only [pm]; linarith
    have h1 : 0 ≤ ∑ v ∈ Finset.univ \ U, (s v - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : c ^ 2 ≤ ∑ q ∈ M, pm q := le_trans hpc (Finset.single_le_sum hpm_nn hp)
    linarith
  -- Otherwise derive contradiction from `∑ w_v s_v = 0`
  push Not at h3a h3b
  exfalso
  have hskew : (∑ v : V, w v * s v) = 0 := sum_weight_mul_score_eq_zero T w
  rw [hsum_split (fun v => w v * s v)] at hskew
  have hall_pair_nn : ∀ p ∈ M, 0 ≤ w p.1 * s p.1 + w p.2 * s p.2 := by
    intro p hp
    by_cases hw1 : w p.1 = 0
    · by_cases hs2 : s p.2 ≤ 0
      · exact absurd hw1 (h3a p hp hs2).1
      · push Not at hs2; rw [hw1, zero_mul, zero_add]; exact mul_nonneg (hw p.2) hs2.le
    · by_cases hw2 : w p.2 = 0
      · by_cases hs2 : s p.2 ≤ 0
        · exact absurd hw2 (h3a p hp hs2).2
        · push Not at hs2
          have hs1 : 0 < s p.1 := by linarith [hdiff p hp, hw p.1, hw p.2]
          rw [hw2, zero_mul, add_zero]; exact mul_nonneg (hw p.1) hs1.le
      · exact (h3b p hp (lt_of_le_of_ne (hw p.1) (Ne.symm hw1))
          (lt_of_le_of_ne (hw p.2) (Ne.symm hw2))).le
  have hall_z_nn : ∀ z ∈ Finset.univ \ U, 0 ≤ w z * s z := fun z hz =>
    mul_nonneg (hw z) (hC1 z hz).le
  have hsum_z_zero : (∑ z ∈ Finset.univ \ U, w z * s z) = 0 := by
    have h1 := Finset.sum_nonneg hall_z_nn
    have h2 := Finset.sum_nonneg hall_pair_nn
    linarith
  have hsum_p_zero : (∑ p ∈ M, (w p.1 * s p.1 + w p.2 * s p.2)) = 0 := by
    have h1 := Finset.sum_nonneg hall_z_nn
    have h2 := Finset.sum_nonneg hall_pair_nn
    linarith
  have hw_zero : ∀ v : V, w v = 0 := by
    intro v
    by_cases hvU : v ∈ U
    · simp only [U, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hvU
      obtain ⟨p, hp, hvp⟩ := hvU
      have hp0 : w p.1 * s p.1 + w p.2 * s p.2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hall_pair_nn).mp hsum_p_zero p hp
      have hnot_both : ¬ (0 < w p.1 ∧ 0 < w p.2) := fun ⟨h1, h2⟩ =>
        (h3b p hp h1 h2).ne' hp0
      have hw_or : w p.1 = 0 ∨ w p.2 = 0 := by
        by_contra h
        push Not at h
        exact hnot_both ⟨lt_of_le_of_ne (hw p.1) (Ne.symm h.1),
          lt_of_le_of_ne (hw p.2) (Ne.symm h.2)⟩
      have hs2 : 0 < s p.2 := by
        by_contra h
        push Not at h
        rcases hw_or with h1 | h2
        · exact (h3a p hp h).1 h1
        · exact (h3a p hp h).2 h2
      have hs1 : 0 < s p.1 := by linarith [hdiff p hp, hw p.1, hw p.2]
      have hw1 : w p.1 = 0 := by nlinarith [hw p.1, hw p.2]
      have hw2 : w p.2 = 0 := by nlinarith [hw p.1, hw p.2]
      rcases hvp with rfl | rfl <;> assumption
    · have hv_mem : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩
      have hv0 : w v * s v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hall_z_nn).mp hsum_z_zero v hv_mem
      have hsv : 0 < s v := hC1 v hv_mem
      nlinarith
  let v0 : V := Classical.arbitrary V
  have hs0 : ∀ v : V, s v = 0 := fun v => by dsimp only [s]; simp [hw_zero]
  by_cases hv0U : v0 ∈ U
  · simp only [U, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv0U
    obtain ⟨p, hp, _⟩ := hv0U
    have := hC2 p hp
    rw [hs0 p.1, hs0 p.2] at this
    linarith
  · have := hC1 v0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v0, hv0U⟩)
    rw [hs0 v0] at this
    linarith

/-- **Universal Tournament Free-Arc Matching Theorem for `mquadShift` (Arbitrary Order `n`):**
    If the free arcs of a finite tournament `T` are pairwise vertex-disjoint (e.g., `|F(T)| ≤ 1`),
    then `0 ≤ mquadShift T w c` for ALL `w ≥ 0` and ALL `c ∈ ℝ`. -/
theorem mquadShift_tournament_of_freeArc_matching
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (M : Finset (V × V))
    (hM_free : ∀ p ∈ M, freeArc T p.1 p.2)
    (hM_cov : ∀ u v, freeArc T u v → (u, v) ∈ M)
    (hM_disj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  by_cases hc : 0 ≤ c
  · exact mquadShift_tournament_of_freeArc_matching_nonneg_c T hirr hasym htot M
      hM_free hM_cov hM_disj w hw hc
  · push Not at hc
    rw [← mquadShift_revAdj T w c]
    have hnc : 0 ≤ -c := by linarith
    have hirr' : ∀ v, ¬ revAdj T v v := fun v h => hirr v h
    have hasym' : ∀ u v, revAdj T u v → ¬ revAdj T v u := fun u v h1 h2 => hasym v u h1 h2
    have htot' : ∀ u v, u ≠ v → revAdj T u v ∨ revAdj T v u := fun u v hne =>
      (htot u v hne).symm
    let M' : Finset (V × V) := M.image Prod.swap
    have hfree_rev : ∀ u v, freeArc (revAdj T) u v ↔ freeArc T v u := fun u v => by
      simp only [freeArc, revAdj]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨z, h3, h4⟩ => h2 ⟨z, h4, h3⟩⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun ⟨z, h3, h4⟩ => h2 ⟨z, h4, h3⟩⟩⟩
    have hM'_free : ∀ p ∈ M', freeArc (revAdj T) p.1 p.2 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (hfree_rev q.2 q.1).mpr (hM_free q hq)
    have hM'_cov : ∀ u v, freeArc (revAdj T) u v → (u, v) ∈ M' := by
      intro u v huv
      exact Finset.mem_image.mpr ⟨(v, u), hM_cov v u ((hfree_rev u v).mp huv), rfl⟩
    have hM'_disj : ∀ p ∈ M', ∀ q ∈ M', p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
      intro p hp q hq hpq
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hne0 : p0 ≠ q0 := fun h => hpq (by rw [h])
      have hd := hM_disj p0 hp0 q0 hq0 hne0
      exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩
    exact mquadShift_tournament_of_freeArc_matching_nonneg_c (revAdj T) hirr' hasym' htot' M'
      hM'_free hM'_cov hM'_disj w hw hnc

/-- Corollary: `0 ≤ mquadShift T w c` for EVERY finite tournament `T` with at most one free arc. -/
theorem mquadShift_tournament_of_atMostOne_freeArc
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (u₀ v₀ : V) (hfree_u₀v₀ : freeArc T u₀ v₀)
    (huniq : ∀ u v, freeArc T u v → u = u₀ ∧ v = v₀)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  refine mquadShift_tournament_of_freeArc_matching T hirr hasym htot {(u₀, v₀)} ?_ ?_ ?_ w hw c
  · intro p hp
    rw [Finset.mem_singleton.mp hp]; exact hfree_u₀v₀
  · intro u v huv
    obtain ⟨rfl, rfl⟩ := huniq u v huv
    exact Finset.mem_singleton_self _
  · intro p hp q hq hpq
    rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq] at hpq
    exact absurd rfl hpq

/-- Boolean adjacency matrix of the unique `|F| = 3` prime 5-tournament (whose free-arc poset
    is the `N`-poset `3 → 1, 3 → 2, 4 → 2`). -/
def primeNPoset5Bool : Fin 5 → Fin 5 → Bool
  | 0, 2 | 0, 4 | 1, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 | 4, 1 | 4, 2 | 4, 3 => true
  | _, _ => false

/-- The unique `|F| = 3` prime 5-tournament (whose free-arc poset is the `N`-poset
    `3 → 1, 3 → 2, 4 → 2`). -/
def primeNPoset5 (i j : Fin 5) : Prop := primeNPoset5Bool i j = true

instance : DecidableRel primeNPoset5 := fun i j => by
  unfold primeNPoset5; infer_instance

/-- **Exact Rational SOS Closure of the Prime `N`-Poset 5-Tournament (`mquadShift ≥ 0`):**
    Holds for ALL signed weights `w : Fin 5 → ℝ` and ALL `c ∈ ℝ` via an explicit 6-square LDLᵀ
    certificate. Together with modular substitution, 3-cycle-covered closure, and single-free-arc
    closure, this settles `mquadShift ≥ 0` on every tournament of order `≤ 5`. -/
theorem mquadShift_prime_Nposet_five (w : Fin 5 → ℝ) (c : ℝ) :
    0 ≤ mquadShift primeNPoset5 w c := by
  have hirr : ∀ v : Fin 5, ¬ primeNPoset5 v v := by decide
  have hasym : ∀ u v : Fin 5, primeNPoset5 u v → ¬ primeNPoset5 v u := by decide
  have htot : ∀ u v : Fin 5, u ≠ v → primeNPoset5 u v ∨ primeNPoset5 v u := by decide
  have hF : ∀ u v : Fin 5,
      freeArc primeNPoset5 u v ↔ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) := by
    intro u v
    unfold freeArc
    revert u v
    decide
  have ho0 : outN primeNPoset5 0 = {2, 4} := by decide
  have ho1 : outN primeNPoset5 1 = {0} := by decide
  have ho2 : outN primeNPoset5 2 = {1} := by decide
  have ho3 : outN primeNPoset5 3 = {0, 1, 2} := by decide
  have ho4 : outN primeNPoset5 4 = {1, 2, 3} := by decide
  have hi0 : inN primeNPoset5 0 = {1, 3} := by decide
  have hi1 : inN primeNPoset5 1 = {2, 3, 4} := by decide
  have hi2 : inN primeNPoset5 2 = {0, 3, 4} := by decide
  have hi3 : inN primeNPoset5 3 = {4} := by decide
  have hi4 : inN primeNPoset5 4 = {0} := by decide
  rw [tournament_mquadShift_eq primeNPoset5 hirr hasym htot w c]
  have hF_sum : (∑ u : Fin 5, ∑ v : Fin 5,
      haveI := Classical.propDecidable (freeArc primeNPoset5 u v)
      if freeArc primeNPoset5 u v then w u * w v else 0) =
      w 3 * w 1 + w 3 * w 2 + w 4 * w 2 := by
    have h1 : ∀ u v : Fin 5,
        (haveI := Classical.propDecidable (freeArc primeNPoset5 u v)
         if freeArc primeNPoset5 u v then w u * w v else 0) =
        if (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) then w u * w v else 0 := by
      intro u v
      by_cases h : freeArc primeNPoset5 u v
      · simp [h, (hF u v).mp h]
      · simp [h, mt (hF u v).mpr h]
    simp_rw [h1]
    simp [Fin.sum_univ_five]
  rw [hF_sum, Fin.sum_univ_five]
  simp only [ho0, ho1, ho2, ho3, ho4, hi0, hi1, hi2, hi3, hi4,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  have hsos :
      ((w 2 + w 4) - (w 1 + w 3) - c) ^ 2 +
      (w 0 - (w 2 + (w 3 + w 4)) - c) ^ 2 +
      (w 1 - (w 0 + (w 3 + w 4)) - c) ^ 2 +
      ((w 0 + (w 1 + w 2)) - w 4 - c) ^ 2 +
      ((w 1 + (w 2 + w 3)) - w 0 - c) ^ 2 - c ^ 2 -
      2 * (w 3 * w 1 + w 3 * w 2 + w 4 * w 2) =
      4 * (w 0 - w 1 / 4 - w 2 / 4 - w 3 / 4 - w 4 / 4) ^ 2 +
      (15 / 4) * (-8 * c / 15 + w 1 + w 2 / 5 - w 3 / 15 - 13 * w 4 / 15) ^ 2 +
      (18 / 5) * (-4 * c / 9 + w 2 - w 3 / 18 + w 4 / 9) ^ 2 +
      (67 / 18) * (32 * c / 67 + w 3 + 10 * w 4 / 67) ^ 2 +
      (54 / 67) * (2 * c / 9 + w 4) ^ 2 +
      (4 / 3) * c ^ 2 := by ring
  rw [hsos]
  positivity

/-! #### Section 14B: `QBQ` / `normUsqShift` / `POS-NORM-USQ(q)` Unification & All-`q` Literal `CH` Bridges -/

/-- Shifted quadratic `QBQ` / `NORM-USQ(q)` functional:
    `∑_u (t - q (A w)_u)² - t² + (∑ w)² - ∑ w²`. -/
def normUsqShift {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- **Direct 3-Line All-`q` Literal `CH` Bridge from `normUsqShift` (Zero `max(·, 0)`, Zero Source Clone):**
    For EVERY `q ≥ 3, r ≥ 1`, if `0 ≤ normUsqShift q O.adjTrim 1 (q * r)` then `False`. -/
theorem LeastLiteralCHCounterexample.false_of_normUsqShift {q r n : ℕ}
    (O : LeastLiteralCHCounterexample q r n)
    (h : 0 ≤ normUsqShift q O.adjTrim (fun _ => 1) ((q * r : ℕ) : ℝ)) :
    False := by
  unfold normUsqShift at h
  dsimp only at h
  have hout : ∀ u : Fin n, (∑ _v ∈ outN O.adjTrim u, (1 : ℝ)) = (r : ℝ) := fun u => by
    simp [O.hreg_trim u]
  have hzero : (∑ u : Fin n, (((q * r : ℕ) : ℝ) - (q : ℝ) * ∑ v ∈ outN O.adjTrim u, (1 : ℝ)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hout u, Nat.cast_mul, sub_self, zero_pow (by decide)]
  rw [hzero] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_pow] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast O.hn
  have hnq : (n : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast O.hnq
  nlinarith

/-- **Direct 3-Line All-`q` Literal `CH` Bridge from `POS-NORM-USQ(q)`:**
    If `∑_u max(W - q (A w)_u, 0)² ≥ ∑_u w_u²` on `O.adj` at `w = 1`, then `False`. -/
theorem LeastLiteralCHCounterexample.false_of_posNormUsq {q r n : ℕ}
    (O : LeastLiteralCHCounterexample q r n)
    (h : (∑ _u : Fin n, ((1 : ℝ) ^ 2)) ≤
      ∑ u : Fin n, (max ((∑ _v : Fin n, (1 : ℝ)) - (q : ℝ) * ∑ _v ∈ outN O.adj u, (1 : ℝ)) 0) ^ 2) :
    False := by
  have hzero : (∑ u : Fin n,
      (max ((∑ v : Fin n, (1 : ℝ)) - (q : ℝ) * ∑ v ∈ outN O.adj u, (1 : ℝ)) 0) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hdeg : (r : ℝ) ≤ ((outN O.adj u).card : ℝ) := by exact_mod_cast O.hdeg u
    have hnq : (n : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast O.hnq
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hle : (n : ℝ) - (q : ℝ) * ((outN O.adj u).card : ℝ) ≤ 0 := by nlinarith
    have hsum1 : (∑ _v : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
    have hsum2 : (∑ _v ∈ outN O.adj u, (1 : ℝ)) = ((outN O.adj u).card : ℝ) := by simp
    rw [hsum1, hsum2, max_eq_right hle, zero_pow (by decide)]
  rw [hzero] at h
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast O.hn
  linarith

/-- **Exact Modular Substitution Identity for `normUsqShift` (All `q`, All Loopless Bases):**
    `normUsqShift q (D₀[x₀ ← H]) w t = normUsqShift q D₀ w₀ t + normUsqShift q H wH (t - q (A₀ w₀)_{x₀})`. -/
theorem normUsqShift_subst_eq {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] (q : ℕ)
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (t : ℝ) :
    normUsqShift q (substAdj D₀ x₀ H) w t =
      normUsqShift q D₀ (substWeight x₀ w) t +
      normUsqShift q H (fun a => w (Sum.inr a))
        (t - (q : ℝ) * ∑ y ∈ outN D₀ x₀, substWeight x₀ w y) := by
  classical
  let D := substAdj D₀ x₀ H
  let w₀ := substWeight x₀ w
  let wH : U → ℝ := fun a => w (Sum.inr a)
  let WH : ℝ := ∑ a : U, wH a
  have hw₀_x : w₀ x₀ = WH := by simp [w₀, substWeight, WH, wH]
  have hw₀_ne : ∀ u : {u : V₀ // u ≠ x₀}, w₀ u.1 = w (Sum.inl u) := fun u => by
    simp [w₀, substWeight, u.2]
  have hout_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ y ∈ outN D (Sum.inl u), w y) = ∑ y ∈ outN D₀ u.1, w₀ y := by
    intro u
    rw [sum_outN_eq D, sum_outN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ u.1 v then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases hux : D₀ u.1 x₀
      · simp [hux, hw₀_x, WH, wH]
      · simp [hux]
  have hout_inr : ∀ a : U,
      (∑ y ∈ outN D (Sum.inr a), w y) =
        (∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b := by
    intro a
    rw [sum_outN_eq D, sum_outN_eq D₀, sum_outN_eq H, Fintype.sum_sum_type]
    dsimp only [D, substAdj]
    congr 1
    rw [← sum_ne_add_at x₀ (fun v => if D₀ x₀ v then w₀ v else 0)]
    simp only [hirr_x₀, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  have hW_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, w u) = ∑ v : V₀, w₀ v := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ w₀, hw₀_x]
    congr 1
    refine Finset.sum_congr rfl fun u _ => (hw₀_ne u).symm
  have hW2_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (w u) ^ 2) =
      (∑ v : V₀, (w₀ v) ^ 2) - WH ^ 2 + ∑ a : U, (wH a) ^ 2 := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ (fun v => (w₀ v) ^ 2), hw₀_x]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (w (Sum.inl u)) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (w₀ u.1) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hw₀_ne u]
    rw [h1]; dsimp only [wH]; ring
  have hsq_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
      (∑ v : V₀, (t - (q : ℝ) * ∑ y ∈ outN D₀ v, w₀ y) ^ 2) -
      (t - (q : ℝ) * ∑ y ∈ outN D₀ x₀, w₀ y) ^ 2 +
      ∑ a : U, ((t - (q : ℝ) * ∑ y ∈ outN D₀ x₀, w₀ y) - (q : ℝ) * ∑ b ∈ outN H a, wH b) ^ 2 := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ (fun v => (t - (q : ℝ) * ∑ y ∈ outN D₀ v, w₀ y) ^ 2)]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (t - (q : ℝ) * ∑ v ∈ outN D (Sum.inl u), w v) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (t - (q : ℝ) * ∑ y ∈ outN D₀ u.1, w₀ y) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hout_inl u]
    have h2 : (∑ a : U, (t - (q : ℝ) * ∑ v ∈ outN D (Sum.inr a), w v) ^ 2) =
        ∑ a : U, ((t - (q : ℝ) * ∑ y ∈ outN D₀ x₀, w₀ y) - (q : ℝ) * ∑ b ∈ outN H a, wH b) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [hout_inr a]; ring
    rw [h1, h2]; ring
  unfold normUsqShift
  change (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
      (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, w u) ^ 2 - (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (w u) ^ 2) = _
  rw [hsq_eq, hW_eq, hW2_eq]
  dsimp only [w₀, wH, WH]
  ring

/-- **Unconditional All-`q` Tight Cycle Theorem for `normUsqShift`:**
    On the directed `(q + 1)`-cycle `C_{q+1}` (for EVERY `q ≥ 1`), `0 ≤ normUsqShift q C_{q+1} w t`
    for ALL signed `w : Fin (q + 1) → ℝ` and ALL `t : ℝ`. -/
theorem normUsqShift_cycle_q_plus_one {q : ℕ} (hq : 1 ≤ q) (w : Fin (q + 1) → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q (fun i j : Fin (q + 1) => j = ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩) w t := by
  let succF : Fin (q + 1) → Fin (q + 1) :=
    fun i => ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
  let C : Fin (q + 1) → Fin (q + 1) → Prop := fun i j => j = succF i
  have hbij : Function.Bijective succF := by
    refine (Fintype.bijective_iff_injective_and_card succF).mpr ⟨?_, rfl⟩
    intro i j hij
    have hv : (i.val + 1) % (q + 1) = (j.val + 1) % (q + 1) := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val + 1 < q + 1 <;> by_cases hj : j.val + 1 < q + 1
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
    · have hj' : j.val + 1 = q + 1 := by omega
      rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
    · have hi' : i.val + 1 = q + 1 := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
    · omega
  have hout : ∀ i : Fin (q + 1), (∑ v ∈ outN C i, w v) = w (succF i) := fun i => by
    have hset : outN C i = {succF i} := by
      ext j; simp [outN, C]
    rw [hset, Finset.sum_singleton]
  have hsum_w : (∑ i : Fin (q + 1), w (succF i)) = ∑ i : Fin (q + 1), w i :=
    Fintype.sum_bijective succF hbij _ _ (fun _ => rfl)
  have hsum_w2 : (∑ i : Fin (q + 1), (w (succF i)) ^ 2) = ∑ i : Fin (q + 1), (w i) ^ 2 :=
    Fintype.sum_bijective succF hbij _ _ (fun _ => rfl)
  let W : ℝ := ∑ i : Fin (q + 1), w i
  let S2 : ℝ := ∑ i : Fin (q + 1), (w i) ^ 2
  have hexpand : normUsqShift q C w t =
      (q : ℝ) * (t - W) ^ 2 + ((q : ℝ) - 1) * (((q : ℝ) + 1) * S2 - W ^ 2) := by
    unfold normUsqShift
    simp_rw [hout]
    have hsq : (∑ i : Fin (q + 1), (t - (q : ℝ) * w (succF i)) ^ 2) =
        ((q : ℝ) + 1) * t ^ 2 - 2 * (q : ℝ) * t * W + (q : ℝ) ^ 2 * S2 := by
      have hterm : ∀ i : Fin (q + 1),
          (t - (q : ℝ) * w (succF i)) ^ 2 =
            t ^ 2 - (2 * (q : ℝ) * t) * w (succF i) + (q : ℝ) ^ 2 * (w (succF i)) ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_w, hsum_w2]
      push_cast
      dsimp only [W, S2]
    rw [hsq]
    dsimp only [W, S2]
    ring
  rw [hexpand]
  have hcs : W ^ 2 ≤ ((q : ℝ) + 1) * S2 := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1), (w i - w j) ^ 2) =
        2 * (((q : ℝ) + 1) * S2 - W ^ 2) := by
      have hexp : ∀ i j : Fin (q + 1), (w i - w j) ^ 2 = (w i) ^ 2 - (2 * w i) * w j + (w j) ^ 2 :=
        fun i j => by ring
      have hcross : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1), (2 * w i) * w j) = 2 * W ^ 2 := by
        simp_rw [← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [W]
        ring
      have h1 : (∑ i : Fin (q + 1), ∑ _j : Fin (q + 1), (w i) ^ 2) = ((q : ℝ) + 1) * S2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
        rfl
      have h2 : (∑ _i : Fin (q + 1), ∑ j : Fin (q + 1), (w j) ^ 2) = ((q : ℝ) + 1) * S2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        rfl
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h1, h2, hcross]
      ring
    linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith [sq_nonneg (t - W)]

/-- **Exact `q = 3` Unification Identity (`QBQ` / `NORM-USQ(3)` ↔ `mquad`):**
    On EVERY 3-free digraph `D` and EVERY `w : V → ℝ` (with `W = ∑ w_v` and `R(u,v)` the
    distance-`≥ 3` non-edges),
    `normUsqShift 3 D w W = 2 wᵀ (N₂ - A) w + 2 wᵀ R w + ∑_u ((N₂ - 2A + Aᵀ + R) w)_u²`. -/
theorem normUsq_q3_eq_mquad_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) (w : V → ℝ) :
    let W : ℝ := ∑ v : V, w v
    let R : V → V → Prop := fun u v => u ≠ v ∧ ¬ D u v ∧ ¬ D v u ∧ v ∉ exactSecondN D u
    normUsqShift 3 D w W =
      2 * (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
      2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) +
      2 * (∑ u : V, ∑ v : V, haveI := Classical.propDecidable (R u v); if R u v then w u * w v else 0) +
      ∑ u : V, ((∑ v ∈ exactSecondN D u, w v) - 2 * (∑ v ∈ outN D u, w v) +
        (∑ v ∈ inN D u, w v) +
        (∑ v : V, haveI := Classical.propDecidable (R u v); if R u v then w v else 0)) ^ 2 := by
  classical
  intro W R
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨v, h1, u, h2, rfl⟩
  have hno3 : ∀ u v z : V, D u z → D z v → ¬ D v u := fun u v z h1 h2 h3 =>
    hf 3 (by decide) (by decide) u ⟨z, h1, v, h2, u, h3, rfl⟩
  -- Pointwise partition of `J = I + A + Aᵀ + N₂ + R` on any 3-free digraph
  have hpart : ∀ u : V,
      W - 3 * (∑ v ∈ outN D u, w v) =
        w u + ((∑ v ∈ exactSecondN D u, w v) - 2 * (∑ v ∈ outN D u, w v) +
          (∑ v ∈ inN D u, w v) + (∑ v : V, if R u v then w v else 0)) := by
    intro u
    have hW : W = w u + (∑ v ∈ outN D u, w v) + (∑ v ∈ inN D u, w v) +
        (∑ v ∈ exactSecondN D u, w v) + (∑ v : V, if R u v then w v else 0) := by
      have h1 : (∑ v ∈ outN D u, w v) = ∑ v : V, if D u v then w v else 0 := sum_outN_eq D u w
      have h2 : (∑ v ∈ inN D u, w v) = ∑ v : V, if D v u then w v else 0 := sum_inN_eq D u w
      have h3 : (∑ v ∈ exactSecondN D u, w v) = ∑ v : V, if v ∈ exactSecondN D u then w v else 0 := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
      have h0 : w u = ∑ v : V, if u = v then w v else 0 := by simp
      rw [h0, h1, h2, h3]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · subst huv
        have hnot2 : u ∉ exactSecondN D u := fun h => (mem_exactSecondN.mp h).1 rfl
        simp [hirr u, hnot2, R]
      · by_cases hduv : D u v
        · have hnot2 : v ∉ exactSecondN D u := fun h => (mem_exactSecondN.mp h).2.1 hduv
          simp [huv, hduv, hasym u v hduv, hnot2, R]
        · by_cases hdvu : D v u
          · have hnot2 : v ∉ exactSecondN D u := fun h => by
              obtain ⟨_, _, z, huz, hzv⟩ := mem_exactSecondN.mp h
              exact hno3 u v z huz hzv hdvu
            simp [huv, hduv, hdvu, hnot2, R]
          · by_cases hn2 : v ∈ exactSecondN D u
            · simp [huv, hduv, hdvu, hn2, R]
            · simp [huv, hduv, hdvu, hn2, R]
    linarith
  let g : V → ℝ := fun u =>
    (∑ v ∈ exactSecondN D u, w v) - 2 * (∑ v ∈ outN D u, w v) +
      (∑ v ∈ inN D u, w v) + (∑ v : V, if R u v then w v else 0)
  have hnorm : normUsqShift 3 D w W =
      2 * (∑ u : V, w u * g u) + ∑ u : V, (g u) ^ 2 := by
    unfold normUsqShift
    have hsq : ∀ u : V, (W - (3 : ℕ) * ∑ v ∈ outN D u, w v) ^ 2 =
        (w u) ^ 2 + 2 * (w u * g u) + (g u) ^ 2 := fun u => by
      have hp := hpart u
      push_cast
      rw [hp]
      dsimp only [g]
      ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hnorm]
  have hwg : (∑ u : V, w u * g u) =
      (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
      (∑ u : V, ∑ v ∈ outN D u, w u * w v) +
      (∑ u : V, ∑ v : V, if R u v then w u * w v else 0) := by
    have hskew : (∑ u : V, w u * ((∑ v ∈ outN D u, w v) - ∑ v ∈ inN D u, w v)) = 0 :=
      sum_weight_mul_score_eq_zero D w
    have hmul_out : ∀ u : V, w u * ∑ v ∈ outN D u, w v = ∑ v ∈ outN D u, w u * w v :=
      fun u => Finset.mul_sum _ _ _
    have hmul_n2 : ∀ u : V, w u * ∑ v ∈ exactSecondN D u, w v = ∑ v ∈ exactSecondN D u, w u * w v :=
      fun u => Finset.mul_sum _ _ _
    have hmul_R : ∀ u : V, w u * (∑ v : V, if R u v then w v else 0) =
        ∑ v : V, if R u v then w u * w v else 0 := fun u => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hterm : ∀ u : V, w u * g u =
        (∑ v ∈ exactSecondN D u, w u * w v) -
        (∑ v ∈ outN D u, w u * w v) -
        w u * ((∑ v ∈ outN D u, w v) - ∑ v ∈ inN D u, w v) +
        (∑ v : V, if R u v then w u * w v else 0) := fun u => by
      dsimp only [g]
      rw [← hmul_n2 u, ← hmul_out u, ← hmul_R u]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  rw [hwg]
  dsimp only [g]
  ring

/-! ### Part 15: Complete `Φ₂ ≥ 0` (All Oriented Graphs, All Shifts), Out-Closed / Strong-Connectivity Reduction, Extremal Rigidity, and All-Cycle Closure

Formalizes:
1. `normUsqShift_q2_nonneg`: unconditional `Φ₂(D, w, t) ≥ 0` for EVERY oriented graph `D`,
   EVERY `w ≥ 0`, and EVERY `t ∈ ℝ` (3-case elementary proof: `t ≤ 0`, `t ≥ W` via non-edge
   skew identity, and `0 < t < W` via Cauchy–Schwarz).
2. `normUsqShift_support_monotone` & `normUsqShift_outClosed_ge`: support monotonicity and
   out-closed reduction (hence any minimum-order counterexample is strongly connected and
   strictly supported).
3. `normUsqShift_extremal_diregular`, `posNormUsq_extremal_diregular`,
   `normUsqShift_extremal_spectral_gap`, `posNormUsq_extremal_spectral_gap`: extremal rigidity
   on `n = qr + 1` vertices (`Φ_q ≥ 0` — and even clipped `POS-NORM-USQ(q)` — forces every
   out-regular extremal `q`-free digraph to be `r`-diregular and satisfy `‖Ax‖₂ ≥ ‖x‖₂/q`
   for all `x ⊥ 1`).
4. `normUsqShift_cycle_ge`, `normUsqShift_arc2`, `normUsqShift_empty`: all directed `m`-cycles
   with `m ≥ q + 1`, plus modular-substitution base cases. -/

/-- Helper: Cauchy–Schwarz `(\sum a_u b_u)^2 ≤ (\sum a_u^2) (\sum b_u^2)` over a finite type. -/
private lemma sq_sum_mul_le_sum_sq_mul_sum_sq {V : Type*} [Fintype V] (a b : V → ℝ) :
    (∑ u : V, a u * b u) ^ 2 ≤ (∑ u : V, (a u) ^ 2) * (∑ u : V, (b u) ^ 2) := by
  have hnn : (0 : ℝ) ≤ ∑ u : V, ∑ v : V, (a u * b v - a v * b u) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ u : V, ∑ v : V, (a u * b v - a v * b u) ^ 2) =
      2 * ((∑ u : V, (a u) ^ 2) * (∑ u : V, (b u) ^ 2) - (∑ u : V, a u * b u) ^ 2) := by
    have hexp : ∀ u v : V, (a u * b v - a v * b u) ^ 2 =
        (a u) ^ 2 * (b v) ^ 2 - (2 * (a u * b u)) * (a v * b v) + (a v) ^ 2 * (b u) ^ 2 :=
      fun u v => by ring
    have h1 : (∑ u : V, ∑ v : V, (a u) ^ 2 * (b v) ^ 2) =
        (∑ u : V, (a u) ^ 2) * (∑ v : V, (b v) ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : (∑ u : V, ∑ v : V, (a v) ^ 2 * (b u) ^ 2) =
        (∑ u : V, (a u) ^ 2) * (∑ v : V, (b v) ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : (∑ u : V, ∑ v : V, (2 * (a u * b u)) * (a v * b v)) =
        2 * (∑ u : V, a u * b u) ^ 2 := by
      calc (∑ u : V, ∑ v : V, (2 * (a u * b u)) * (a v * b v))
          = ∑ u : V, (2 * (a u * b u)) * ∑ v : V, a v * b v := by
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ u : V, 2 * (a u * b u)) * ∑ v : V, a v * b v := (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ u : V, a u * b u) * ∑ v : V, a v * b v := by rw [← Finset.mul_sum]
        _ = 2 * (∑ u : V, a u * b u) ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2, h3]
    ring
  linarith

/-- Helper: for any `w ≥ 0`, `∑ w_u^2 ≤ (∑ w_u)^2`. -/
private lemma sum_sq_le_sq_sum_of_nonneg {V : Type*} [Fintype V]
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) :
    (∑ u : V, (w u) ^ 2) ≤ (∑ u : V, w u) ^ 2 := by
  have hsq : (∑ u : V, w u) ^ 2 = ∑ u : V, ∑ v : V, w u * w v := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  rw [hsq]
  refine Finset.sum_le_sum fun u _ => ?_
  have hterm : (w u) ^ 2 = w u * w u := sq (w u)
  rw [hterm]
  exact Finset.single_le_sum (fun v _ => mul_nonneg (hw u) (hw v)) (Finset.mem_univ u)

/-- **Universal All-`q` Density-Window Theorem for `normUsqShift`:**
    For EVERY `q`, EVERY nonempty digraph `D`, EVERY `w ≥ 0`, and EVERY `t ∈ ℝ`,
    if `q * wᵀ A w ≤ W² - ∑ w_u²`, then `0 ≤ normUsqShift q D w t`.
    At `q = 2`, this holds unconditionally for every oriented graph (`Φ₂ ≥ 0`);
    at `q = 3` on a 3-free digraph, the hypothesis is literally weighted Conjecture E
    with distance-`≥ 3` pairs included (`wᵀ A w ≤ wᵀ (N₂ + R) w`). -/
theorem normUsqShift_of_weighted_arc_le {V : Type*} [Fintype V] [Nonempty V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ)
    (harc : (q : ℝ) * (∑ u : V, w u * ∑ v ∈ outN D u, w v) ≤
      (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) :
    0 ≤ normUsqShift q D w t := by
  let W : ℝ := ∑ u : V, w u
  let S2 : ℝ := ∑ u : V, (w u) ^ 2
  have hS2_le : S2 ≤ W ^ 2 := sum_sq_le_sq_sum_of_nonneg w hw
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun u _ => hw u
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun u _ => sq_nonneg (w u)
  -- Case 1: `t ≤ 0`
  by_cases ht0 : t ≤ 0
  · have hterm : ∀ u : V, t ^ 2 ≤ (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := fun u => by
      have hout_nn : 0 ≤ ∑ v ∈ outN D u, w v := Finset.sum_nonneg fun v _ => hw v
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
      have hqa : 0 ≤ (q : ℝ) * ∑ v ∈ outN D u, w v := mul_nonneg hq_nn hout_nn
      nlinarith only [ht0, hqa]
    let v0 : V := Classical.arbitrary V
    have hsum : t ^ 2 ≤ ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 :=
      le_trans (hterm v0)
        (Finset.single_le_sum (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)
          (fun u _ => sq_nonneg _) (Finset.mem_univ v0))
    unfold normUsqShift
    change 0 ≤ (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 + W ^ 2 - S2
    linarith
  push Not at ht0
  -- Case 2: `W ≤ t`
  by_cases htW : W ≤ t
  · let c : ℝ := t - W
    have hc : 0 ≤ c := by dsimp only [c]; linarith
    let g : V → ℝ := fun u => W - w u - (q : ℝ) * ∑ v ∈ outN D u, w v
    have hrew : ∀ u : V, t - (q : ℝ) * ∑ v ∈ outN D u, w v = w u + (g u + c) := fun u => by
      dsimp only [c, g]; ring
    have hwg : (∑ u : V, w u * g u) = W ^ 2 - S2 - (q : ℝ) * ∑ u : V, w u * ∑ v ∈ outN D u, w v := by
      have hterm : ∀ u : V, w u * g u = W * w u - (w u) ^ 2 - (q : ℝ) * (w u * ∑ v ∈ outN D u, w v) :=
        fun u => by dsimp only [g]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change W * W - S2 - _ = _
      ring
    have hwg_nn : 0 ≤ ∑ u : V, w u * g u := by rw [hwg]; linarith
    have hid : normUsqShift q D w t =
        2 * (∑ u : V, w u * g u) + (∑ u : V, (g u + c) ^ 2) - c ^ 2 := by
      unfold normUsqShift
      have hsq : ∀ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 =
          (w u) ^ 2 + 2 * (w u * g u) + 2 * c * w u + (g u + c) ^ 2 := fun u => by
        rw [hrew u]; ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (S2 + 2 * ∑ u : V, w u * g u + 2 * c * W + ∑ u : V, (g u + c) ^ 2) -
          t ^ 2 + W ^ 2 - S2 = _
      have ht_eq : t = W + c := by dsimp only [c]; ring
      rw [ht_eq]
      ring
    have hex : ∃ j : V, c ^ 2 ≤ (g j + c) ^ 2 := by
      by_contra hno
      push Not at hno
      have hneg : ∀ u : V, g u < 0 := by
        intro u
        by_contra hu
        push Not at hu
        have : c ^ 2 ≤ (g u + c) ^ 2 := by nlinarith only [hc, hu]
        exact (hno u).not_ge this
      have hw0 : ∀ u : V, w u = 0 := by
        intro u
        by_contra hu
        have hwp : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hu)
        have hlt : (∑ v : V, w v * g v) < 0 := by
          refine (Finset.sum_lt_sum (s := Finset.univ)
            (f := fun v => w v * g v) (g := fun _ => (0 : ℝ))
            (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hw v) (hneg v).le)
            ⟨u, Finset.mem_univ u, mul_neg_of_pos_of_neg hwp (hneg u)⟩).trans_eq (by simp)
        linarith
      let v0 : V := Classical.arbitrary V
      have hg0 : g v0 = 0 := by
        dsimp only [g, W]
        simp [hw0]
      linarith [hneg v0]
    obtain ⟨j, hj⟩ := hex
    have hsum_gc : c ^ 2 ≤ ∑ u : V, (g u + c) ^ 2 :=
      le_trans hj (Finset.single_le_sum (fun u _ => sq_nonneg (g u + c)) (Finset.mem_univ j))
    rw [hid]
    linarith
  -- Case 3: `0 < t < W`
  push Not at htW
  by_cases hgap : S2 ≤ W ^ 2 - t ^ 2
  · unfold normUsqShift
    have hsq_nn : 0 ≤ ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    change 0 ≤ (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 + W ^ 2 - S2
    linarith
  push Not at hgap
  have hW2t2_pos : 0 < W ^ 2 - t ^ 2 := by nlinarith only [ht0, htW]
  have hS2_pos : 0 < S2 := by linarith
  have hdot : S2 - W * (W - t) ≤ ∑ u : V, w u * (t - (q : ℝ) * ∑ v ∈ outN D u, w v) := by
    have hterm : ∀ u : V, w u * (t - (q : ℝ) * ∑ v ∈ outN D u, w v) =
        t * w u - (q : ℝ) * (w u * ∑ v ∈ outN D u, w v) := fun u => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change S2 - W * (W - t) ≤ t * W - (q : ℝ) * ∑ u : V, w u * ∑ v ∈ outN D u, w v
    linarith
  have hlhs_pos : 0 < S2 - W * (W - t) := by nlinarith only [ht0, htW, hgap]
  have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq w (fun u => t - (q : ℝ) * ∑ v ∈ outN D u, w v)
  have hsq_le : (S2 - W * (W - t)) ^ 2 ≤
      (∑ u : V, w u * (t - (q : ℝ) * ∑ v ∈ outN D u, w v)) ^ 2 := by
    nlinarith only [hlhs_pos, hdot]
  have halg : (S2 - W * (W - t)) ^ 2 =
      S2 * (S2 - (W ^ 2 - t ^ 2)) + (W - t) ^ 2 * (W ^ 2 - S2) := by ring
  have hextra : 0 ≤ (W - t) ^ 2 * (W ^ 2 - S2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hprod_le : S2 * (S2 - (W ^ 2 - t ^ 2)) ≤
      S2 * (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) := by
    linarith
  have hfinal : S2 - (W ^ 2 - t ^ 2) ≤ ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
    nlinarith only [hS2_pos, hprod_le]
  unfold normUsqShift
  change 0 ≤ (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 + W ^ 2 - S2
  linarith

/-- **Complete Unconditional `Φ₂ ≥ 0` (All Oriented Graphs, All `w ≥ 0`, All `t ∈ ℝ`):**
    Immediate corollary of `normUsqShift_of_weighted_arc_le` since every oriented graph satisfies
    `2 wᵀ A w ≤ W² - ∑ w_u²`. -/
theorem normUsqShift_q2_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    0 ≤ normUsqShift 2 D w t := by
  classical
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨v, h1, u, h2, rfl⟩
  refine normUsqShift_of_weighted_arc_le 2 D w hw t ?_
  have hskew := sum_weight_mul_score_eq_zero D w
  have hin_eq : (∑ u : V, w u * ∑ v ∈ inN D u, w v) = ∑ u : V, w u * ∑ v ∈ outN D u, w v := by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hskew
    linarith
  have hpart : ∀ u : V, w u + (∑ v ∈ outN D u, w v) + (∑ v ∈ inN D u, w v) ≤ ∑ v : V, w v := by
    intro u
    have h1 : (∑ v ∈ outN D u, w v) = ∑ v : V, if D u v then w v else 0 := sum_outN_eq D u w
    have h2 : (∑ v ∈ inN D u, w v) = ∑ v : V, if D v u then w v else 0 := sum_inN_eq D u w
    have h0 : w u = ∑ v : V, if u = v then w v else 0 := by simp
    rw [h0, h1, h2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp [hirr u]
    · by_cases hduv : D u v
      · simp [huv, hduv, hasym u v hduv]
      · by_cases hdvu : D v u
        · simp [huv, hduv, hdvu]
        · simp [huv, hduv, hdvu, hw v]
  have hmul : (∑ u : V, (w u) ^ 2) + (∑ u : V, w u * ∑ v ∈ outN D u, w v) +
      (∑ u : V, w u * ∑ v ∈ inN D u, w v) ≤ (∑ u : V, w u) ^ 2 := by
    have hW2 : (∑ u : V, w u) ^ 2 = ∑ u : V, w u * (∑ v : V, w v) := by
      rw [← Finset.sum_mul, sq]
    rw [hW2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hle := mul_le_mul_of_nonneg_left (hpart u) (hw u)
    linarith [sq (w u)]
  push_cast
  linarith

/-- **Exact `q = 3` Conjecture-E Corridor for `Φ₃`:**
    On ANY 3-free digraph `D`, whenever weighted Conjecture E `wᵀ A w ≤ wᵀ N₂ w` holds,
    `0 ≤ normUsqShift 3 D w t` for EVERY `t ∈ ℝ`. -/
theorem normUsqShift_q3_of_weighted_conjE {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ)
    (hE : (∑ u : V, w u * ∑ v ∈ outN D u, w v) ≤ ∑ u : V, w u * ∑ v ∈ exactSecondN D u, w v) :
    0 ≤ normUsqShift 3 D w t := by
  classical
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨v, h1, u, h2, rfl⟩
  have hno3 : ∀ u v z : V, D u z → D z v → ¬ D v u := fun u v z h1 h2 h3 =>
    hf 3 (by decide) (by decide) u ⟨z, h1, v, h2, u, h3, rfl⟩
  refine normUsqShift_of_weighted_arc_le 3 D w hw t ?_
  have hskew := sum_weight_mul_score_eq_zero D w
  have hin_eq : (∑ u : V, w u * ∑ v ∈ inN D u, w v) = ∑ u : V, w u * ∑ v ∈ outN D u, w v := by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hskew
    linarith
  have hpart : ∀ u : V, w u + (∑ v ∈ outN D u, w v) + (∑ v ∈ inN D u, w v) +
      (∑ v ∈ exactSecondN D u, w v) ≤ ∑ v : V, w v := by
    intro u
    have h1 : (∑ v ∈ outN D u, w v) = ∑ v : V, if D u v then w v else 0 := sum_outN_eq D u w
    have h2 : (∑ v ∈ inN D u, w v) = ∑ v : V, if D v u then w v else 0 := sum_inN_eq D u w
    have h3 : (∑ v ∈ exactSecondN D u, w v) = ∑ v : V, if v ∈ exactSecondN D u then w v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have h0 : w u = ∑ v : V, if u = v then w v else 0 := by simp
    rw [h0, h1, h2, h3]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      have hnot2 : u ∉ exactSecondN D u := fun h => (mem_exactSecondN.mp h).1 rfl
      simp [hirr u, hnot2]
    · by_cases hduv : D u v
      · have hnot2 : v ∉ exactSecondN D u := fun h => (mem_exactSecondN.mp h).2.1 hduv
        simp [huv, hduv, hasym u v hduv, hnot2]
      · by_cases hdvu : D v u
        · have hnot2 : v ∉ exactSecondN D u := fun h => by
            obtain ⟨_, _, z, huz, hzv⟩ := mem_exactSecondN.mp h
            exact hno3 u v z huz hzv hdvu
          simp [huv, hduv, hdvu, hnot2]
        · by_cases hn2 : v ∈ exactSecondN D u
          · simp [huv, hduv, hdvu, hn2]
          · simp [huv, hduv, hdvu, hn2, hw v]
  have hmul : (∑ u : V, (w u) ^ 2) + (∑ u : V, w u * ∑ v ∈ outN D u, w v) +
      (∑ u : V, w u * ∑ v ∈ inN D u, w v) + (∑ u : V, w u * ∑ v ∈ exactSecondN D u, w v) ≤
      (∑ u : V, w u) ^ 2 := by
    have hW2 : (∑ u : V, w u) ^ 2 = ∑ u : V, w u * (∑ v : V, w v) := by
      rw [← Finset.sum_mul, sq]
    rw [hW2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hle := mul_le_mul_of_nonneg_left (hpart u) (hw u)
    linarith [sq (w u)]
  push_cast
  linarith

/-- **Support Monotonicity of `normUsqShift`:**
    If `w` vanishes outside `S`, then `normUsqShift q D[S] (w|_S) t ≤ normUsqShift q D w t`.
    Hence any minimum-order counterexample to `Φ_q ≥ 0` has strictly positive weights everywhere. -/
theorem normUsqShift_support_monotone {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (w : V → ℝ) (hsupp : ∀ v, v ∉ S → w v = 0) (t : ℝ) :
    normUsqShift q (fun u v : {x // x ∈ S} => D u.1 v.1) (fun u => w u.1) t ≤
      normUsqShift q D w t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u v => D u.1 v.1
  let ws : {x // x ∈ S} → ℝ := fun u => w u.1
  have hsum_sub : ∀ f : V → ℝ, (∀ v, v ∉ S → f v = 0) →
      (∑ u : {x // x ∈ S}, f u.1) = ∑ v : V, f v := by
    intro f hf
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := f)]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hvS
    exact hf v hvS
  have hW_eq : (∑ u : {x // x ∈ S}, ws u) = ∑ v : V, w v := hsum_sub w hsupp
  have hW2_eq : (∑ u : {x // x ∈ S}, (ws u) ^ 2) = ∑ v : V, (w v) ^ 2 :=
    hsum_sub (fun v => (w v) ^ 2) (fun v hv => by simp [hsupp v hv])
  have hout_eq : ∀ u : {x // x ∈ S}, (∑ v ∈ outN Ds u, ws v) = ∑ v ∈ outN D u.1, w v := fun u => by
    rw [sum_outN_eq Ds, sum_outN_eq D]
    exact hsum_sub (fun v => if D u.1 v then w v else 0) (fun v hv => by simp [hsupp v hv])
  have hsq_le : (∑ u : {x // x ∈ S}, (t - (q : ℝ) * ∑ v ∈ outN Ds u, ws v) ^ 2) ≤
      ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  unfold normUsqShift
  change (∑ u : {x // x ∈ S}, (t - (q : ℝ) * ∑ v ∈ outN Ds u, ws v) ^ 2) - t ^ 2 +
      (∑ u : {x // x ∈ S}, ws u) ^ 2 - (∑ u : {x // x ∈ S}, (ws u) ^ 2) ≤ _
  rw [hW_eq, hW2_eq]
  linarith

/-- **Out-Closed Reduction for `normUsqShift` (Lemma A2 ⇒ Strong Connectivity):**
    If `S ⊆ V` has no outgoing arcs (`u ∈ S → D u v → v ∈ S`), then for every `w ≥ 0` and `t ∈ ℝ`,
    `normUsqShift q D[S] (w|_S) t ≤ normUsqShift q D w t`.
    Thus any minimum-order counterexample to `Φ_q ≥ 0` is strongly connected. -/
theorem normUsqShift_outClosed_ge {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v, D u v → v ∈ S)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    normUsqShift q (fun u v : {x // x ∈ S} => D u.1 v.1) (fun u => w u.1) t ≤
      normUsqShift q D w t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u v => D u.1 v.1
  let ws : {x // x ∈ S} → ℝ := fun u => w u.1
  have hout_eq : ∀ u : {x // x ∈ S}, (∑ v ∈ outN Ds u, ws v) = ∑ v ∈ outN D u.1, w v := fun u => by
    rw [sum_outN_eq Ds, sum_outN_eq D]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun v => if D u.1 v then w v else 0)]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hvS
    have hnot : ¬ D u.1 v := fun huv => hvS (hclosed u.1 u.2 v huv)
    simp [hnot]
  have hsq_le : (∑ u : {x // x ∈ S}, (t - (q : ℝ) * ∑ v ∈ outN Ds u, ws v) ^ 2) ≤
      ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  let WS : ℝ := ∑ u ∈ S, w u
  let WT : ℝ := ∑ u ∈ Finset.univ \ S, w u
  have hWS_eq : (∑ u : {x // x ∈ S}, ws u) = WS := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := w)]
  have hWS2_eq : (∑ u : {x // x ∈ S}, (ws u) ^ 2) = ∑ u ∈ S, (w u) ^ 2 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := fun u => (w u) ^ 2)]
  have hW_split : (∑ u : V, w u) = WS + WT := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]; dsimp only [WS, WT]; ring
  have hW2_split : (∑ u : V, (w u) ^ 2) = (∑ u ∈ S, (w u) ^ 2) + ∑ u ∈ Finset.univ \ S, (w u) ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]; ring
  have hWT_sq : (∑ u ∈ Finset.univ \ S, (w u) ^ 2) ≤ WT ^ 2 := by
    have hsq : WT ^ 2 = ∑ u ∈ Finset.univ \ S, ∑ v ∈ Finset.univ \ S, w u * w v := by
      dsimp only [WT]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    rw [hsq]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [sq]
    exact Finset.single_le_sum (fun v _ => mul_nonneg (hw u) (hw v)) hu
  have hWS_nn : 0 ≤ WS := Finset.sum_nonneg fun u _ => hw u
  have hWT_nn : 0 ≤ WT := Finset.sum_nonneg fun u _ => hw u
  unfold normUsqShift
  change (∑ u : {x // x ∈ S}, (t - (q : ℝ) * ∑ v ∈ outN Ds u, ws v) ^ 2) - t ^ 2 +
      (∑ u : {x // x ∈ S}, ws u) ^ 2 - (∑ u : {x // x ∈ S}, (ws u) ^ 2) ≤ _
  rw [hWS_eq, hWS2_eq, hW_split, hW2_split]
  have hprod : 0 ≤ 2 * WS * WT := mul_nonneg (mul_nonneg (by norm_num) hWS_nn) hWT_nn
  linarith [hsq_le, hWT_sq, hprod]

/-- Helper: double-sum identity `∑_u ∑_{v ∈ outN D u} f v = ∑_v d⁻(v) * f v`. -/
private lemma sum_outN_eq_sum_inDeg_mul {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (f : V → ℝ) :
    (∑ u : V, ∑ v ∈ outN D u, f v) = ∑ v : V, ((inN D v).card : ℝ) * f v := by
  have h1 : ∀ u : V, (∑ v ∈ outN D u, f v) = ∑ v : V, if D u v then f v else 0 :=
    fun u => sum_outN_eq D u f
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h2 : (∑ u : V, if D u v then f v else 0) = ∑ _u ∈ inN D v, f v :=
    (sum_inN_eq D v (fun _ => f v)).symm
  rw [h2, Finset.sum_const, nsmul_eq_mul]

/-- **Extremal Rigidity Part 1 (for Clipped `POS-NORM-USQ(q)`):**
    If `D` is `r`-out-regular on `n = qr + 1` vertices (`q, r ≥ 1`) and satisfies clipped
    `POS-NORM-USQ(q)` for all `w ≥ 0`, then `D` MUST be strictly `r`-in-regular (`d⁻(v) = r` for all `v`).
    Equivalently, ANY non-in-regular `r`-out-regular `q`-free digraph on `qr + 1` vertices refutes
    BOTH clipped `POS-NORM-USQ(q)` AND unclipped `Φ_q ≥ 0` simultaneously. -/
theorem posNormUsq_extremal_diregular {q r : ℕ} (hq : 1 ≤ q)
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hout : ∀ u, (outN D u).card = r)
    (hpos : ∀ w : Fin (q * r + 1) → ℝ, (∀ v, 0 ≤ w v) →
      (∑ u, (w u) ^ 2) ≤
        ∑ u, (max ((∑ v, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2) :
    ∀ v, (inN D v).card = r := by
  let n : ℕ := q * r + 1
  let h : Fin (q * r + 1) → ℝ := fun v => ((inN D v).card : ℝ) - (r : ℝ)
  have hsum_in : (∑ v : Fin (q * r + 1), ((inN D v).card : ℝ)) = (n : ℝ) * (r : ℝ) := by
    have h1 := sum_outN_eq_sum_inDeg_mul D (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    simp_rw [hout] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1.symm
  have hsum_h : (∑ v : Fin (q * r + 1), h v) = 0 := by
    dsimp only [h]
    rw [Finset.sum_sub_distrib, hsum_in, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  let S : ℝ := ∑ v : Fin (q * r + 1), (h v) ^ 2
  have hS_zero : S = 0 := by
    by_contra hSne
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hSne)
    let Ah : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, h v
    have hsum_Ah : (∑ u : Fin (q * r + 1), Ah u) = S := by
      dsimp only [Ah]
      rw [sum_outN_eq_sum_inDeg_mul D h]
      have hterm : ∀ v : Fin (q * r + 1), ((inN D v).card : ℝ) * h v = (h v) ^ 2 + (r : ℝ) * h v := fun v => by
        dsimp only [h]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero]
      rfl
    let B : ℝ := 1 + (∑ v : Fin (q * r + 1), |h v|) + (q : ℝ) * (∑ u : Fin (q * r + 1), |Ah u|) +
      (q : ℝ) ^ 2 * (∑ u : Fin (q * r + 1), (Ah u) ^ 2)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hB_ge : 1 ≤ B := by
      have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ah u| :=
        mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [B]; linarith
    have hB_pos : 0 < B := by linarith
    let num : ℝ := min 1 ((q : ℝ) * S)
    have hnum_pos : 0 < num := lt_min zero_lt_one (mul_pos hq_pos hS_pos)
    let eps : ℝ := num / B
    have heps_pos : 0 < eps := div_pos hnum_pos hB_pos
    let w : Fin (q * r + 1) → ℝ := fun v => 1 + eps * h v
    have hw_nn : ∀ v : Fin (q * r + 1), 0 ≤ w v := fun v => by
      have hle1 : |h v| ≤ ∑ u : Fin (q * r + 1), |h u| :=
        Finset.single_le_sum (fun u _ => abs_nonneg (h u)) (Finset.mem_univ v)
      have hle2 : |h v| ≤ B := by
        have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ah u| :=
          mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        dsimp only [B]; linarith
      have hnum1 : num ≤ 1 := min_le_left _ _
      have habs : eps * |h v| ≤ 1 := by
        dsimp only [eps]
        rw [div_mul_eq_mul_div, div_le_one hB_pos]
        nlinarith only [hnum1, hle2, abs_nonneg (h v)]
      have hneg : -|h v| ≤ h v := neg_abs_le (h v)
      dsimp only [w]
      nlinarith only [heps_pos, habs, hneg]
    have hW : (∑ v : Fin (q * r + 1), w v) = (n : ℝ) := by
      dsimp only [w]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hAw : ∀ u : Fin (q * r + 1), (∑ v ∈ outN D u, w v) = (r : ℝ) + eps * Ah u := fun u => by
      dsimp only [w, Ah]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hout u]
    have hgap_nn : ∀ u : Fin (q * r + 1), 0 ≤ 1 - (q : ℝ) * eps * Ah u := fun u => by
      have hle1 : |Ah u| ≤ ∑ v : Fin (q * r + 1), |Ah v| :=
        Finset.single_le_sum (fun v _ => abs_nonneg (Ah v)) (Finset.mem_univ u)
      have hle2 : (q : ℝ) * |Ah u| ≤ B := by
        have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h2 : (q : ℝ) * |Ah u| ≤ (q : ℝ) * ∑ v : Fin (q * r + 1), |Ah v| :=
          mul_le_mul_of_nonneg_left hle1 hq_pos.le
        have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ v : Fin (q * r + 1), (Ah v) ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        dsimp only [B]; linarith
      have hnum1 : num ≤ 1 := min_le_left _ _
      have habs : (q : ℝ) * eps * |Ah u| ≤ 1 := by
        have hrew : (q : ℝ) * eps * |Ah u| = num * ((q : ℝ) * |Ah u|) / B := by
          dsimp only [eps]; ring
        rw [hrew, div_le_one hB_pos]
        have hqa_nn : 0 ≤ (q : ℝ) * |Ah u| := mul_nonneg hq_pos.le (abs_nonneg _)
        nlinarith only [hnum1, hle2, hqa_nn]
      have hle_abs : Ah u ≤ |Ah u| := le_abs_self (Ah u)
      have hqeps_nn : 0 ≤ (q : ℝ) * eps := mul_nonneg hq_pos.le heps_pos.le
      nlinarith only [hqeps_nn, habs, hle_abs]
    have hbound := hpos w hw_nn
    have hmax_eq : ∀ u : Fin (q * r + 1),
        max ((∑ v : Fin (q * r + 1), w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0 =
          1 - (q : ℝ) * eps * Ah u := fun u => by
      rw [hW, hAw u]
      have hn_cast : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by
        dsimp only [n]; push_cast; ring
      have heq : (n : ℝ) - (q : ℝ) * ((r : ℝ) + eps * Ah u) = 1 - (q : ℝ) * eps * Ah u := by
        rw [hn_cast]; ring
      rw [heq, max_eq_left (hgap_nn u)]
    simp_rw [hmax_eq] at hbound
    have hL : (∑ u : Fin (q * r + 1), (w u) ^ 2) = (n : ℝ) + eps ^ 2 * S := by
      have hterm : ∀ u : Fin (q * r + 1), (w u) ^ 2 = 1 + (2 * eps) * h u + eps ^ 2 * (h u) ^ 2 := fun u => by
        dsimp only [w]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rfl
    have hR : (∑ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ah u) ^ 2) =
        (n : ℝ) - 2 * (q : ℝ) * eps * S + eps ^ 2 * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2) := by
      have hterm : ∀ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ah u) ^ 2 =
          1 - (2 * (q : ℝ) * eps) * Ah u + (eps ^ 2 * (q : ℝ) ^ 2) * (Ah u) ^ 2 := fun u => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ah,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hL, hR] at hbound
    have hnum_qS : num ≤ (q : ℝ) * S := min_le_right _ _
    have hq2_le : (q : ℝ) ^ 2 * (∑ u : Fin (q * r + 1), (Ah u) ^ 2) ≤ B := by
      have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ah u| :=
        mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      dsimp only [B]; linarith
    have heps_q2 : eps * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2) ≤ (q : ℝ) * S := by
      dsimp only [eps]
      rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
      have hAh2_nn : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact mul_le_mul hnum_qS hq2_le hAh2_nn (mul_pos hq_pos hS_pos).le
    have hqS_pos : 0 < (q : ℝ) * S := mul_pos hq_pos hS_pos
    nlinarith only [hbound, heps_q2, heps_pos, hqS_pos, hS_pos]
  intro v
  have hv0 : (h v) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (h u))).mp hS_zero v (Finset.mem_univ v)
  have hv : h v = 0 := sq_eq_zero_iff.mp hv0
  have hcast : ((inN D v).card : ℝ) = (r : ℝ) := by dsimp only [h] at hv; linarith
  exact Nat.cast_injective hcast

/-- **Extremal Rigidity Part 1 (for `normUsqShift` / `Φ_q ≥ 0`):**
    If `0 ≤ normUsqShift q D w (∑ v, w v)` for all `w ≥ 0` on an `r`-out-regular digraph on
    `qr + 1` vertices (`q ≥ 1`), then `D` MUST be strictly `r`-in-regular. -/
theorem normUsqShift_extremal_diregular {q r : ℕ} (hq : 1 ≤ q)
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hout : ∀ u, (outN D u).card = r)
    (hphi : ∀ w : Fin (q * r + 1) → ℝ, (∀ v, 0 ≤ w v) →
      0 ≤ normUsqShift q D w (∑ v, w v)) :
    ∀ v, (inN D v).card = r := by
  let n : ℕ := q * r + 1
  let h : Fin (q * r + 1) → ℝ := fun v => ((inN D v).card : ℝ) - (r : ℝ)
  have hsum_in : (∑ v : Fin (q * r + 1), ((inN D v).card : ℝ)) = (n : ℝ) * (r : ℝ) := by
    have h1 := sum_outN_eq_sum_inDeg_mul D (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    simp_rw [hout] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1.symm
  have hsum_h : (∑ v : Fin (q * r + 1), h v) = 0 := by
    dsimp only [h]
    rw [Finset.sum_sub_distrib, hsum_in, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  let S : ℝ := ∑ v : Fin (q * r + 1), (h v) ^ 2
  have hS_zero : S = 0 := by
    by_contra hSne
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hSne)
    let Ah : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, h v
    have hsum_Ah : (∑ u : Fin (q * r + 1), Ah u) = S := by
      dsimp only [Ah]
      rw [sum_outN_eq_sum_inDeg_mul D h]
      have hterm : ∀ v : Fin (q * r + 1), ((inN D v).card : ℝ) * h v = (h v) ^ 2 + (r : ℝ) * h v := fun v => by
        dsimp only [h]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero]
      rfl
    let B : ℝ := 1 + (∑ v : Fin (q * r + 1), |h v|) + (q : ℝ) ^ 2 * (∑ u : Fin (q * r + 1), (Ah u) ^ 2)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hB_ge : 1 ≤ B := by
      have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [B]; linarith
    have hB_pos : 0 < B := by linarith
    let num : ℝ := min 1 ((q : ℝ) * S)
    have hnum_pos : 0 < num := lt_min zero_lt_one (mul_pos hq_pos hS_pos)
    let eps : ℝ := num / B
    have heps_pos : 0 < eps := div_pos hnum_pos hB_pos
    let w : Fin (q * r + 1) → ℝ := fun v => 1 + eps * h v
    have hw_nn : ∀ v : Fin (q * r + 1), 0 ≤ w v := fun v => by
      have hle1 : |h v| ≤ ∑ u : Fin (q * r + 1), |h u| :=
        Finset.single_le_sum (fun u _ => abs_nonneg (h u)) (Finset.mem_univ v)
      have hle2 : |h v| ≤ B := by
        have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        dsimp only [B]; linarith
      have hnum1 : num ≤ 1 := min_le_left _ _
      have habs : eps * |h v| ≤ 1 := by
        dsimp only [eps]
        rw [div_mul_eq_mul_div, div_le_one hB_pos]
        nlinarith only [hnum1, hle2, abs_nonneg (h v)]
      have hneg : -|h v| ≤ h v := neg_abs_le (h v)
      dsimp only [w]; nlinarith only [heps_pos, habs, hneg]
    have hW : (∑ v : Fin (q * r + 1), w v) = (n : ℝ) := by
      dsimp only [w]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hAw : ∀ u : Fin (q * r + 1), (∑ v ∈ outN D u, w v) = (r : ℝ) + eps * Ah u := fun u => by
      dsimp only [w, Ah]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hout u]
    have hbound := hphi w hw_nn
    unfold normUsqShift at hbound
    rw [hW] at hbound
    have hrew : ∀ u : Fin (q * r + 1), (n : ℝ) - (q : ℝ) * ∑ v ∈ outN D u, w v = 1 - (q : ℝ) * eps * Ah u := fun u => by
      rw [hAw u]
      have hn_cast : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by dsimp only [n]; push_cast; ring
      rw [hn_cast]; ring
    simp_rw [hrew] at hbound
    have hL : (∑ u : Fin (q * r + 1), (w u) ^ 2) = (n : ℝ) + eps ^ 2 * S := by
      have hterm : ∀ u : Fin (q * r + 1), (w u) ^ 2 = 1 + (2 * eps) * h u + eps ^ 2 * (h u) ^ 2 := fun u => by
        dsimp only [w]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rfl
    have hR : (∑ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ah u) ^ 2) =
        (n : ℝ) - 2 * (q : ℝ) * eps * S + eps ^ 2 * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2) := by
      have hterm : ∀ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ah u) ^ 2 =
          1 - (2 * (q : ℝ) * eps) * Ah u + (eps ^ 2 * (q : ℝ) ^ 2) * (Ah u) ^ 2 := fun u => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ah,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hL, hR] at hbound
    have hnum_qS : num ≤ (q : ℝ) * S := min_le_right _ _
    have hq2_le : (q : ℝ) ^ 2 * (∑ u : Fin (q * r + 1), (Ah u) ^ 2) ≤ B := by
      have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [B]; linarith
    have heps_q2 : eps * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2) ≤ (q : ℝ) * S := by
      dsimp only [eps]
      rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
      have hAh2_nn : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact mul_le_mul hnum_qS hq2_le hAh2_nn (mul_pos hq_pos hS_pos).le
    have hqS_pos : 0 < (q : ℝ) * S := mul_pos hq_pos hS_pos
    nlinarith only [hbound, heps_q2, heps_pos, hqS_pos, hS_pos]
  intro v
  have hv0 : (h v) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (h u))).mp hS_zero v (Finset.mem_univ v)
  have hv : h v = 0 := sq_eq_zero_iff.mp hv0
  have hcast : ((inN D v).card : ℝ) = (r : ℝ) := by dsimp only [h] at hv; linarith
  exact Nat.cast_injective hcast

/-- **Extremal Rigidity Part 2 (Spectral Gap `‖Ax‖₂ ≥ ‖x‖₂/q` for `normUsqShift`):**
    On any `r`-diregular digraph `D` on `n = qr + 1` vertices satisfying `Φ_q ≥ 0` at `t = W`,
    every vector `x ⊥ 1` (`∑ x_v = 0`) satisfies `∑ x_v² ≤ q² ∑ (Ax)_u²`. -/
theorem normUsqShift_extremal_spectral_gap {q r : ℕ}
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (hphi : ∀ w : Fin (q * r + 1) → ℝ, (∀ v, 0 ≤ w v) →
      0 ≤ normUsqShift q D w (∑ v, w v))
    (x : Fin (q * r + 1) → ℝ) (hx_sum : (∑ v, x v) = 0) :
    (∑ v, (x v) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ u, (∑ v ∈ outN D u, x v) ^ 2 := by
  let n : ℕ := q * r + 1
  let B : ℝ := 1 + ∑ v : Fin (q * r + 1), |x v|
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ v : Fin (q * r + 1), |x v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [B]; linarith
  let eps : ℝ := 1 / B
  have heps_pos : 0 < eps := div_pos zero_lt_one hB_pos
  let w : Fin (q * r + 1) → ℝ := fun v => 1 + eps * x v
  have hw_nn : ∀ v : Fin (q * r + 1), 0 ≤ w v := fun v => by
    have hle1 : |x v| ≤ ∑ u : Fin (q * r + 1), |x u| :=
      Finset.single_le_sum (fun u _ => abs_nonneg (x u)) (Finset.mem_univ v)
    have hle2 : |x v| ≤ B := by dsimp only [B]; linarith
    have habs : eps * |x v| ≤ 1 := by
      dsimp only [eps]; rw [one_div_mul_eq_div, div_le_one hB_pos]; exact hle2
    have hneg : -|x v| ≤ x v := neg_abs_le (x v)
    dsimp only [w]; nlinarith only [heps_pos, habs, hneg]
  let Ax : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, x v
  have hsum_Ax : (∑ u : Fin (q * r + 1), Ax u) = 0 := by
    dsimp only [Ax]
    rw [sum_outN_eq_sum_inDeg_mul D x]
    have hconst : ∀ v : Fin (q * r + 1), ((inN D v).card : ℝ) * x v = (r : ℝ) * x v := fun v => by
      rw [(hreg v).2]
    simp_rw [hconst, ← Finset.mul_sum, hx_sum, mul_zero]
  have hW : (∑ v : Fin (q * r + 1), w v) = (n : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hAw : ∀ u : Fin (q * r + 1), (∑ v ∈ outN D u, w v) = (r : ℝ) + eps * Ax u := fun u => by
    dsimp only [w, Ax]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      (hreg u).1]
  have hbound := hphi w hw_nn
  unfold normUsqShift at hbound
  rw [hW] at hbound
  have hrew : ∀ u : Fin (q * r + 1), (n : ℝ) - (q : ℝ) * ∑ v ∈ outN D u, w v = 1 - (q : ℝ) * eps * Ax u := fun u => by
    rw [hAw u]
    have hn_cast : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by dsimp only [n]; push_cast; ring
    rw [hn_cast]; ring
  simp_rw [hrew] at hbound
  have hL : (∑ u : Fin (q * r + 1), (w u) ^ 2) = (n : ℝ) + eps ^ 2 * ∑ u : Fin (q * r + 1), (x u) ^ 2 := by
    have hterm : ∀ u : Fin (q * r + 1), (w u) ^ 2 = 1 + (2 * eps) * x u + eps ^ 2 * (x u) ^ 2 := fun u => by
      dsimp only [w]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  have hR : (∑ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ax u) ^ 2) =
      (n : ℝ) + eps ^ 2 * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ax u) ^ 2) := by
    have hterm : ∀ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ax u) ^ 2 =
        1 - (2 * (q : ℝ) * eps) * Ax u + (eps ^ 2 * (q : ℝ) ^ 2) * (Ax u) ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ax,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [hL, hR] at hbound
  have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps_pos
  nlinarith only [hbound, heps2]

/-- **Extremal Rigidity Part 2 (for Clipped `POS-NORM-USQ(q)`):**
    Same spectral gap `‖Ax‖₂ ≥ ‖x‖₂/q` follows even from clipped `POS-NORM-USQ(q)`. -/
theorem posNormUsq_extremal_spectral_gap {q r : ℕ}
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (hpos : ∀ w : Fin (q * r + 1) → ℝ, (∀ v, 0 ≤ w v) →
      (∑ u, (w u) ^ 2) ≤
        ∑ u, (max ((∑ v, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2)
    (x : Fin (q * r + 1) → ℝ) (hx_sum : (∑ v, x v) = 0) :
    (∑ v, (x v) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ u, (∑ v ∈ outN D u, x v) ^ 2 := by
  let n : ℕ := q * r + 1
  let Ax : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, x v
  let B : ℝ := 1 + (∑ v : Fin (q * r + 1), |x v|) + (q : ℝ) * (∑ u : Fin (q * r + 1), |Ax u|)
  have hB_pos : 0 < B := by
    have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |x v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ax u| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    dsimp only [B]; linarith
  let eps : ℝ := 1 / B
  have heps_pos : 0 < eps := div_pos zero_lt_one hB_pos
  let w : Fin (q * r + 1) → ℝ := fun v => 1 + eps * x v
  have hw_nn : ∀ v : Fin (q * r + 1), 0 ≤ w v := fun v => by
    have hle1 : |x v| ≤ ∑ u : Fin (q * r + 1), |x u| :=
      Finset.single_le_sum (fun u _ => abs_nonneg (x u)) (Finset.mem_univ v)
    have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ax u| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hle2 : |x v| ≤ B := by dsimp only [B]; linarith
    have habs : eps * |x v| ≤ 1 := by
      dsimp only [eps]; rw [one_div_mul_eq_div, div_le_one hB_pos]; exact hle2
    have hneg : -|x v| ≤ x v := neg_abs_le (x v)
    dsimp only [w]; nlinarith only [heps_pos, habs, hneg]
  have hsum_Ax : (∑ u : Fin (q * r + 1), Ax u) = 0 := by
    dsimp only [Ax]
    rw [sum_outN_eq_sum_inDeg_mul D x]
    have hconst : ∀ v : Fin (q * r + 1), ((inN D v).card : ℝ) * x v = (r : ℝ) * x v := fun v => by
      rw [(hreg v).2]
    simp_rw [hconst, ← Finset.mul_sum, hx_sum, mul_zero]
  have hW : (∑ v : Fin (q * r + 1), w v) = (n : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hAw : ∀ u : Fin (q * r + 1), (∑ v ∈ outN D u, w v) = (r : ℝ) + eps * Ax u := fun u => by
    dsimp only [w, Ax]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      (hreg u).1]
  have hgap_nn : ∀ u : Fin (q * r + 1), 0 ≤ 1 - (q : ℝ) * eps * Ax u := fun u => by
    have hle1 : |Ax u| ≤ ∑ v : Fin (q * r + 1), |Ax v| :=
      Finset.single_le_sum (fun v _ => abs_nonneg (Ax v)) (Finset.mem_univ u)
    have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |x v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have h2 : (q : ℝ) * |Ax u| ≤ (q : ℝ) * ∑ v : Fin (q * r + 1), |Ax v| :=
      mul_le_mul_of_nonneg_left hle1 hq_nn
    have hle2 : (q : ℝ) * |Ax u| ≤ B := by dsimp only [B]; linarith
    have habs : (q : ℝ) * eps * |Ax u| ≤ 1 := by
      have hrew : (q : ℝ) * eps * |Ax u| = ((q : ℝ) * |Ax u|) / B := by
        dsimp only [eps]; ring
      rw [hrew, div_le_one hB_pos]; exact hle2
    have hle_abs : Ax u ≤ |Ax u| := le_abs_self (Ax u)
    have hqeps_nn : 0 ≤ (q : ℝ) * eps := mul_nonneg hq_nn heps_pos.le
    nlinarith only [hqeps_nn, habs, hle_abs]
  have hbound := hpos w hw_nn
  have hmax_eq : ∀ u : Fin (q * r + 1),
      max ((∑ v : Fin (q * r + 1), w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0 =
        1 - (q : ℝ) * eps * Ax u := fun u => by
    rw [hW, hAw u]
    have hn_cast : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by dsimp only [n]; push_cast; ring
    have heq : (n : ℝ) - (q : ℝ) * ((r : ℝ) + eps * Ax u) = 1 - (q : ℝ) * eps * Ax u := by
      rw [hn_cast]; ring
    rw [heq, max_eq_left (hgap_nn u)]
  simp_rw [hmax_eq] at hbound
  have hL : (∑ u : Fin (q * r + 1), (w u) ^ 2) = (n : ℝ) + eps ^ 2 * ∑ u : Fin (q * r + 1), (x u) ^ 2 := by
    have hterm : ∀ u : Fin (q * r + 1), (w u) ^ 2 = 1 + (2 * eps) * x u + eps ^ 2 * (x u) ^ 2 := fun u => by
      dsimp only [w]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  have hR : (∑ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ax u) ^ 2) =
      (n : ℝ) + eps ^ 2 * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ax u) ^ 2) := by
    have hterm : ∀ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ax u) ^ 2 =
        1 - (2 * (q : ℝ) * eps) * Ax u + (eps ^ 2 * (q : ℝ) ^ 2) * (Ax u) ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ax,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [hL, hR] at hbound
  have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps_pos
  nlinarith only [hbound, heps2]

/-- **Unconditional All-Cycle Closure for `normUsqShift` (Lemma A4):**
    For EVERY `q ≥ 1` and EVERY `m ≥ q + 1`, on the directed `m`-cycle `C_m`,
    `0 ≤ normUsqShift q C_m w t` for ALL signed `w : Fin m → ℝ` and ALL `t : ℝ`. -/
theorem normUsqShift_cycle_ge {q m : ℕ} (hq : 1 ≤ q) (hm : q + 1 ≤ m)
    (w : Fin m → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q (fun i j : Fin m => j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) w t := by
  let succF : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let C : Fin m → Fin m → Prop := fun i j => j = succF i
  have hbij : Function.Bijective succF := by
    refine (Fintype.bijective_iff_injective_and_card succF).mpr ⟨?_, rfl⟩
    intro i j hij
    have hv : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
    · have hj' : j.val + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
    · have hi' : i.val + 1 = m := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
    · omega
  have hout : ∀ i : Fin m, (∑ v ∈ outN C i, w v) = w (succF i) := fun i => by
    have hset : outN C i = {succF i} := by ext j; simp [outN, C]
    rw [hset, Finset.sum_singleton]
  have hsum_w : (∑ i : Fin m, w (succF i)) = ∑ i : Fin m, w i :=
    Fintype.sum_bijective succF hbij _ _ (fun _ => rfl)
  have hsum_w2 : (∑ i : Fin m, (w (succF i)) ^ 2) = ∑ i : Fin m, (w i) ^ 2 :=
    Fintype.sum_bijective succF hbij _ _ (fun _ => rfl)
  let W : ℝ := ∑ i : Fin m, w i
  let S2 : ℝ := ∑ i : Fin m, (w i) ^ 2
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hcs : W ^ 2 ≤ (m : ℝ) * S2 := by
    have h := sq_sum_mul_le_sum_sq_mul_sum_sq (fun _ : Fin m => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  have hphi_eq : ((m : ℝ) - 1) * normUsqShift q C w t =
      (((m : ℝ) - 1) * t - (q : ℝ) * W) ^ 2 +
      ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * S2 +
      (((m : ℝ) - 1) - (q : ℝ) ^ 2) * W ^ 2 := by
    unfold normUsqShift
    simp_rw [hout]
    have hsq : (∑ i : Fin m, (t - (q : ℝ) * w (succF i)) ^ 2) =
        (m : ℝ) * t ^ 2 - 2 * (q : ℝ) * t * W + (q : ℝ) ^ 2 * S2 := by
      have hterm : ∀ i : Fin m,
          (t - (q : ℝ) * w (succF i)) ^ 2 =
            t ^ 2 - (2 * (q : ℝ) * t) * w (succF i) + (q : ℝ) ^ 2 * (w (succF i)) ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_w, hsum_w2]
      rfl
    rw [hsq]
    change ((m : ℝ) - 1) * (((m : ℝ) * t ^ 2 - 2 * (q : ℝ) * t * W + (q : ℝ) ^ 2 * S2) -
        t ^ 2 + W ^ 2 - S2) = _
    ring
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmq : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hq2_nn : 0 ≤ (q : ℝ) ^ 2 - 1 := by nlinarith only [hq1]
  have hmul_nn : 0 ≤ (m : ℝ) * (((m : ℝ) - 1) * normUsqShift q C w t) := by
    rw [hphi_eq]
    have hstep1 : ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * W ^ 2 ≤
        (m : ℝ) * (((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * S2) := by
      have hc : 0 ≤ ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) := mul_nonneg hm1_pos.le hq2_nn
      have h1 : ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * W ^ 2 ≤
          ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * ((m : ℝ) * S2) := mul_le_mul_of_nonneg_left hcs hc
      linarith
    have hcomb : ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * W ^ 2 +
        (m : ℝ) * ((((m : ℝ) - 1) - (q : ℝ) ^ 2) * W ^ 2) =
        (((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2) * W ^ 2 := by ring
    have hdiff_nn : 0 ≤ ((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2 := by nlinarith only [hq1, hmq]
    have hsq_nn : 0 ≤ (m : ℝ) * (((m : ℝ) - 1) * t - (q : ℝ) * W) ^ 2 :=
      mul_nonneg hm_pos.le (sq_nonneg _)
    have hW2_term : 0 ≤ (((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2) * W ^ 2 :=
      mul_nonneg hdiff_nn (sq_nonneg W)
    linarith
  have hpos_prod : 0 < (m : ℝ) * ((m : ℝ) - 1) := mul_pos hm_pos hm1_pos
  nlinarith only [hpos_prod, hmul_nn]

/-- Base case: on the 2-vertex single arc `0 → 1`, `normUsqShift q = (t - q w 1)² + 2 w 0 w 1 ≥ 0`. -/
theorem normUsqShift_arc2 (q : ℕ) (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    0 ≤ normUsqShift q (fun i j : Fin 2 => i < j) w t := by
  have heq : normUsqShift q (fun i j : Fin 2 => i < j) w t =
      (t - (q : ℝ) * w 1) ^ 2 + 2 * (w 0 * w 1) := by
    unfold normUsqShift
    have ho0 : outN (fun a b : Fin 2 => a < b) 0 = {1} := by decide
    have ho1 : outN (fun a b : Fin 2 => a < b) 1 = ∅ := by decide
    simp [Fin.sum_univ_two, ho0, ho1]
    ring
  rw [heq]
  linarith [sq_nonneg (t - (q : ℝ) * w 1), mul_nonneg (hw 0) (hw 1)]

/-- Base case: on any edgeless digraph on a nonempty vertex set with `w ≥ 0`, `normUsqShift ≥ 0`. -/
theorem normUsqShift_empty {V : Type*} [Fintype V] [Nonempty V] (q : ℕ)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    0 ≤ normUsqShift q (fun _ _ : V => False) w t := by
  unfold normUsqShift
  have ho : ∀ u : V, outN (fun _ _ : V => False) u = ∅ := fun u => by ext v; simp [outN]
  simp only [ho, Finset.sum_empty, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hS2 : (∑ u : V, (w u) ^ 2) ≤ (∑ u : V, w u) ^ 2 := sum_sq_le_sq_sum_of_nonneg w hw
  nlinarith [sq_nonneg t]

/-! ### Part 16: Vector-Valued `QBQ` (`SPN` Dual), Doubly-Stochastic `PA` Master Theorem,
    Diregular Spectral-Gap Converse, and Unconditional All-`q` Interval & Tight Circulant Closures

Formalizes:
1. `vectorNormUsq` and `normUsq_of_vectorNormUsq`: vector-valued `QBQ` (`SPN` dual of
   `(J - q A)ᵀ (J - q A) - I`), whose nonnegativity on pairwise-nonnegative-inner-product vector
   weightings directly implies scalar `normUsqShift q D w (∑ w) ≥ 0` and hence literal `CH(q)`.
2. `vectorNormUsq_q2_nonneg`: unconditional vector-valued `QBQ` at `q = 2` for EVERY oriented
   graph (`(J - 2A)ᵀ(J - 2A) - I = (J - I - 2A)ᵀ(J - I - 2A) + 2(J - I - A - Aᵀ) ∈ SPN`).
3. `normUsqShift_of_diregular_spectral_gap`: exact converse of `normUsqShift_extremal_spectral_gap`
   for EVERY `r`-diregular digraph on `n ≥ qr + 1` vertices (all signed `w`, all `t ∈ ℝ`).
4. `normUsqShift_of_partition_perm_cover`: 3-line algebraic proof that any `r`-diregular digraph
   on `n = qr + 1` vertices admitting `q` permutations whose shifted out-neighborhoods partition
   `V \ {u}` satisfies `normUsqShift q D w t ≥ 0` for ALL signed `w` and ALL `t ∈ ℝ`.
5. `vectorNormUsq_of_doublyStochastic_PA` and `normUsqShift_of_doublyStochastic_PA`: master
   Jensen / Cauchy–Schwarz theorems proving BOTH vector-valued `QBQ` AND all-shift scalar
   `normUsqShift q D w t ≥ 0` whenever a sub-doubly-stochastic `P ≥ 0` satisfies `(PA)_{uu} = 0`
   and `q (PA)_{ux} ≤ 1`.
6. `normUsqShift_tightCirculant`, `vectorNormUsq_intervalCirculant`, and
   `normUsqShift_intervalCirculant`: unconditional all-`q`, all-`r` closures for EVERY tight
   circulant `C_{qr+1}(1..r)` (all signed `w`, all `t ∈ ℝ`, zero trigonometry!) and EVERY
   general interval circulant `C_n(1..r)` with `n ≥ qr + 1` (both Vector-QBQ and all-`t` scalar). -/

/-- Vector-valued `QBQ` / `SPN`-dual functional:
    `∑_u ‖(∑_x v_x) - q ∑_{z ∈ outN D u} v_z‖₂² - ∑_u ‖v_u‖₂²`.
    Nonnegativity for all vector families with `⟨v_u, v_z⟩ ≥ 0` is equivalent by SDP duality to
    `(J - q A)ᵀ (J - q A) - I ∈ PSD + ℝ_{≥0}^{n×n}` (`SPN`). -/
def vectorNormUsq {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) : ℝ :=
  (∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
    ∑ u : V, ∑ k : ι, (v u k) ^ 2

/-- Specialization of `vectorNormUsq` to 1D (`ι = Unit`) equals `normUsqShift` at `t = ∑ w`. -/
theorem normUsq_of_vectorNormUsq {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (hvec : 0 ≤ vectorNormUsq q D (fun u (_ : Unit) => w u)) :
    0 ≤ normUsqShift q D w (∑ u : V, w u) := by
  have heq : normUsqShift q D w (∑ u : V, w u) = vectorNormUsq q D (fun u (_ : Unit) => w u) := by
    unfold normUsqShift vectorNormUsq
    simp
  rw [heq]
  exact hvec

/-- **Unconditional Vector-Valued `QBQ` at `q = 2` (1-Line Exact `SPN` Decomposition):**
    For EVERY oriented graph `D` (`IsQFree D 2`) and EVERY vector weighting `v : V → ι → ℝ`
    with nonnegative Gram matrix `∀ u z, 0 ≤ ∑ k, v u k * v z k`, `0 ≤ vectorNormUsq 2 D v`. -/
theorem vectorNormUsq_q2_nonneg {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq 2 D v := by
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u z : V, D u z → ¬ D z u := fun u z h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨z, h1, u, h2, rfl⟩
  let g : V → ι → ℝ := fun u k =>
    (∑ x : V, v x k) - v u k - 2 * ∑ z ∈ outN D u, v z k
  have hsplit : vectorNormUsq 2 D v =
      (∑ u : V, ∑ k : ι, (g u k) ^ 2) + 2 * ∑ u : V, ∑ k : ι, v u k * g u k := by
    unfold vectorNormUsq
    have hterm : ∀ u : V, ∀ k : ι,
        ((∑ x : V, v x k) - (2 : ℕ) * ∑ z ∈ outN D u, v z k) ^ 2 - (v u k) ^ 2 =
          (g u k) ^ 2 + 2 * (v u k * g u k) := fun u k => by
      dsimp only [g]
      push_cast
      ring
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ u : V,
        (∑ k : ι, ((∑ x : V, v x k) - (2 : ℕ) * ∑ z ∈ outN D u, v z k) ^ 2) -
          (∑ k : ι, (v u k) ^ 2) =
        (∑ k : ι, (g u k) ^ 2) + 2 * (∑ k : ι, v u k * g u k) := fun u => by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm u, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  let G : V → V → ℝ := fun u z => ∑ k : ι, v u k * v z k
  have hG_sym : ∀ u z : V, G u z = G z u := fun u z => by
    dsimp only [G]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hcross_eq : (∑ u : V, ∑ k : ι, v u k * g u k) =
      ∑ u : V, ∑ z : V, (if u = z then 0 else if D u z then -G u z else G u z) := by
    have hrow : ∀ u : V, (∑ k : ι, v u k * g u k) =
        ∑ z : V, (if u = z then 0 else if D u z then -G u z else G u z) := by
      intro u
      have hterm : ∀ k : ι, v u k * g u k =
          ∑ z : V, v u k * (if u = z then 0 else if D u z then -v z k else v z k) := by
        intro k
        dsimp only [g]
        have hout : (∑ z ∈ outN D u, v z k) = ∑ z : V, if D u z then v z k else 0 :=
          sum_outN_eq D u (fun z => v z k)
        have hdiag : v u k = ∑ z : V, if u = z then v z k else 0 := by simp
        rw [hout, hdiag, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases huz : u = z
        · subst huz; simp [hirr u]
        · by_cases hduz : D u z
          · simp [huz, hduz]; ring
          · simp [huz, hduz]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases huz : u = z
      · simp [huz]
      · by_cases hduz : D u z
        · simp only [huz, ↓reduceIte, hduz, mul_neg, Finset.sum_neg_distrib]; rfl
        · simp only [huz, ↓reduceIte, hduz]; rfl
    simp_rw [hrow]
  have hcross_nn : 0 ≤ ∑ u : V, ∑ z : V, (if u = z then 0 else if D u z then -G u z else G u z) := by
    have hsplit_pair : ∀ u z : V,
        (if u = z then 0 else if D u z then -G u z else G u z) =
          (if ¬ u = z ∧ ¬ D u z ∧ ¬ D z u then G u z else 0) +
          ((if D z u then G u z else 0) - (if D u z then G u z else 0)) := by
      intro u z
      by_cases huz : u = z
      · subst huz; simp [hirr u]
      · by_cases hduz : D u z
        · simp [huz, hduz, hasym u z hduz]
        · by_cases hdzu : D z u
          · simp [huz, hduz, hdzu]
          · simp [huz, hduz, hdzu]
    simp_rw [hsplit_pair, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcancel : (∑ u : V, ∑ z : V, if D z u then G u z else 0) =
        ∑ u : V, ∑ z : V, if D u z then G u z else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hG_sym z u]
    have hne_nn : 0 ≤ ∑ u : V, ∑ z : V, if ¬ u = z ∧ ¬ D u z ∧ ¬ D z u then G u z else 0 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact hgram u z
        · exact le_rfl
    linarith
  have hg_nn : 0 ≤ ∑ u : V, ∑ k : ι, (g u k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsplit, hcross_eq]
  linarith

/-- **Exact Diregular Spectral-Gap Converse for `normUsqShift`:**
    For EVERY `r`-diregular digraph `D` on `n` vertices with `2 ≤ n` and `q * r + 1 ≤ n`,
    if `‖x‖₂² ≤ q² ‖A x‖₂²` for all `x ⊥ 1`, then `0 ≤ normUsqShift q D w t` for ALL signed
    `w : Fin n → ℝ` and ALL `t ∈ ℝ`. -/
theorem normUsqShift_of_diregular_spectral_gap {q r n : ℕ}
    (hn2 : 2 ≤ n) (hn : q * r + 1 ≤ n)
    (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (hgap : ∀ x : Fin n → ℝ, (∑ v, x v) = 0 →
      (∑ v, (x v) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ u, (∑ v ∈ outN D u, x v) ^ 2)
    (w : Fin n → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  let W : ℝ := ∑ v : Fin n, w v
  let α : ℝ := W / (n : ℝ)
  let x : Fin n → ℝ := fun v => w v - α
  have hx_sum : (∑ v : Fin n, x v) = 0 := by
    dsimp only [x, α, W]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (n : ℝ) * ((∑ v : Fin n, w v) / (n : ℝ)) = ∑ v : Fin n, w v :=
      mul_div_cancel₀ _ hn_pos.ne'
    linarith
  let Ax : Fin n → ℝ := fun u => ∑ v ∈ outN D u, x v
  have hsum_Ax : (∑ u : Fin n, Ax u) = 0 := by
    dsimp only [Ax]
    rw [sum_outN_eq_sum_inDeg_mul D x]
    have hconst : ∀ v : Fin n, ((inN D v).card : ℝ) * x v = (r : ℝ) * x v := fun v => by
      rw [(hreg v).2]
    simp_rw [hconst, ← Finset.mul_sum, hx_sum, mul_zero]
  have hAw : ∀ u : Fin n, (∑ v ∈ outN D u, w v) = (r : ℝ) * α + Ax u := fun u => by
    have hrew : ∀ v : Fin n, w v = α + x v := fun v => by dsimp only [x]; ring
    dsimp only [Ax]
    calc (∑ v ∈ outN D u, w v) = ∑ v ∈ outN D u, (α + x v) :=
          Finset.sum_congr rfl fun v _ => hrew v
      _ = (∑ _v ∈ outN D u, α) + ∑ v ∈ outN D u, x v := Finset.sum_add_distrib
      _ = (r : ℝ) * α + ∑ v ∈ outN D u, x v := by
          rw [Finset.sum_const, nsmul_eq_mul, (hreg u).1]
  have hS2 : (∑ v : Fin n, (w v) ^ 2) = (n : ℝ) * α ^ 2 + ∑ v : Fin n, (x v) ^ 2 := by
    have hterm : ∀ v : Fin n, (w v) ^ 2 = α ^ 2 + (2 * α) * x v + (x v) ^ 2 := fun v => by
      dsimp only [x]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hQ : (∑ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
      (n : ℝ) * (t - (q : ℝ) * (r : ℝ) * α) ^ 2 + (q : ℝ) ^ 2 * ∑ u : Fin n, (Ax u) ^ 2 := by
    have hterm : ∀ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 =
        (t - (q : ℝ) * (r : ℝ) * α) ^ 2 - (2 * (t - (q : ℝ) * (r : ℝ) * α) * (q : ℝ)) * Ax u +
          (q : ℝ) ^ 2 * (Ax u) ^ 2 := fun u => by rw [hAw u]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ax,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hW_eq : W = (n : ℝ) * α := by
    dsimp only [α]; exact (mul_div_cancel₀ W hn_pos.ne').symm
  have hgap_x : (∑ v : Fin n, (x v) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ u : Fin n, (Ax u) ^ 2 := hgap x hx_sum
  have hid : ((n : ℝ) - 1) * normUsqShift q D w t =
      (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 +
      (n : ℝ) * α ^ 2 * (((n : ℝ) - 1) ^ 2 - ((q : ℝ) * (r : ℝ)) ^ 2) +
      ((n : ℝ) - 1) * ((q : ℝ) ^ 2 * (∑ u : Fin n, (Ax u) ^ 2) - ∑ v : Fin n, (x v) ^ 2) := by
    unfold normUsqShift
    rw [hQ, hS2]
    change ((n : ℝ) - 1) * (((n : ℝ) * (t - (q : ℝ) * (r : ℝ) * α) ^ 2 +
        (q : ℝ) ^ 2 * ∑ u : Fin n, (Ax u) ^ 2) - t ^ 2 + W ^ 2 -
        ((n : ℝ) * α ^ 2 + ∑ v : Fin n, (x v) ^ 2)) = _
    rw [hW_eq]
    ring
  have hqr_le : (q : ℝ) * (r : ℝ) ≤ (n : ℝ) - 1 := by
    have : (q : ℝ) * (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hqr_nn : (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) := by positivity
  have hdiff_nn : 0 ≤ ((n : ℝ) - 1) ^ 2 - ((q : ℝ) * (r : ℝ)) ^ 2 := by
    nlinarith only [hqr_le, hqr_nn]
  have h1 : 0 ≤ (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (n : ℝ) * α ^ 2 * (((n : ℝ) - 1) ^ 2 - ((q : ℝ) * (r : ℝ)) ^ 2) :=
    mul_nonneg (mul_nonneg hn_pos.le (sq_nonneg α)) hdiff_nn
  have h3 : 0 ≤ ((n : ℝ) - 1) * ((q : ℝ) ^ 2 * (∑ u : Fin n, (Ax u) ^ 2) - ∑ v : Fin n, (x v) ^ 2) :=
    mul_nonneg hn1_pos.le (by linarith)
  have hprod_nn : 0 ≤ ((n : ℝ) - 1) * normUsqShift q D w t := by linarith
  nlinarith only [hn1_pos, hprod_nn]

/-- **3-Line Algebraic Partition-Permutation Theorem:**
    If an `r`-diregular digraph `D` on `n = q * r + 1` vertices (`q ≥ 1, r ≥ 1`) admits `q`
    permutations `π : Fin q → Equiv.Perm (Fin n)` whose shifted out-neighborhoods partition
    `V \ {u}` for every `u`, then `0 ≤ normUsqShift q D w t` for ALL signed `w` and ALL `t ∈ ℝ`. -/
theorem normUsqShift_of_partition_perm_cover {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (π : Fin q → Equiv.Perm (Fin (q * r + 1)))
    (hpart : ∀ u v : Fin (q * r + 1),
      (∑ j : Fin q, if D (π j u) v then (1 : ℝ) else 0) = if v = u then 0 else 1)
    (w : Fin (q * r + 1) → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  have hn2 : 2 ≤ q * r + 1 := by nlinarith
  refine normUsqShift_of_diregular_spectral_gap hn2 le_rfl D hreg ?_ w t
  intro x hx_sum
  let Ax : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, x v
  have hneg : ∀ u : Fin (q * r + 1), (∑ j : Fin q, Ax (π j u)) = -x u := by
    intro u
    have hrew : ∀ j : Fin q, Ax (π j u) = ∑ v : Fin (q * r + 1), (if D (π j u) v then (1 : ℝ) else 0) * x v :=
      fun j => by
        dsimp only [Ax]
        rw [sum_outN_eq D (π j u) x]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ v : Fin (q * r + 1),
        (∑ j : Fin q, (if D (π j u) v then (1 : ℝ) else 0) * x v) =
          (if v = u then 0 else 1) * x v := fun v => by
      rw [← Finset.sum_mul, hpart u v]
    simp_rw [hinner]
    have hsplit : (∑ v : Fin (q * r + 1), (if v = u then (0 : ℝ) else 1) * x v) =
        (∑ v : Fin (q * r + 1), x v) - x u := by
      have hterm : ∀ v : Fin (q * r + 1),
          (if v = u then (0 : ℝ) else 1) * x v = x v - if v = u then x v else 0 := fun v => by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp
    rw [hsplit, hx_sum, zero_sub]
  have hpt : ∀ u : Fin (q * r + 1), (x u) ^ 2 ≤ (q : ℝ) * ∑ j : Fin q, (Ax (π j u)) ^ 2 := by
    intro u
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq (fun _ : Fin q => (1 : ℝ)) (fun j => Ax (π j u))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [hneg u, neg_sq] at hcs
    exact hcs
  calc (∑ u : Fin (q * r + 1), (x u) ^ 2)
      ≤ ∑ u : Fin (q * r + 1), (q : ℝ) * ∑ j : Fin q, (Ax (π j u)) ^ 2 :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = (q : ℝ) * ∑ j : Fin q, ∑ u : Fin (q * r + 1), (Ax (π j u)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (q : ℝ) * ∑ _j : Fin q, ∑ u : Fin (q * r + 1), (Ax u) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => Equiv.sum_comp (π j) (fun u => (Ax u) ^ 2)
    _ = (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ax u) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Doubly-Stochastic `PA` Master Theorem (Vector-Valued `QBQ` / `SPN`):**
    If a sub-doubly-stochastic matrix `P ≥ 0` satisfies `(PA)_{uu} = 0` and `q (PA)_{ux} ≤ 1`
    for all `u, x`, then `0 ≤ vectorNormUsq q D v` for EVERY vector weighting with `⟨v_u, v_z⟩ ≥ 0`. -/
theorem vectorNormUsq_of_doublyStochastic_PA {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) = 1)
    (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (hPA_diag : ∀ u, (∑ z : V, P u z * (if D z u then (1 : ℝ) else 0)) = 0)
    (hPA_le : ∀ u x, (q : ℝ) * (∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) ≤ 1)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  let R : V → V → ℝ := fun u x =>
    1 - (q : ℝ) * ∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)
  have hR_diag : ∀ u : V, R u u = 1 := fun u => by dsimp only [R]; rw [hPA_diag u]; ring
  have hR_nn : ∀ u x : V, 0 ≤ R u x := fun u x => by dsimp only [R]; linarith [hPA_le u x]
  let Y : V → ι → ℝ := fun z k => (∑ x : V, v x k) - (q : ℝ) * ∑ x ∈ outN D z, v x k
  have hPY : ∀ u : V, ∀ k : ι, (∑ z : V, P u z * Y z k) = ∑ x : V, R u x * v x k := by
    intro u k
    have hY_rew : ∀ z : V, Y z k =
        ∑ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k := fun z => by
      dsimp only [Y]
      rw [sum_outN_eq D z (fun x => v x k)]
      have hterm : ∀ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k =
          v x k - (q : ℝ) * (if D z x then v x k else 0) := fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hY_rew, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ z : V, P u z * ((1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k) =
        (P u z - (q : ℝ) * (P u z * (if D z x then (1 : ℝ) else 0))) * v x k := fun z => by ring
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, hP_row u, ← Finset.mul_sum]
    rfl
  have hjensen : ∀ u : V, ∀ k : ι, (∑ z : V, P u z * Y z k) ^ 2 ≤ ∑ z : V, P u z * (Y z k) ^ 2 := by
    intro u k
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq
      (fun z => Real.sqrt (P u z)) (fun z => Real.sqrt (P u z) * Y z k)
    have hl : (∑ z : V, Real.sqrt (P u z) * (Real.sqrt (P u z) * Y z k)) = ∑ z : V, P u z * Y z k :=
      Finset.sum_congr rfl fun z _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hP_nn u z)]
    have hr1 : (∑ z : V, (Real.sqrt (P u z)) ^ 2) = 1 := by
      calc (∑ z : V, (Real.sqrt (P u z)) ^ 2) = ∑ z : V, P u z :=
            Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP_nn u z)
        _ = 1 := hP_row u
    have hr2 : (∑ z : V, (Real.sqrt (P u z) * Y z k) ^ 2) = ∑ z : V, P u z * (Y z k) ^ 2 :=
      Finset.sum_congr rfl fun z _ => by
        rw [mul_pow, Real.sq_sqrt (hP_nn u z)]
    rw [hl, hr1, one_mul, hr2] at hcs
    exact hcs
  have hstep1 : (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) ≤
      ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := by
    calc (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2)
        = ∑ u : V, ∑ k : ι, (∑ z : V, P u z * Y z k) ^ 2 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by rw [hPY u k]
      _ ≤ ∑ u : V, ∑ k : ι, ∑ z : V, P u z * (Y z k) ^ 2 :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => hjensen u k
      _ = ∑ z : V, (∑ u : V, P u z) * (∑ k : ι, (Y z k) ^ 2) := by
          have hswap : ∀ u : V, (∑ k : ι, ∑ z : V, P u z * (Y z k) ^ 2) =
              ∑ z : V, P u z * (∑ k : ι, (Y z k) ^ 2) := fun u => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ z : V, 1 * (∑ k : ι, (Y z k) ^ 2) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (hP_col z) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := by simp
  have hstep2 : ∀ u : V, (∑ k : ι, (v u k) ^ 2) ≤ ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2 := by
    intro u
    have hexp : (∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) =
        ∑ x : V, ∑ y : V, (R u x * R u y) * (∑ k : ι, v x k * v y k) := by
      have hk : ∀ k : ι, (∑ x : V, R u x * v x k) ^ 2 =
          ∑ x : V, ∑ y : V, (R u x * R u y) * (v x k * v y k) := fun k => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hexp]
    have hdiag_term : (∑ k : ι, (v u k) ^ 2) =
        (R u u * R u u) * (∑ k : ι, v u k * v u k) := by
      rw [hR_diag u, one_mul, one_mul]
      refine Finset.sum_congr rfl fun k _ => sq (v u k)
    rw [hdiag_term]
    have hnn_inner : ∀ x y : V, 0 ≤ (R u x * R u y) * (∑ k : ι, v x k * v y k) := fun x y =>
      mul_nonneg (mul_nonneg (hR_nn u x) (hR_nn u y)) (hgram x y)
    refine le_trans ?_ (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnn_inner x y)
      (Finset.mem_univ u))
    exact Finset.single_le_sum (fun y _ => hnn_inner u y) (Finset.mem_univ u)
  have hsum2 : (∑ u : V, ∑ k : ι, (v u k) ^ 2) ≤
      ∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2 := Finset.sum_le_sum fun u _ => hstep2 u
  unfold vectorNormUsq
  linarith

/-- **Doubly-Stochastic `PA` Master Theorem (All Shifts `t ∈ ℝ`):**
    Under the exact same sub-doubly-stochastic hypothesis `(PA)_{uu} = 0` and `q (PA)_{ux} ≤ 1`,
    `0 ≤ normUsqShift q D w t` holds for EVERY `w ≥ 0` and EVERY `t ∈ ℝ`! -/
theorem normUsqShift_of_doublyStochastic_PA {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) = 1)
    (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (hPA_diag : ∀ u, (∑ z : V, P u z * (if D z u then (1 : ℝ) else 0)) = 0)
    (hPA_le : ∀ u x, (q : ℝ) * (∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) ≤ 1)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  let W : ℝ := ∑ u : V, w u
  let S2 : ℝ := ∑ u : V, (w u) ^ 2
  have hS2_le : S2 ≤ W ^ 2 := sum_sq_le_sq_sum_of_nonneg w hw
  let B : V → ℝ := fun u => (q : ℝ) * ∑ z : V, P u z * ∑ x ∈ outN D z, w x
  have hB_eq : ∀ u : V, B u =
      ∑ x : V, ((q : ℝ) * ∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) * w x := by
    intro u
    dsimp only [B]
    have hrew : ∀ z : V, P u z * ∑ x ∈ outN D z, w x =
        ∑ x : V, (P u z * (if D z x then (1 : ℝ) else 0)) * w x := fun z => by
      rw [sum_outN_eq D z w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, mul_assoc]
  have hB_nn : ∀ u : V, 0 ≤ B u := fun u => by
    dsimp only [B]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun z _ => mul_nonneg (hP_nn u z) (Finset.sum_nonneg fun x _ => hw x))
  have hB_le : ∀ u : V, B u ≤ W - w u := fun u => by
    rw [hB_eq u]
    have hW_sub : W - w u = ∑ x : V, (if x = u then (0 : ℝ) else 1) * w x := by
      have hterm : ∀ x : V, (if x = u then (0 : ℝ) else 1) * w x = w x - if x = u then w x else 0 :=
        fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp [W]
    rw [hW_sub]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxu : x = u
    · subst hxu; rw [hPA_diag x]; simp
    · simp only [hxu, ↓reduceIte, one_mul]
      have h1 := hPA_le u x
      have h2 := hw x
      nlinarith only [h1, h2]
  have hjensen : (∑ u : V, (t - B u) ^ 2) ≤ ∑ z : V, (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 := by
    have hrow_eq : ∀ u : V, t - B u = ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) := fun u => by
      dsimp only [B]
      have hterm : ∀ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) =
          P u z * t - (q : ℝ) * (P u z * ∑ x ∈ outN D z, w x) := fun z => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_row u, one_mul, ← Finset.mul_sum]
    have hpt : ∀ u : V, (t - B u) ^ 2 ≤ ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 := by
      intro u
      rw [hrow_eq u]
      have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq
        (fun z => Real.sqrt (P u z))
        (fun z => Real.sqrt (P u z) * (t - (q : ℝ) * ∑ x ∈ outN D z, w x))
      have hl : (∑ z : V, Real.sqrt (P u z) * (Real.sqrt (P u z) * (t - (q : ℝ) * ∑ x ∈ outN D z, w x))) =
          ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) :=
        Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, Real.mul_self_sqrt (hP_nn u z)]
      have hr1 : (∑ z : V, (Real.sqrt (P u z)) ^ 2) = 1 := by
        calc (∑ z : V, (Real.sqrt (P u z)) ^ 2) = ∑ z : V, P u z :=
              Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP_nn u z)
          _ = 1 := hP_row u
      have hr2 : (∑ z : V, (Real.sqrt (P u z) * (t - (q : ℝ) * ∑ x ∈ outN D z, w x)) ^ 2) =
          ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 :=
        Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hP_nn u z)]
      rw [hl, hr1, one_mul, hr2] at hcs
      exact hcs
    calc (∑ u : V, (t - B u) ^ 2)
        ≤ ∑ u : V, ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 :=
          Finset.sum_le_sum fun u _ => hpt u
      _ = ∑ z : V, (∑ u : V, P u z) * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ z : V, 1 * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hP_col z) (sq_nonneg _)
      _ = ∑ z : V, (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 := by simp
  have hlower : 0 ≤ (∑ u : V, (t - B u) ^ 2) - t ^ 2 + W ^ 2 - S2 := by
    by_cases ht0 : t ≤ 0
    · let v0 : V := Classical.arbitrary V
      have hterm : t ^ 2 ≤ (t - B v0) ^ 2 := by nlinarith only [ht0, hB_nn v0]
      have hsum : t ^ 2 ≤ ∑ u : V, (t - B u) ^ 2 :=
        le_trans hterm (Finset.single_le_sum (f := fun u => (t - B u) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ v0))
      linarith
    push Not at ht0
    by_cases htW : W ≤ t
    · let c : ℝ := t - W
      have hc : 0 ≤ c := by dsimp only [c]; linarith
      have hpt : ∀ u : V, (w u + c) ^ 2 ≤ (t - B u) ^ 2 := fun u => by
        have h1 : w u + c ≤ t - B u := by dsimp only [c]; linarith [hB_le u]
        have h2 : 0 ≤ w u + c := by linarith [hw u, hc]
        nlinarith only [h1, h2]
      have hsum : (∑ u : V, (w u + c) ^ 2) ≤ ∑ u : V, (t - B u) ^ 2 :=
        Finset.sum_le_sum fun u _ => hpt u
      have hexp : (∑ u : V, (w u + c) ^ 2) = S2 + 2 * c * W + (Fintype.card V : ℝ) * c ^ 2 := by
        have hterm : ∀ u : V, (w u + c) ^ 2 = (w u) ^ 2 + (2 * c) * w u + c ^ 2 := fun u => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        rfl
      have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      have ht_eq : t = W + c := by dsimp only [c]; ring
      rw [ht_eq] at hsum ⊢
      nlinarith only [hsum, hexp, hcard, sq_nonneg c]
    push Not at htW
    by_cases hgap : S2 ≤ W ^ 2 - t ^ 2
    · have hnn : 0 ≤ ∑ u : V, (t - B u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    push Not at hgap
    have hW2t2_pos : 0 < W ^ 2 - t ^ 2 := by nlinarith only [ht0, htW]
    have hS2_pos : 0 < S2 := by linarith
    have hwB : (∑ u : V, w u * B u) ≤ W ^ 2 - S2 := by
      have h1 : (∑ u : V, w u * B u) ≤ ∑ u : V, w u * (W - w u) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hB_le u) (hw u)
      have h2 : (∑ u : V, w u * (W - w u)) = W ^ 2 - S2 := by
        have hterm : ∀ u : V, w u * (W - w u) = W * w u - (w u) ^ 2 := fun u => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [W, S2]; ring
      linarith
    have hdot : S2 - W * (W - t) ≤ ∑ u : V, w u * (t - B u) := by
      have hterm : ∀ u : V, w u * (t - B u) = t * w u - w u * B u := fun u => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change S2 - W * (W - t) ≤ t * W - ∑ u : V, w u * B u
      linarith
    have hlhs_pos : 0 < S2 - W * (W - t) := by nlinarith only [ht0, htW, hgap]
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq w (fun u => t - B u)
    have hsq_le : (S2 - W * (W - t)) ^ 2 ≤ (∑ u : V, w u * (t - B u)) ^ 2 := by
      nlinarith only [hlhs_pos, hdot]
    have halg : (S2 - W * (W - t)) ^ 2 =
        S2 * (S2 - (W ^ 2 - t ^ 2)) + (W - t) ^ 2 * (W ^ 2 - S2) := by ring
    have hextra : 0 ≤ (W - t) ^ 2 * (W ^ 2 - S2) := mul_nonneg (sq_nonneg _) (by linarith)
    have hprod_le : S2 * (S2 - (W ^ 2 - t ^ 2)) ≤ S2 * (∑ u : V, (t - B u) ^ 2) := by linarith
    have hfinal : S2 - (W ^ 2 - t ^ 2) ≤ ∑ u : V, (t - B u) ^ 2 := by
      nlinarith only [hS2_pos, hprod_le]
    linarith
  unfold normUsqShift
  change 0 ≤ (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 + W ^ 2 - S2
  linarith

/-- **Doubly-Stochastic `PA` Criterion for Clipped `POS-NORM-USQ(q)` (Jensen):**
    under the sub-doubly-stochastic hypotheses of `normUsqShift_of_doublyStochastic_PA`
    (`P ≥ 0`, unit row sums, column sums `≤ 1`, `(PA)_{uu} = 0`, `q (PA)_{ux} ≤ 1`), the clipped
    inequality `∑ w_u² ≤ ∑_u max(W - q (Aw)_u, 0)²` holds for every `w ≥ 0`. This supplies the
    implication `(4) ⇒ (3)` of the extremal rigidity theorem whenever such a `P` exists
    (e.g. for every interval circulant `C_n(1, …, r)` with `n ≥ qr + 1`). -/
theorem posNormUsq_of_doublyStochastic_PA {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) = 1)
    (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (hPA_diag : ∀ u, (∑ z : V, P u z * (if D z u then (1 : ℝ) else 0)) = 0)
    (hPA_le : ∀ u x, (q : ℝ) * (∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) ≤ 1)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) :
    (∑ u : V, (w u) ^ 2) ≤
      ∑ u : V, (max ((∑ v : V, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2 := by
  let W : ℝ := ∑ u : V, w u
  let y : V → ℝ := fun z => W - (q : ℝ) * ∑ x ∈ outN D z, w x
  let B : V → ℝ := fun u => (q : ℝ) * ∑ z : V, P u z * ∑ x ∈ outN D z, w x
  have hB_eq : ∀ u : V, B u =
      ∑ x : V, ((q : ℝ) * ∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) * w x := by
    intro u
    dsimp only [B]
    have hrew : ∀ z : V, P u z * ∑ x ∈ outN D z, w x =
        ∑ x : V, (P u z * (if D z x then (1 : ℝ) else 0)) * w x := fun z => by
      rw [sum_outN_eq D z w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, mul_assoc]
  have hB_le : ∀ u : V, B u ≤ W - w u := fun u => by
    rw [hB_eq u]
    have hW_sub : W - w u = ∑ x : V, (if x = u then (0 : ℝ) else 1) * w x := by
      have hterm : ∀ x : V, (if x = u then (0 : ℝ) else 1) * w x = w x - if x = u then w x else 0 :=
        fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp [W]
    rw [hW_sub]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxu : x = u
    · subst hxu; rw [hPA_diag x]; simp
    · simp only [hxu, ↓reduceIte, one_mul]
      have h1 := hPA_le u x
      have h2 := hw x
      nlinarith only [h1, h2]
  have hrow_eq : ∀ u : V, W - B u = ∑ z : V, P u z * y z := fun u => by
    dsimp only [B, y]
    have hterm : ∀ z : V, P u z * (W - (q : ℝ) * ∑ x ∈ outN D z, w x) =
        P u z * W - (q : ℝ) * (P u z * ∑ x ∈ outN D z, w x) := fun z => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_row u, one_mul, ← Finset.mul_sum]
  -- pointwise: w_u ≤ W - B_u ≤ ∑_z P_uz max(y_z, 0)
  have hpt : ∀ u : V, (w u) ^ 2 ≤ ∑ z : V, P u z * (max (y z) 0) ^ 2 := by
    intro u
    have h0 : 0 ≤ w u := hw u
    have h1 : w u ≤ W - B u := by linarith [hB_le u]
    have h2 : W - B u ≤ ∑ z : V, P u z * max (y z) 0 := by
      rw [hrow_eq u]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hP_nn u z)
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq
      (fun z => Real.sqrt (P u z)) (fun z => Real.sqrt (P u z) * max (y z) 0)
    have hl : (∑ z : V, Real.sqrt (P u z) * (Real.sqrt (P u z) * max (y z) 0)) =
        ∑ z : V, P u z * max (y z) 0 :=
      Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, Real.mul_self_sqrt (hP_nn u z)]
    have hr1 : (∑ z : V, (Real.sqrt (P u z)) ^ 2) = 1 := by
      calc (∑ z : V, (Real.sqrt (P u z)) ^ 2) = ∑ z : V, P u z :=
            Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP_nn u z)
        _ = 1 := hP_row u
    have hr2 : (∑ z : V, (Real.sqrt (P u z) * max (y z) 0) ^ 2) =
        ∑ z : V, P u z * (max (y z) 0) ^ 2 :=
      Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hP_nn u z)]
    rw [hl, hr1, one_mul, hr2] at hcs
    have hsq : (w u) ^ 2 ≤ (∑ z : V, P u z * max (y z) 0) ^ 2 := by
      have h3 : w u ≤ ∑ z : V, P u z * max (y z) 0 := le_trans h1 h2
      nlinarith only [h0, h3]
    exact le_trans hsq hcs
  calc (∑ u : V, (w u) ^ 2)
      ≤ ∑ u : V, ∑ z : V, P u z * (max (y z) 0) ^ 2 := Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ z : V, (∑ u : V, P u z) * (max (y z) 0) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ z : V, 1 * (max (y z) 0) ^ 2 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hP_col z) (sq_nonneg _)
    _ = ∑ u : V, (max ((∑ v : V, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2 := by simp [y, W]

/-- Interval circulant `C_n(1, …, r)`: `i → j` iff `1 ≤ (j + n - i) % n ≤ r`. -/
def intervalCirculant (n r : ℕ) (i j : Fin n) : Prop :=
  1 ≤ (j.val + n - i.val) % n ∧ (j.val + n - i.val) % n ≤ r

instance instDecidableRelIntervalCirculant (n r : ℕ) : DecidableRel (intervalCirculant n r) := by
  intro i j; unfold intervalCirculant; infer_instance

/-- Cyclic addition permutation `i ↦ (i + k) % n` on `Fin n`. -/
private def cyclicShiftPerm {n : ℕ} (hn : 0 < n) (k : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.val + (n - k % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    have hk := Nat.mod_lt k hn
    dsimp only
    rw [Nat.mod_add_mod, add_assoc]
    have hmod : (k + (n - k % n)) % n = 0 := by
      have h1 : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
      have hmul : n * (k / n + 1) = n * (k / n) + n := by ring
      have h2 : k + (n - k % n) = n * (k / n + 1) := by omega
      rw [h2, Nat.mul_mod_right]
    rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    have hk := Nat.mod_lt k hn
    dsimp only
    rw [Nat.mod_add_mod, add_assoc]
    have hmod : ((n - k % n) + k) % n = 0 := by
      have h1 : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
      have hmul : n * (k / n + 1) = n * (k / n) + n := by ring
      have h2 : (n - k % n) + k = n * (k / n + 1) := by omega
      rw [h2, Nat.mul_mod_right]
    rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]

/-- Helper: cyclic distance after shifting source by `k`. -/
private lemma cyclic_dist_shift {n : ℕ} (hn : 0 < n) (u v : Fin n) (k : ℕ) :
    (v.val + n - (u.val + k) % n) % n = ((v.val + n - u.val) % n + (n - k % n)) % n := by
  have hu := u.isLt
  have hv := v.isLt
  have hk := Nat.mod_lt k hn
  have hum : (u.val + k) % n < n := Nat.mod_lt _ hn
  have h1 : (v.val + n - (u.val + k) % n) + (u.val + k) % n = v.val + n := by omega
  have hmod1 : ((v.val + n - (u.val + k) % n) + (u.val + k)) % n = v.val % n := by
    have : (v.val + n - (u.val + k) % n) + (u.val + k) =
        v.val + n + n * ((u.val + k) / n) := by
      have hdiv := Nat.div_add_mod (u.val + k) n
      omega
    rw [this]
    have : v.val + n + n * ((u.val + k) / n) = v.val + n * (1 + (u.val + k) / n) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  set d := (v.val + n - u.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn
  have hmod2 : ((d + (n - k % n)) + (u.val + k)) % n = v.val % n := by
    have hd_add : (d + u.val) % n = v.val % n := by
      have hdu : (v.val + n - u.val) + u.val = v.val + n := by omega
      calc (d + u.val) % n = ((v.val + n - u.val) + u.val) % n := by rw [Nat.mod_add_mod]
        _ = (v.val + n) % n := by rw [hdu]
        _ = v.val % n := Nat.add_mod_right _ _
    have hk_add : ((n - k % n) + k) % n = 0 := by
      have hdiv := Nat.div_add_mod k n
      have hmul : n * (k / n + 1) = n * (k / n) + n := by ring
      have : (n - k % n) + k = n * (k / n + 1) := by omega
      rw [this, Nat.mul_mod_right]
    have hrearr : (d + (n - k % n)) + (u.val + k) = (d + u.val) + ((n - k % n) + k) := by omega
    rw [hrearr, Nat.add_mod, hd_add, hk_add, add_zero, Nat.mod_mod]
  set a := (v.val + n - (u.val + k) % n) % n
  set b := (d + (n - k % n)) % n
  have ha : a < n := Nat.mod_lt _ hn
  have hb : b < n := Nat.mod_lt _ hn
  have heq : (a + (u.val + k)) % n = (b + (u.val + k)) % n := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, hmod1, hmod2]
  by_contra hne
  have hsub : (a + (u.val + k) % n) % n = (b + (u.val + k) % n) % n := by
    rw [Nat.add_mod, Nat.add_mod (a := b), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
    exact heq
  set m := (u.val + k) % n
  have hm : m < n := Nat.mod_lt _ hn
  by_cases ha1 : a + m < n <;> by_cases hb1 : b + m < n
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hsub; omega
  · have : (b + m) % n = b + m - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt ha1, this] at hsub; omega
  · have : (a + m) % n = a + m - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this, Nat.mod_eq_of_lt hb1] at hsub; omega
  · have h1' : (a + m) % n = a + m - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2' : (b + m) % n = b + m - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at hsub; omega

/-- Helper: `intervalCirculant n r` is `r`-diregular whenever `r < n`. -/
private lemma intervalCirculant_diregular {n r : ℕ} (hrn : r < n) :
    ∀ u : Fin n, (outN (intervalCirculant n r) u).card = r ∧ (inN (intervalCirculant n r) u).card = r := by
  have hn : 0 < n := by omega
  intro u
  constructor
  · have hset : outN (intervalCirculant n r) u =
        Finset.univ.image (fun s : Fin r => (⟨(u.val + s.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
      ext v
      simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        set d := (v.val + n - u.val) % n
        refine ⟨⟨d - 1, by omega⟩, ?_⟩
        apply Fin.ext
        have hd_add : (u.val + d) % n = v.val := by
          have : (u.val + (v.val + n - u.val)) % n = v.val := by
            have h := u.isLt; have hv := v.isLt
            have heq : u.val + (v.val + n - u.val) = v.val + n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact this
        have hstep : u.val + (d - 1) + 1 = u.val + d := by omega
        dsimp only
        rw [hstep, hd_add]
      · rintro ⟨s, rfl⟩
        have hs := s.isLt
        have hdist : ((u.val + s.val + 1) % n + n - u.val) % n = s.val + 1 := by
          have h0 := cyclic_dist_shift hn ⟨0, hn⟩ ⟨(u.val + s.val + 1) % n, Nat.mod_lt _ hn⟩ u.val
          have hl : ((u.val + s.val + 1) % n + n - u.val) % n =
              ((u.val + s.val + 1) % n + n - (0 + u.val) % n) % n := by
            rw [zero_add, Nat.mod_eq_of_lt u.isLt]
          rw [hl, h0]
          have h1 : ((u.val + s.val + 1) % n + n - 0) % n = (u.val + s.val + 1) % n := by
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
          rw [h1, Nat.mod_add_mod]
          have h2 : u.val + s.val + 1 + (n - u.val % n) = (s.val + 1) + n := by
            rw [Nat.mod_eq_of_lt u.isLt]; omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [intervalCirculant]
        exact ⟨by omega, by omega⟩
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro s1 s2 h
      have hv : (u.val + s1.val + 1) % n = (u.val + s2.val + 1) % n := congrArg Fin.val h
      have h1 := s1.isLt; have h2 := s2.isLt; have hu := u.isLt
      apply Fin.ext
      by_cases c1 : u.val + s1.val + 1 < n <;> by_cases c2 : u.val + s2.val + 1 < n
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · have hmod2 : (u.val + s2.val + 1) % n = u.val + s2.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, hmod2] at hv; omega
      · have hmod1 : (u.val + s1.val + 1) % n = u.val + s1.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt c2] at hv; omega
      · have hmod1 : (u.val + s1.val + 1) % n = u.val + s1.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (u.val + s2.val + 1) % n = u.val + s2.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2] at hv; omega
  · have hset : inN (intervalCirculant n r) u =
        Finset.univ.image (fun s : Fin r => (⟨(u.val + (n - (s.val + 1))) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
      ext v
      simp only [inN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        set d := (u.val + n - v.val) % n
        refine ⟨⟨d - 1, by omega⟩, ?_⟩
        apply Fin.ext
        have hd_sub : (u.val + (n - d)) % n = v.val := by
          have hv := v.isLt; have hu := u.isLt
          have hdu : (v.val + d) % n = u.val := by
            have heq : v.val + (u.val + n - v.val) = u.val + n := by omega
            calc (v.val + d) % n = (v.val + (u.val + n - v.val)) % n := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (u.val + n) % n := by rw [heq]
              _ = u.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]
          have hd_lt : d < n := Nat.mod_lt _ hn
          calc (u.val + (n - d)) % n = ((v.val + d) % n + (n - d)) % n := by rw [hdu]
            _ = (v.val + d + (n - d)) % n := by rw [Nat.mod_add_mod]
            _ = (v.val + n) % n := by congr 1; omega
            _ = v.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        have hstep : d - 1 + 1 = d := by omega
        dsimp only
        rw [hstep, hd_sub]
      · rintro ⟨s, rfl⟩
        have hs := s.isLt
        have hdist : (u.val + n - (u.val + (n - (s.val + 1))) % n) % n = s.val + 1 := by
          rw [cyclic_dist_shift hn u u (n - (s.val + 1))]
          have hself : (u.val + n - u.val) % n = 0 := by
            have : u.val + n - u.val = n := by omega
            rw [this, Nat.mod_self]
          rw [hself, zero_add, Nat.mod_eq_of_lt (by omega : n - (s.val + 1) < n)]
          have hsub : n - (n - (s.val + 1)) = s.val + 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
        dsimp only [intervalCirculant]
        exact ⟨by omega, by omega⟩
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro s1 s2 h
      have hv : (u.val + (n - (s1.val + 1))) % n = (u.val + (n - (s2.val + 1))) % n :=
        congrArg Fin.val h
      have h1 := s1.isLt; have h2 := s2.isLt; have hu := u.isLt
      apply Fin.ext
      by_cases c1 : u.val + (n - (s1.val + 1)) < n <;> by_cases c2 : u.val + (n - (s2.val + 1)) < n
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · have hmod2 : (u.val + (n - (s2.val + 1))) % n = u.val + (n - (s2.val + 1)) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, hmod2] at hv; omega
      · have hmod1 : (u.val + (n - (s1.val + 1))) % n = u.val + (n - (s1.val + 1)) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt c2] at hv; omega
      · have hmod1 : (u.val + (n - (s1.val + 1))) % n = u.val + (n - (s1.val + 1)) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (u.val + (n - (s2.val + 1))) % n = u.val + (n - (s2.val + 1)) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2] at hv; omega

/-- Helper: shifted arc predicate on `intervalCirculant n r` under `cyclicShiftPerm hn (j * r)`. -/
private lemma intervalCirculant_shift_iff {q r n : ℕ} (hn : q * r + 1 ≤ n)
    (u v : Fin n) (j : Fin q) :
    intervalCirculant n r (cyclicShiftPerm (by omega) (j.val * r) u) v ↔
      j.val * r + 1 ≤ (v.val + n - u.val) % n ∧ (v.val + n - u.val) % n ≤ (j.val + 1) * r := by
  have hn_pos : 0 < n := by omega
  have hjr_lt : j.val * r < n := by
    have h1 : j.val + 1 ≤ q := j.isLt
    have h2 : (j.val + 1) * r ≤ q * r := Nat.mul_le_mul_right r h1
    nlinarith
  have hj1r_lt : (j.val + 1) * r < n := by
    have h1 : j.val + 1 ≤ q := j.isLt
    have h2 : (j.val + 1) * r ≤ q * r := Nat.mul_le_mul_right r h1
    omega
  set d := (v.val + n - u.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn_pos
  change 1 ≤ (v.val + n - (u.val + j.val * r) % n) % n ∧
      (v.val + n - (u.val + j.val * r) % n) % n ≤ r ↔
    j.val * r + 1 ≤ d ∧ d ≤ (j.val + 1) * r
  rw [cyclic_dist_shift hn_pos u v (j.val * r), Nat.mod_eq_of_lt hjr_lt]
  have hmul : (j.val + 1) * r = j.val * r + r := by ring
  by_cases hge : j.val * r ≤ d
  · have hmod : (d + (n - j.val * r)) % n = d - j.val * r := by
      have h1 : d + (n - j.val * r) = (d - j.val * r) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> omega
  · have hmod : (d + (n - j.val * r)) % n = d + n - j.val * r := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmod]
    constructor
    · intro ⟨_, h2⟩; omega
    · intro ⟨h1, _⟩; omega

/-- **Unconditional All-`q`, All-`r` Tight Circulant Closure (`normUsqShift ≥ 0`):**
    For EVERY `q ≥ 1`, EVERY `r ≥ 1`, EVERY signed `w : Fin (q * r + 1) → ℝ`, and EVERY `t ∈ ℝ`,
    `0 ≤ normUsqShift q (intervalCirculant (q * r + 1) r) w t`.
    Pure 3-line algebraic proof (zero trigonometry, zero complex numbers)! -/
theorem normUsqShift_tightCirculant {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (w : Fin (q * r + 1) → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q (intervalCirculant (q * r + 1) r) w t := by
  have hn_pos : 0 < q * r + 1 := by omega
  have hrn : r < q * r + 1 := by nlinarith
  refine normUsqShift_of_partition_perm_cover hq hr (intervalCirculant (q * r + 1) r)
    (intervalCirculant_diregular hrn) (fun j => cyclicShiftPerm hn_pos (j.val * r)) ?_ w t
  intro u v
  set d := (v.val + (q * r + 1) - u.val) % (q * r + 1)
  have hd_lt : d < q * r + 1 := Nat.mod_lt _ hn_pos
  have hcond : ∀ j : Fin q,
      intervalCirculant (q * r + 1) r (cyclicShiftPerm hn_pos (j.val * r) u) v ↔
        j.val * r + 1 ≤ d ∧ d ≤ (j.val + 1) * r :=
    fun j => intervalCirculant_shift_iff (le_refl (q * r + 1)) u v j
  by_cases hvu : v = u
  · subst hvu
    have hd0 : d = 0 := by
      dsimp only [d]
      have : v.val + (q * r + 1) - v.val = q * r + 1 := by omega
      rw [this, Nat.mod_self]
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ intervalCirculant (q * r + 1) r (cyclicShiftPerm hn_pos (j.val * r) v) v := by
      rw [hcond j, hd0]; omega
    simp [hnot]
  · simp only [hvu, ↓reduceIte]
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hu := u.isLt; have hv := v.isLt
      have hdiv : (q * r + 1) ∣ v.val + (q * r + 1) - u.val := Nat.dvd_of_mod_eq_zero hd0
      obtain ⟨k, hk⟩ := hdiv
      have : v.val = u.val := by
        rcases k with _ | _ | k
        · omega
        · omega
        · have hmul : (q * r + 1) * (k + 1 + 1) = (q * r + 1) * k + (q * r + 1) + (q * r + 1) := by ring
          omega
      exact hvu (Fin.ext this)
    have hq_pos : 0 < r := by omega
    have hd1 : d - 1 + 1 = d := by omega
    let j0 : Fin q := ⟨(d - 1) / r, by
      rw [Nat.div_lt_iff_lt_mul hq_pos]
      have : d ≤ q * r := by omega
      omega⟩
    have hj0_ok : intervalCirculant (q * r + 1) r (cyclicShiftPerm hn_pos (j0.val * r) u) v := by
      rw [hcond j0]
      have hdiv := Nat.div_add_mod (d - 1) r
      have hmod := Nat.mod_lt (d - 1) hq_pos
      have hcomm : (d - 1) / r * r = r * ((d - 1) / r) := Nat.mul_comm _ _
      dsimp only [j0]
      have hmul1 : ((d - 1) / r + 1) * r = r * ((d - 1) / r) + r := by ring
      omega
    have huniq : ∀ j : Fin q, j ≠ j0 →
        ¬ intervalCirculant (q * r + 1) r (cyclicShiftPerm hn_pos (j.val * r) u) v := by
      intro j hjne hok
      rw [hcond j] at hok
      rw [hcond j0] at hj0_ok
      have hne_val : j.val ≠ j0.val := fun h => hjne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have : j.val + 1 ≤ j0.val := hlt
        nlinarith
      · have : j0.val + 1 ≤ j.val := hgt
        nlinarith
    rw [Finset.sum_eq_single j0]
    · simp [hj0_ok]
    · intro j _ hjne; simp [huniq j hjne]
    · intro h; exact absurd (Finset.mem_univ j0) h

/-- Helper: build the doubly-stochastic shift matrix `P` for `intervalCirculant n r` (`n ≥ qr + 1`). -/
private lemma intervalCirculant_doublyStochastic {q r n : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hn : q * r + 1 ≤ n) :
    let P : Fin n → Fin n → ℝ := fun u z =>
      (∑ j : Fin q, if z = cyclicShiftPerm (by omega) (j.val * r) u then (1 : ℝ) else 0) / (q : ℝ)
    (∀ u z, 0 ≤ P u z) ∧
    (∀ u, (∑ z : Fin n, P u z) = 1) ∧
    (∀ z, (∑ u : Fin n, P u z) ≤ 1) ∧
    (∀ u, (∑ z : Fin n, P u z * (if intervalCirculant n r z u then (1 : ℝ) else 0)) = 0) ∧
    (∀ u x, (q : ℝ) * (∑ z : Fin n, P u z * (if intervalCirculant n r z x then (1 : ℝ) else 0)) ≤ 1) := by
  have hn_pos : 0 < n := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let π : Fin q → Equiv.Perm (Fin n) := fun j => cyclicShiftPerm hn_pos (j.val * r)
  let P : Fin n → Fin n → ℝ := fun u z =>
    (∑ j : Fin q, if z = π j u then (1 : ℝ) else 0) / (q : ℝ)
  have hPA_eval : ∀ u x : Fin n,
      (q : ℝ) * (∑ z : Fin n, P u z * (if intervalCirculant n r z x then (1 : ℝ) else 0)) =
        ∑ j : Fin q, if intervalCirculant n r (π j u) x then (1 : ℝ) else 0 := by
    intro u x
    dsimp only [P]
    rw [Finset.mul_sum]
    have hterm : ∀ z : Fin n,
        (q : ℝ) * (((∑ j : Fin q, if z = π j u then (1 : ℝ) else 0) / (q : ℝ)) *
          (if intervalCirculant n r z x then (1 : ℝ) else 0)) =
        ∑ j : Fin q, (if z = π j u then (1 : ℝ) else 0) *
          (if intervalCirculant n r z x then (1 : ℝ) else 0) := fun z => by
      rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne', Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (π j u)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ (π j u)) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u z
    exact div_nonneg (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num) hq_pos.le
  · intro u
    change (∑ z : Fin n, P u z) = 1
    dsimp only [P]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ j : Fin q, (∑ z : Fin n, if z = π j u then (1 : ℝ) else 0) = 1 := fun j => by
      simp
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hq_pos.ne']
  · intro z
    change (∑ u : Fin n, P u z) ≤ 1
    dsimp only [P]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ j : Fin q, (∑ u : Fin n, if z = π j u then (1 : ℝ) else 0) = 1 := fun j => by
      rw [Finset.sum_eq_single ((π j).symm z)]
      · simp
      · intro u _ hne
        have : z ≠ π j u := fun h => hne ((π j).symm_apply_eq.mpr h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ ((π j).symm z)) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hq_pos.ne', le_refl]
  · intro u
    change (∑ z : Fin n, P u z * (if intervalCirculant n r z u then (1 : ℝ) else 0)) = 0
    have hq_mul : (q : ℝ) * (∑ z : Fin n, P u z * (if intervalCirculant n r z u then (1 : ℝ) else 0)) = 0 := by
      rw [hPA_eval u u]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hd0 : (u.val + n - u.val) % n = 0 := by
        have : u.val + n - u.val = n := by omega
        rw [this, Nat.mod_self]
      have hnot : ¬ intervalCirculant n r (π j u) u := by
        rw [intervalCirculant_shift_iff hn u u j, hd0]; omega
      simp [hnot]
    exact (mul_eq_zero.mp hq_mul).resolve_left hq_pos.ne'
  · intro u x
    change (q : ℝ) * (∑ z : Fin n, P u z * (if intervalCirculant n r z x then (1 : ℝ) else 0)) ≤ 1
    rw [hPA_eval u x]
    set d := (x.val + n - u.val) % n
    by_cases hband : 1 ≤ d ∧ d ≤ q * r
    · have hr_pos : 0 < r := by omega
      have hd1 : d - 1 + 1 = d := by omega
      let j0 : Fin q := ⟨(d - 1) / r, by rw [Nat.div_lt_iff_lt_mul hr_pos]; omega⟩
      have huniq : ∀ j : Fin q, j ≠ j0 → ¬ intervalCirculant n r (π j u) x := by
        intro j hjne hok
        rw [intervalCirculant_shift_iff hn u x j] at hok
        change j.val * r + 1 ≤ d ∧ d ≤ (j.val + 1) * r at hok
        have hdiv := Nat.div_add_mod (d - 1) r
        have hmod := Nat.mod_lt (d - 1) hr_pos
        have hcomm : (d - 1) / r * r = r * ((d - 1) / r) := Nat.mul_comm _ _
        have hmul1 : ((d - 1) / r + 1) * r = r * ((d - 1) / r) + r := by ring
        have hj0_lo : j0.val * r + 1 ≤ d := by dsimp only [j0]; omega
        have hj0_hi : d ≤ (j0.val + 1) * r := by dsimp only [j0]; omega
        have hne_val : j.val ≠ j0.val := fun h => hjne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : j.val + 1 ≤ j0.val := hlt; nlinarith
        · have : j0.val + 1 ≤ j.val := hgt; nlinarith
      rw [Finset.sum_eq_single j0]
      · split_ifs <;> norm_num
      · intro j _ hjne; simp [huniq j hjne]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · have hzero : (∑ j : Fin q, if intervalCirculant n r (π j u) x then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ intervalCirculant n r (π j u) x := by
          rw [intervalCirculant_shift_iff hn u x j]
          intro ⟨h1, h2⟩
          have hj : j.val + 1 ≤ q := j.isLt
          have hle : (j.val + 1) * r ≤ q * r := Nat.mul_le_mul_right r hj
          exact hband ⟨by omega, by omega⟩
        simp [hnot]
      rw [hzero]; norm_num

/-- **Unconditional All-`q` Vector-Valued `QBQ` (`SPN`) on Every Interval Circulant `C_n(1..r)` (`n ≥ qr + 1`):**
    Covers even non-tight singular circulants such as `C_8(1,2)`, `C_12(1,2,3)`, `C_14(1,2,3,4)`. -/
theorem vectorNormUsq_intervalCirculant {q r n : ℕ} {ι : Type*} [Fintype ι]
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hn : q * r + 1 ≤ n)
    (v : Fin n → ι → ℝ) (hgram : ∀ u z : Fin n, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q (intervalCirculant n r) v := by
  have ⟨h1, h2, h3, h4, h5⟩ := intervalCirculant_doublyStochastic hq hr hn
  exact vectorNormUsq_of_doublyStochastic_PA q (intervalCirculant n r) _ h1 h2 h3 h4 h5 v hgram

/-- **Unconditional All-`q`, All-Shift `normUsqShift ≥ 0` on Every Interval Circulant `C_n(1..r)` (`n ≥ qr + 1`):**
    Holds for EVERY `w ≥ 0` and EVERY `t ∈ ℝ`! -/
theorem normUsqShift_intervalCirculant {q r n : ℕ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hn : q * r + 1 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ u, 0 ≤ w u) (t : ℝ) :
    0 ≤ normUsqShift q (intervalCirculant n r) w t := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have ⟨h1, h2, h3, h4, h5⟩ := intervalCirculant_doublyStochastic hq hr hn
  exact normUsqShift_of_doublyStochastic_PA q (intervalCirculant n r) _ h1 h2 h3 h4 h5 w hw t

/-- **Clipped `POS-NORM-USQ(q)` on Every Interval Circulant `C_n(1..r)` (`n ≥ qr + 1`):**
    the uniform shift average `P` is a doubly-stochastic `PA` witness, so the clipped inequality
    `∑ w_u² ≤ ∑_u max(W - q (Aw)_u, 0)²` holds for every `w ≥ 0`. -/
theorem posNormUsq_intervalCirculant {q r n : ℕ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hn : q * r + 1 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ u, 0 ≤ w u) :
    (∑ u : Fin n, (w u) ^ 2) ≤
      ∑ u : Fin n, (max ((∑ v : Fin n, w v) - (q : ℝ) * ∑ v ∈ outN (intervalCirculant n r) u, w v) 0) ^ 2 := by
  have ⟨h1, h2, h3, h4, h5⟩ := intervalCirculant_doublyStochastic hq hr hn
  exact posNormUsq_of_doublyStochastic_PA q (intervalCirculant n r) _ h1 h2 h3 h4 h5 w hw

/-- **Theorem T (Balanced Tournaments Are Purely PSD for `mquadShift`):**
    If a tournament `D` admits a strictly positive balanced weight `w₀ > 0` (`K w₀ = 0`,
    i.e., weighted out-degree equals weighted in-degree at every vertex), then:
    (1) every arc lies on a directed 3-cycle (`¬ freeArc D u v`), and
    (2) `0 ≤ mquadShift D x c` for EVERY *signed* `x : V → ℝ` and EVERY `c ∈ ℝ`!
    In particular, every regular tournament (and every tournament with a positive kernel vector)
    satisfies `M_Ψ ⪰ 0` unconditionally. -/
theorem mquadShift_of_balanced_tournament_signed {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D]
    (hirr : ∀ v, ¬ D v v) (hasym : ∀ u v, D u v → ¬ D v u)
    (htot : ∀ u v, u ≠ v → D u v ∨ D v u)
    (w₀ : V → ℝ) (hw₀_pos : ∀ u, 0 < w₀ u)
    (hbal : ∀ u, (∑ v ∈ outN D u, w₀ v) = ∑ v ∈ inN D u, w₀ v)
    (x : V → ℝ) (c : ℝ) :
    0 ≤ mquadShift D x c := by
  have hno_free : ∀ u v : V, ¬ freeArc D u v := by
    intro u v hfree
    have hduv : D u v := hfree.1
    have hne : u ≠ v := fun h => hirr u (h ▸ hduv)
    have hsub_out : outN D v ⊆ (outN D u).erase v := by
      intro z hz
      simp only [Finset.mem_erase, outN, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨fun hzv => hirr v (hzv ▸ hz), ?_⟩
      by_cases hzu : z = u
      · exact absurd (hzu ▸ hz) (hasym u v hduv)
      · rcases htot u z (Ne.symm hzu) with h | h
        · exact h
        · exact absurd ⟨z, hz, h⟩ hfree.2
    have hsub_in : inN D u ⊆ (inN D v).erase u := by
      intro z hz
      simp only [Finset.mem_erase, inN, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨fun hzu => hirr u (hzu ▸ hz), ?_⟩
      by_cases hzv : z = v
      · exact absurd (hzv ▸ hz) (hasym u v hduv)
      · rcases htot z v hzv with h | h
        · exact h
        · exact absurd ⟨z, h, hz⟩ hfree.2
    have hv_mem : v ∈ outN D u := by simp [outN, hduv]
    have hu_mem : u ∈ inN D v := by simp [inN, hduv]
    have hout_le : (∑ z ∈ outN D v, w₀ z) + w₀ v ≤ ∑ z ∈ outN D u, w₀ z := by
      have h1 : (∑ z ∈ outN D v, w₀ z) ≤ ∑ z ∈ (outN D u).erase v, w₀ z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_out (fun z _ _ => (hw₀_pos z).le)
      have h2 := Finset.add_sum_erase (outN D u) w₀ hv_mem
      linarith
    have hin_le : (∑ z ∈ inN D u, w₀ z) + w₀ u ≤ ∑ z ∈ inN D v, w₀ z := by
      have h1 : (∑ z ∈ inN D u, w₀ z) ≤ ∑ z ∈ (inN D v).erase u, w₀ z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_in (fun z _ _ => (hw₀_pos z).le)
      have h2 := Finset.add_sum_erase (inN D v) w₀ hu_mem
      linarith
    linarith [hbal u, hbal v, hw₀_pos u, hw₀_pos v]
  rw [tournament_mquadShift_eq D hirr hasym htot x c]
  have hF0 : (∑ u : V, ∑ v : V,
      haveI := Classical.propDecidable (freeArc D u v)
      if freeArc D u v then x u * x v else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    simp [hno_free u v]
  rw [hF0, mul_zero, sub_zero]
  let s : V → ℝ := fun u => (∑ v ∈ outN D u, x v) - ∑ v ∈ inN D u, x v
  have horth : (∑ u : V, w₀ u * s u) = 0 := by
    have h1 : (∑ u : V, w₀ u * ∑ v ∈ outN D u, x v) = ∑ v : V, x v * ∑ u ∈ inN D v, w₀ u := by
      have hl : ∀ u : V, w₀ u * ∑ v ∈ outN D u, x v = ∑ v : V, if D u v then w₀ u * x v else 0 := fun u => by
        rw [sum_outN_eq D u x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hr : ∀ v : V, x v * ∑ u ∈ inN D v, w₀ u = ∑ u : V, if D u v then w₀ u * x v else 0 := fun v => by
        rw [sum_inN_eq D v w₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [hl, hr]
      exact Finset.sum_comm
    have h2 : (∑ u : V, w₀ u * ∑ v ∈ inN D u, x v) = ∑ v : V, x v * ∑ u ∈ outN D v, w₀ u := by
      have hl : ∀ u : V, w₀ u * ∑ v ∈ inN D u, x v = ∑ v : V, if D v u then w₀ u * x v else 0 := fun u => by
        rw [sum_inN_eq D u x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hr : ∀ v : V, x v * ∑ u ∈ outN D v, w₀ u = ∑ u : V, if D v u then w₀ u * x v else 0 := fun v => by
        rw [sum_outN_eq D v w₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [hl, hr]
      exact Finset.sum_comm
    have hsub : (∑ u : V, w₀ u * s u) =
        (∑ u : V, w₀ u * ∑ v ∈ outN D u, x v) - ∑ u : V, w₀ u * ∑ v ∈ inN D u, x v := by
      dsimp only [s]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, h1, h2]
    have heq : (∑ v : V, x v * ∑ u ∈ inN D v, w₀ u) = ∑ v : V, x v * ∑ u ∈ outN D v, w₀ u :=
      Finset.sum_congr rfl fun v _ => by rw [hbal v]
    linarith
  by_cases hcard : Fintype.card V ≤ 1
  · have hzero : ∀ u : V, s u = 0 := fun u => by
      have hall : ∀ v : V, ¬ D u v ∧ ¬ D v u := fun v => by
        have huv : u = v := Fintype.card_le_one_iff.mp hcard u v
        subst huv; exact ⟨hirr u, hirr u⟩
      have ho : outN D u = ∅ := by ext v; simp [outN, (hall v).1]
      have hi : inN D u = ∅ := by ext v; simp [inN, (hall v).2]
      dsimp only [s]; rw [ho, hi]; simp
    let v0 : V := Classical.arbitrary V
    have hterm : c ^ 2 ≤ (s v0 - c) ^ 2 := by rw [hzero v0]; ring_nf; exact le_rfl
    have hsum : c ^ 2 ≤ ∑ u : V, (s u - c) ^ 2 :=
      le_trans hterm (Finset.single_le_sum (f := fun u => (s u - c) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ v0))
    change 0 ≤ (∑ u : V, (s u - c) ^ 2) - c ^ 2
    linarith
  push Not at hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  let W₀ : ℝ := ∑ u : V, w₀ u
  let S₂₀ : ℝ := ∑ u : V, (w₀ u) ^ 2
  have hS₂₀_pos : 0 < S₂₀ := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v0 : V := Classical.arbitrary V
    have h1 : 0 < (w₀ v0) ^ 2 := sq_pos_of_pos (hw₀_pos v0)
    have h2 : (w₀ v0) ^ 2 ≤ S₂₀ :=
      Finset.single_le_sum (f := fun u => (w₀ u) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v0)
    linarith
  have hS₂₀_le : S₂₀ ≤ W₀ ^ 2 := sum_sq_le_sq_sum_of_nonneg w₀ (fun u => (hw₀_pos u).le)
  let a : V → ℝ := fun u => 1 - (W₀ / S₂₀) * w₀ u
  have hdot : (∑ u : V, a u * s u) = ∑ u : V, s u := by
    have hterm : ∀ u : V, a u * s u = s u - (W₀ / S₂₀) * (w₀ u * s u) := fun u => by
      dsimp only [a]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, horth, mul_zero, sub_zero]
  have ha2 : (∑ u : V, (a u) ^ 2) = (Fintype.card V : ℝ) - W₀ ^ 2 / S₂₀ := by
    have hterm : ∀ u : V, (a u) ^ 2 =
        1 - (2 * (W₀ / S₂₀)) * w₀ u + (W₀ / S₂₀) ^ 2 * (w₀ u) ^ 2 := fun u => by
      dsimp only [a]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (Fintype.card V : ℝ) - 2 * (W₀ / S₂₀) * W₀ + (W₀ / S₂₀) ^ 2 * S₂₀ = _
    field_simp [hS₂₀_pos.ne']
    ring
  have hratio : 1 ≤ W₀ ^ 2 / S₂₀ := (one_le_div hS₂₀_pos).mpr hS₂₀_le
  have ha2_le : (∑ u : V, (a u) ^ 2) ≤ (Fintype.card V : ℝ) - 1 := by linarith
  have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq a s
  rw [hdot] at hcs
  have hs_sq_le : (∑ u : V, s u) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) * ∑ u : V, (s u) ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_right ha2_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hexp : (∑ u : V, (s u - c) ^ 2) - c ^ 2 =
      ((Fintype.card V : ℝ) - 1) * c ^ 2 - 2 * c * (∑ u : V, s u) + ∑ u : V, (s u) ^ 2 := by
    have hterm : ∀ u : V, (s u - c) ^ 2 = (s u) ^ 2 - (2 * c) * s u + c ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hmul_nn : 0 ≤ ((Fintype.card V : ℝ) - 1) * ((∑ u : V, (s u - c) ^ 2) - c ^ 2) := by
    rw [hexp]
    have hid : ((Fintype.card V : ℝ) - 1) *
        (((Fintype.card V : ℝ) - 1) * c ^ 2 - 2 * c * (∑ u : V, s u) + ∑ u : V, (s u) ^ 2) =
        (((Fintype.card V : ℝ) - 1) * c - ∑ u : V, s u) ^ 2 +
        (((Fintype.card V : ℝ) - 1) * (∑ u : V, (s u) ^ 2) - (∑ u : V, s u) ^ 2) := by ring
    rw [hid]
    have h1 : 0 ≤ (((Fintype.card V : ℝ) - 1) * c - ∑ u : V, s u) ^ 2 := sq_nonneg _
    linarith
  change 0 ≤ (∑ u : V, (s u - c) ^ 2) - c ^ 2
  nlinarith only [hn1_pos, hmul_nn]

/-! ### Part 17: Unification of `Φ_q` and `mSubMatForm`, Source-Padding Bridge,
    Contraction-`P` Master Theorem, Sink/DAG Closure, All-Shift Weak-Order `Ψ`,
    Separated Sullivan-2, and Direct `BCW(3)` / Eulerian `CH(3)` -/

/-- Helper: `matVec (adjMat D) w u = ∑ v ∈ outN D u, w v`. -/
private lemma matVec_adjMat_eq_sum_outN {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : V) :
    matVec (adjMat D) w u = ∑ v ∈ outN D u, w v := by
  rw [sum_outN_eq]
  dsimp only [matVec, adjMat]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

/-- **Exact Unification Identity (`normUsqShift` ↔ `mSubMatForm`):**
    For every `|V| ≥ 2`, every digraph `D`, every signed `w : V → ℝ`, and every `t ∈ ℝ`,
    `normUsqShift q D w t = mSubMatForm (adjMat D) q w + ((n - 1) t - q ∑ (Aw)_u)² / (n - 1)`.
    In particular, `min_{t ∈ ℝ} Φ_q(D, w, t) = mSubMatForm (adjMat D) q w`. -/
theorem normUsqShift_eq_mSubMatForm_add_sq {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    normUsqShift q D w t =
      mSubMatForm (adjMat D) q w +
      (((Fintype.card V : ℝ) - 1) * t - (q : ℝ) * ∑ u : V, ∑ v ∈ outN D u, w v) ^ 2 /
        ((Fintype.card V : ℝ) - 1) := by
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  unfold normUsqShift mSubMatForm
  simp_rw [matVec_adjMat_eq_sum_outN D w]
  have hsq : (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
      (Fintype.card V : ℝ) * t ^ 2 -
      2 * (q : ℝ) * t * (∑ u : V, ∑ v ∈ outN D u, w v) +
      (q : ℝ) ^ 2 * ∑ u : V, (∑ v ∈ outN D u, w v) ^ 2 := by
    have hterm : ∀ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 =
        t ^ 2 - (2 * (q : ℝ) * t) * (∑ v ∈ outN D u, w v) +
          (q : ℝ) ^ 2 * (∑ v ∈ outN D u, w v) ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsq]
  field_simp [hn1_ne]
  ring

/-- Immediate lower-bound corollary: `mSubMatForm (adjMat D) q w ≤ normUsqShift q D w t` for all `t`,
    with equality at `t* = q (∑ (Aw)_u) / (|V| - 1)`. -/
theorem mSubMatForm_le_normUsqShift {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    mSubMatForm (adjMat D) q w ≤ normUsqShift q D w t := by
  rw [normUsqShift_eq_mSubMatForm_add_sq hcard q D w t]
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hnn : 0 ≤ (((Fintype.card V : ℝ) - 1) * t - (q : ℝ) * ∑ u : V, ∑ v ∈ outN D u, w v) ^ 2 /
      ((Fintype.card V : ℝ) - 1) := div_nonneg (sq_nonneg _) hn1_pos.le
  linarith

/-- **Source-Padding Bridge (`t = W` Homogeneous Slice of `Φ_q` ⇒ Full Literal `CH`):**
    Even restricting `normUsqShift` to the `t = W` homogeneous slice at `w = 1` across all `q`-free
    digraphs implies `CH.CaccettaHaggkvistConjecture` (by padding any `n ≤ qr` counterexample with
    `qr - n` sources of out-degree `r`). -/
theorem literal_CH_of_normUsq_at_W
    (hslice : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
        IsQFree D q → 0 ≤ normUsqShift q D (fun _ => 1) (∑ _ : Fin m, (1 : ℝ))) :
    CH.CaccettaHaggkvistConjecture := by
  refine literal_CH_of_no_leastCounterexample ?_
  rintro q r n ⟨O⟩
  have hpinch := O.order_pinched
  have hq3 : 3 ≤ q := O.hq
  have hr2 : 2 ≤ r := hpinch.2.2.2
  have hn_le : n ≤ q * r := O.hnq
  have hq_mul : 3 * (r - 1) ≤ q * (r - 1) := Nat.mul_le_mul_right (r - 1) hq3
  have hr_lt_n : r < n := by omega
  have hqr_pos : 1 ≤ q * r := by nlinarith
  let D' : Fin (q * r) → Fin (q * r) → Prop := fun u v =>
    if hu : u.val < n then
      if hv : v.val < n then O.adjTrim ⟨u.val, hu⟩ ⟨v.val, hv⟩ else False
    else v.val < r
  have : DecidableRel D' := fun u v => by dsimp only [D']; infer_instance
  have htarget_lt : ∀ u v : Fin (q * r), D' u v → v.val < n := by
    intro u v huv
    dsimp only [D'] at huv
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte] at huv
      by_cases hv : v.val < n
      · exact hv
      · simp only [hv, ↓reduceDIte] at huv
    · simp only [hu, ↓reduceDIte] at huv
      omega
  have hwalk_end_lt : ∀ (k : ℕ) (u v : Fin (q * r)), 1 ≤ k → hasWalk D' k u v → v.val < n := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k ih =>
      intro u v _ ⟨w, huw, hwv⟩
      cases k with
      | zero =>
        change w = v at hwv
        subst hwv
        exact htarget_lt u w huw
      | succ k =>
        exact ih w v (by omega) hwv
  have hwalk_proj : ∀ (k : ℕ) (u v : Fin (q * r)) (hu : u.val < n) (hv : v.val < n),
      hasWalk D' k u v → hasWalk O.adjTrim k ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
    intro k
    induction k with
    | zero =>
      intro u v hu hv hw
      change u = v at hw
      subst hw
      rfl
    | succ k ih =>
      intro u v hu hv ⟨w, huw, hwv⟩
      have hw_lt : w.val < n := htarget_lt u w huw
      have harc : O.adjTrim ⟨u.val, hu⟩ ⟨w.val, hw_lt⟩ := by
        dsimp only [D'] at huw
        simpa [hu, hw_lt] using huw
      exact ⟨⟨w.val, hw_lt⟩, harc, ih w v hw_lt hv hwv⟩
  have hfree' : IsQFree D' q := by
    intro k hk1 hkq u hw
    have hu_lt : u.val < n := hwalk_end_lt k u u hk1 hw
    exact isQFree_mono O.hsub O.hfree k hk1 hkq ⟨u.val, hu_lt⟩ (hwalk_proj k u u hu_lt hu_lt hw)
  have hdeg' : ∀ u : Fin (q * r), (outN D' u).card = r := by
    intro u
    by_cases hu : u.val < n
    · let f : Fin n → Fin (q * r) := fun v => ⟨v.val, lt_of_lt_of_le v.isLt hn_le⟩
      have hf_inj : Function.Injective f :=
        fun a b hab => Fin.ext (congrArg (Fin.val : Fin (q * r) → ℕ) hab)
      have himg : outN D' u = (outN O.adjTrim ⟨u.val, hu⟩).image f := by
        ext v
        simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro huv
          have hv : v.val < n := htarget_lt u v huv
          dsimp only [D'] at huv
          simp only [hu, hv, ↓reduceDIte] at huv
          exact ⟨⟨v.val, hv⟩, huv, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩
          dsimp only [D', f]
          simp only [hu, a.isLt, ↓reduceDIte]
          exact ha
      rw [himg, Finset.card_image_of_injective _ hf_inj, O.hreg_trim ⟨u.val, hu⟩]
    · let g : Fin r → Fin (q * r) :=
        fun v => ⟨v.val, lt_of_lt_of_le (lt_trans v.isLt hr_lt_n) hn_le⟩
      have hg_inj : Function.Injective g :=
        fun a b hab => Fin.ext (congrArg (Fin.val : Fin (q * r) → ℕ) hab)
      have himg : outN D' u = (Finset.univ : Finset (Fin r)).image g := by
        ext v
        simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro huv
          dsimp only [D'] at huv
          simp only [hu, ↓reduceDIte] at huv
          exact ⟨⟨v.val, huv⟩, Fin.ext rfl⟩
        · rintro ⟨a, rfl⟩
          dsimp only [D', g]
          simp only [hu, ↓reduceDIte]
          exact a.isLt
      rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hnn := hslice q (q * r) hq3 hqr_pos D' hfree'
  unfold normUsqShift at hnn
  have hW : (∑ _ : Fin (q * r), (1 : ℝ)) = ((q * r : ℕ) : ℝ) := by simp
  have hout : ∀ u : Fin (q * r), (∑ _v ∈ outN D' u, (1 : ℝ)) = (r : ℝ) := fun u => by
    simp [hdeg' u]
  simp_rw [hW, hout] at hnn
  have hzero : (∑ _u : Fin (q * r), (((q * r : ℕ) : ℝ) - (q : ℝ) * (r : ℝ)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => ?_
    push_cast; ring
  rw [hzero] at hnn
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hnn
  have hqr_r : (0 : ℝ) < ((q * r : ℕ) : ℝ) := by exact_mod_cast hqr_pos
  linarith

/-- **Direct Bridge from Vector-Valued `Φ_q` (`SPN`) to Literal `CH`:** -/
theorem literal_CH_of_vectorNormUsq
    (hvec : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
        ∀ (v : Fin m → Unit → ℝ), (∀ u z, 0 ≤ ∑ k : Unit, v u k * v z k) →
          0 ≤ vectorNormUsq q D v) :
    CH.CaccettaHaggkvistConjecture := by
  refine literal_CH_of_normUsq_at_W fun q m hq hm D _ hf => ?_
  exact normUsq_of_vectorNormUsq q D (fun _ => 1)
    (hvec q m hq hm D hf (fun _ _ => 1) (fun _ _ => by norm_num))

/-- **General Contraction-`P` Master Theorem (Vector-Valued `Φ_q` / `SPN`):**
    Drops nonnegativity of `P`: for ANY Euclidean contraction `P` (`‖Py‖₂ ≤ ‖y‖₂`) satisfying
    `P (J - q A) ≥ I` entrywise, `0 ≤ vectorNormUsq q D v` for every nonnegative-Gram vector family. -/
theorem vectorNormUsq_of_contraction {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_contr : ∀ y : V → ℝ, (∑ u : V, (∑ z : V, P u z * y z) ^ 2) ≤ ∑ z : V, (y z) ^ 2)
    (hR_ge : ∀ u x : V, (if u = x then (1 : ℝ) else 0) ≤
      ∑ z : V, P u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)))
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  let R : V → V → ℝ := fun u x =>
    ∑ z : V, P u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))
  have hR_nn : ∀ u x : V, 0 ≤ R u x := fun u x => by
    have h := hR_ge u x
    split_ifs at h <;> linarith
  have hR_diag : ∀ u : V, 1 ≤ R u u := fun u => by simpa [R] using hR_ge u u
  let Y : V → ι → ℝ := fun z k => (∑ x : V, v x k) - (q : ℝ) * ∑ x ∈ outN D z, v x k
  have hPY : ∀ u : V, ∀ k : ι, (∑ z : V, P u z * Y z k) = ∑ x : V, R u x * v x k := by
    intro u k
    have hY_rew : ∀ z : V, Y z k =
        ∑ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k := fun z => by
      dsimp only [Y]
      rw [sum_outN_eq D z (fun x => v x k)]
      have hterm : ∀ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k =
          v x k - (q : ℝ) * (if D z x then v x k else 0) := fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hY_rew, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ z : V, P u z * ((1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k) =
        (P u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))) * v x k := fun z => by ring
    simp_rw [hterm, ← Finset.sum_mul]
    rfl
  have hstep1 : (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) ≤
      ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := by
    calc (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2)
        = ∑ u : V, ∑ k : ι, (∑ z : V, P u z * Y z k) ^ 2 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by rw [hPY u k]
      _ = ∑ k : ι, ∑ u : V, (∑ z : V, P u z * Y z k) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : ι, ∑ z : V, (Y z k) ^ 2 :=
          Finset.sum_le_sum fun k _ => hP_contr (fun z => Y z k)
      _ = ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := Finset.sum_comm
  have hstep2 : ∀ u : V, (∑ k : ι, (v u k) ^ 2) ≤ ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2 := by
    intro u
    have hexp : (∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) =
        ∑ x : V, ∑ y : V, (R u x * R u y) * (∑ k : ι, v x k * v y k) := by
      have hk : ∀ k : ι, (∑ x : V, R u x * v x k) ^ 2 =
          ∑ x : V, ∑ y : V, (R u x * R u y) * (v x k * v y k) := fun k => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hexp]
    have hdiag_le : (∑ k : ι, (v u k) ^ 2) ≤ (R u u * R u u) * (∑ k : ι, v u k * v u k) := by
      have hsq : (∑ k : ι, (v u k) ^ 2) = ∑ k : ι, v u k * v u k :=
        Finset.sum_congr rfl fun k _ => sq (v u k)
      have h1 : 1 ≤ R u u * R u u := by nlinarith [hR_diag u]
      have hnn : 0 ≤ ∑ k : ι, v u k * v u k := hgram u u
      rw [hsq]
      nlinarith
    have hnn_inner : ∀ x y : V, 0 ≤ (R u x * R u y) * (∑ k : ι, v x k * v y k) := fun x y =>
      mul_nonneg (mul_nonneg (hR_nn u x) (hR_nn u y)) (hgram x y)
    refine le_trans hdiag_le (le_trans ?_
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnn_inner x y) (Finset.mem_univ u)))
    exact Finset.single_le_sum (fun y _ => hnn_inner u y) (Finset.mem_univ u)
  have hsum2 : (∑ u : V, ∑ k : ι, (v u k) ^ 2) ≤
      ∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2 := Finset.sum_le_sum fun u _ => hstep2 u
  unfold vectorNormUsq
  linarith

/-- Every sub-doubly-stochastic nonnegative matrix is a Euclidean contraction. -/
theorem subDoublyStochastic_isContraction {V : Type*} [Fintype V]
    (P : V → V → ℝ) (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) ≤ 1) (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (y : V → ℝ) :
    (∑ u : V, (∑ z : V, P u z * y z) ^ 2) ≤ ∑ z : V, (y z) ^ 2 := by
  have hpt : ∀ u : V, (∑ z : V, P u z * y z) ^ 2 ≤ ∑ z : V, P u z * (y z) ^ 2 := fun u => by
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq
      (fun z => Real.sqrt (P u z)) (fun z => Real.sqrt (P u z) * y z)
    have hl : (∑ z : V, Real.sqrt (P u z) * (Real.sqrt (P u z) * y z)) = ∑ z : V, P u z * y z :=
      Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, Real.mul_self_sqrt (hP_nn u z)]
    have hr1 : (∑ z : V, (Real.sqrt (P u z)) ^ 2) = ∑ z : V, P u z :=
      Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP_nn u z)
    have hr2 : (∑ z : V, (Real.sqrt (P u z) * y z) ^ 2) = ∑ z : V, P u z * (y z) ^ 2 :=
      Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hP_nn u z)]
    rw [hl, hr1, hr2] at hcs
    have hy2_nn : 0 ≤ ∑ z : V, P u z * (y z) ^ 2 :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hP_nn u z) (sq_nonneg _)
    exact le_trans hcs (by nlinarith [hP_row u])
  calc (∑ u : V, (∑ z : V, P u z * y z) ^ 2)
      ≤ ∑ u : V, ∑ z : V, P u z * (y z) ^ 2 := Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ z : V, (∑ u : V, P u z) * (y z) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ z : V, 1 * (y z) ^ 2 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hP_col z) (sq_nonneg _)
    _ = ∑ z : V, (y z) ^ 2 := by simp

/-- **Unconditional Sink / DAG Closure for `normUsqShift` (All `q`, All `w ≥ 0`, All `t ∈ ℝ`):**
    If `D` has a sink `v₀` (`outN D v₀ = ∅`, e.g. every DAG, transitive tournament, or star),
    then `0 ≤ normUsqShift q D w t`. -/
theorem normUsqShift_of_sink {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v₀ : V) (hsink : outN D v₀ = ∅)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  have hclosed : ∀ u ∈ ({v₀} : Finset V), ∀ v, D u v → v ∈ ({v₀} : Finset V) := by
    intro u hu v huv
    rw [Finset.mem_singleton] at hu
    rw [hu] at huv
    have hmem : v ∈ outN D v₀ := mem_outN.mpr huv
    rw [hsink] at hmem
    exact False.elim (Finset.notMem_empty _ hmem)
  have hge := normUsqShift_outClosed_ge q D {v₀} hclosed w hw t
  have hsub0 : normUsqShift q (fun u v : {x // x ∈ ({v₀} : Finset V)} => D u.1 v.1)
      (fun u => w u.1) t = 0 := by
    unfold normUsqShift
    have hout_empty : ∀ u : {x // x ∈ ({v₀} : Finset V)},
        outN (fun a b : {x // x ∈ ({v₀} : Finset V)} => D a.1 b.1) u = ∅ := by
      intro ⟨u, hu⟩
      rw [Finset.mem_singleton] at hu
      ext y
      simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hdy
      have hdy' : D v₀ y.1 := hu ▸ hdy
      have hmem : y.1 ∈ outN D v₀ := mem_outN.mpr hdy'
      rw [hsink] at hmem
      exact Finset.notMem_empty _ hmem
    simp [hout_empty]
  linarith

/-- **Unconditional Sink / DAG Closure for Vector-Valued `Φ_q` (`SPN`, All `q`):**
    If `D` has a sink `v₀`, then `0 ≤ vectorNormUsq q D v` for every nonnegative-Gram vector family. -/
theorem vectorNormUsq_of_sink {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v₀ : V) (hsink : outN D v₀ = ∅)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  unfold vectorNormUsq
  have hterm : (∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D v₀, v z k) ^ 2) =
      ∑ x : V, ∑ y : V, ∑ k : ι, v x k * v y k := by
    rw [hsink]
    simp only [Finset.sum_empty, mul_zero, sub_zero]
    have hk : ∀ k : ι, (∑ x : V, v x k) ^ 2 = ∑ x : V, ∑ y : V, v x k * v y k := fun k => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    simp_rw [hk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hdiag : (∑ u : V, ∑ k : ι, (v u k) ^ 2) ≤ ∑ x : V, ∑ y : V, ∑ k : ι, v x k * v y k := by
    refine Finset.sum_le_sum fun x _ => ?_
    have heq : (∑ k : ι, (v x k) ^ 2) = ∑ k : ι, v x k * v x k :=
      Finset.sum_congr rfl fun k _ => sq (v x k)
    rw [heq]
    exact Finset.single_le_sum (fun y _ => hgram x y) (Finset.mem_univ x)
  have hle : (∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D v₀, v z k) ^ 2) ≤
      ∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 :=
    Finset.single_le_sum (f := fun u => ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2)
      (fun u _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ v₀)
  linarith

/-- **Exact All-Shift Sum-of-Squares Identity for `mquadShift` on Every Transitive Tournament `T_k`:**
    For every `k ≥ 1`, every signed `w : Fin k → ℝ`, and every `c ∈ ℝ`,
    `mquadShift (· < ·) w c = ∑ r : Fin (k - 1), (∑_{b > r} w b - ∑_{a ≤ r} w a - c)² ≥ 0`. -/
theorem mquadShift_transitive_tournament (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℝ) (c : ℝ) :
    mquadShift (fun i j : Fin k => i < j) w c =
      ∑ r : Fin (k - 1),
        ((∑ b : Fin k, if r.val < b.val then w b else 0) -
         (∑ a : Fin k, if a.val ≤ r.val then w a else 0) - c) ^ 2 := by
  let T : Fin k → Fin k → Prop := fun i j => i < j
  let s : Fin k → ℝ := fun i =>
    (∑ j : Fin k, if i < j then w j else 0) - (∑ j : Fin k, if j < i then w j else 0)
  let d : Fin (k - 1) → ℝ := fun r =>
    (∑ b : Fin k, if r.val < b.val then w b else 0) -
    (∑ a : Fin k, if a.val ≤ r.val then w a else 0)
  have hN2_empty : ∀ u : Fin k, exactSecondN T u = ∅ := by
    intro u; ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    obtain ⟨_, hnot, z, huz, hzv⟩ := mem_exactSecondN.mp hv
    exact hnot (lt_trans huz hzv)
  have hmquad0 : mquad T w = ∑ r : Fin (k - 1), (d r) ^ 2 := by
    have hbase := Mquad_transitive_tournament k w
    unfold mquad
    simp_rw [hN2_empty, Finset.sum_empty, Finset.sum_const_zero, mul_zero, zero_sub,
      sum_outN_eq T, sum_inN_eq T]
    have hA : (∑ u : Fin k, ∑ v : Fin k, if T u v then w u * w v else 0) =
        ∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0 := rfl
    have hsq_d : (∑ r : Fin (k - 1), (d r) ^ 2) =
        ∑ r : Fin (k - 1), ((∑ a : Fin k, if a.val ≤ r.val then w a else 0) -
          (∑ b : Fin k, if r.val < b.val then w b else 0)) ^ 2 :=
      Finset.sum_congr rfl fun r _ => by dsimp only [d]; ring
    rw [hA, hsq_d]
    linarith
  have hsum_s_eq_d : (∑ i : Fin k, s i) = ∑ r : Fin (k - 1), d r := by
    have hs_rew : (∑ i : Fin k, s i) =
        ∑ a : Fin k, w a * (((a.val : ℕ) : ℝ) - (((k - 1 - a.val : ℕ) : ℝ))) := by
      dsimp only [s]
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j : Fin k => if i < j then w j else 0),
          Finset.sum_comm (f := fun i j : Fin k => if j < i then w j else 0),
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : (∑ i : Fin k, if i < a then w a else 0) = ((a.val : ℕ) : ℝ) * w a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun i : Fin k => i < a)).card = a.val := by
          have himg : Finset.univ.filter (fun i : Fin k => i < a) =
              (Finset.range a.val).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) a.isLt⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi; exact ⟨i.val, hi, Fin.ext rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard
      have h2 : (∑ i : Fin k, if a < i then w a else 0) = ((k - 1 - a.val : ℕ) : ℝ) * w a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun i : Fin k => a < i)).card = k - 1 - a.val := by
          have himg : Finset.univ.filter (fun i : Fin k => a < i) =
              (Finset.range (k - 1 - a.val)).attach.image
                (fun x => ⟨a.val + 1 + x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi
              have : a.val < i.val := hi
              refine ⟨i.val - a.val - 1, by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨x, hx, rfl⟩; change a.val < a.val + 1 + x; omega
          rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard
      rw [h1, h2]; ring
    have hd_rew : (∑ r : Fin (k - 1), d r) =
        ∑ a : Fin k, w a * (((a.val : ℕ) : ℝ) - (((k - 1 - a.val : ℕ) : ℝ))) := by
      dsimp only [d]
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun (r : Fin (k - 1)) (b : Fin k) => if r.val < b.val then w b else 0),
          Finset.sum_comm (f := fun (r : Fin (k - 1)) (a : Fin k) => if a.val ≤ r.val then w a else 0),
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : (∑ r : Fin (k - 1), if r.val < a.val then w a else 0) = ((a.val : ℕ) : ℝ) * w a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun r : Fin (k - 1) => r.val < a.val)).card = a.val := by
          have himg : Finset.univ.filter (fun r : Fin (k - 1) => r.val < a.val) =
              (Finset.range a.val).attach.image
                (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; have := a.isLt; omega⟩) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hr; exact ⟨r.val, hr, Fin.ext rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard
      have h2 : (∑ r : Fin (k - 1), if a.val ≤ r.val then w a else 0) =
          ((k - 1 - a.val : ℕ) : ℝ) * w a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun r : Fin (k - 1) => a.val ≤ r.val)).card = k - 1 - a.val := by
          have himg : Finset.univ.filter (fun r : Fin (k - 1) => a.val ≤ r.val) =
              (Finset.range (k - 1 - a.val)).attach.image
                (fun x => ⟨a.val + x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hr
              have := r.isLt
              exact ⟨r.val - a.val, by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨x, hx, rfl⟩; dsimp; omega
          rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard
      rw [h1, h2]; ring
    rw [hs_rew, hd_rew]
  have hshift_L : mquadShift T w c = mquad T w - 2 * c * (∑ i : Fin k, s i) +
      (((k - 1 : ℕ) : ℝ)) * c ^ 2 := by
    unfold mquadShift mquad
    simp_rw [sum_outN_eq T, sum_inN_eq T]
    have hterm : ∀ i : Fin k, (s i - c) ^ 2 = (s i) ^ 2 - (2 * c) * s i + c ^ 2 := fun i => by ring
    change _ + (∑ i : Fin k, (s i - c) ^ 2) - c ^ 2 = _
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]; simp
    rw [hk_cast]
    dsimp only [s]
    ring
  have hshift_R : (∑ r : Fin (k - 1), (d r - c) ^ 2) =
      (∑ r : Fin (k - 1), (d r) ^ 2) - 2 * c * (∑ r : Fin (k - 1), d r) +
      (((k - 1 : ℕ) : ℝ)) * c ^ 2 := by
    have hterm : ∀ r : Fin (k - 1), (d r - c) ^ 2 = (d r) ^ 2 - (2 * c) * d r + c ^ 2 :=
      fun r => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change mquadShift T w c = ∑ r : Fin (k - 1), (d r - c) ^ 2
  rw [hshift_L, hshift_R, hmquad0, hsum_s_eq_d]

/-- **All-Shift Weak-Order Tournament Closure for `mquadShift` (All `w ≥ 0`, All `c ∈ ℝ`):**
    Upgrades `Mquad_weak_order_tournament` from `c = 0` to every shift `c ∈ ℝ` in ~30 lines via
    componentwise sign selection + `mquadShift_transitive_tournament`. -/
theorem mquadShift_weak_order_tournament {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {m : ℕ}
    (T : V → V → Prop) [DecidableRel T]
    (hori : OAI.SeymourSecondNeighborhood.IsOriented T)
    (htourn : ∀ u v : V, u ≠ v → T u v ∨ T v u)
    (comp : V → Fin m) (hsurj : Function.Surjective comp)
    (hord : ∀ u v : V, comp u < comp v → T u v)
    (htri : ∀ u v : V, comp u = comp v → T u v → ∃ z : V, T v z ∧ T z u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  classical
  have hirr : ∀ v, ¬ T v v := hori.loopless
  have hasym : ∀ u v, T u v → ¬ T v u := fun _ _ h1 h2 => hori.asymmetric h1 h2
  have hm1 : 1 ≤ m := by
    let v0 : V := Classical.arbitrary V
    have := (comp v0).isLt; omega
  let C : Fin m → Finset V := fun k => Finset.univ.filter (fun v => comp v = k)
  let Wc : Fin m → ℝ := fun k => ∑ v ∈ C k, w v
  have hfree_iff : ∀ u v : V, freeArc T u v ↔ comp u < comp v := by
    intro u v
    constructor
    · intro ⟨huv, hno3⟩
      rcases lt_trichotomy (comp u) (comp v) with hlt | heq | hgt
      · exact hlt
      · exact absurd (htri u v heq huv) hno3
      · exact absurd (hord v u hgt) (hasym u v huv)
    · intro hlt
      refine ⟨hord u v hlt, ?_⟩
      rintro ⟨z, hvz, hzu⟩
      have h1 : comp v ≤ comp z := by
        by_contra hlt2; push Not at hlt2
        exact hasym z v (hord z v hlt2) hvz
      have h2 : comp z ≤ comp u := by
        by_contra hlt2; push Not at hlt2
        exact hasym u z (hord u z hlt2) hzu
      exact not_lt_of_ge (le_trans h1 h2) hlt
  let s0 : Fin m → ℝ := fun k =>
    (∑ j : Fin m, if k < j then Wc j else 0) - (∑ j : Fin m, if j < k then Wc j else 0)
  let sint : V → ℝ := fun v =>
    (∑ y ∈ C (comp v), if T v y then w y else 0) - (∑ x ∈ C (comp v), if T x v then w x else 0)
  have hs_split : ∀ v : V,
      ((∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x)) = s0 (comp v) + sint v := by
    intro v
    have hout : (∑ y ∈ outN T v, w y) =
        (∑ j : Fin m, if comp v < j then Wc j else 0) +
        (∑ y ∈ C (comp v), if T v y then w y else 0) := by
      rw [sum_outN_eq T v w]
      have hpart : (∑ y : V, if T v y then w y else 0) =
          ∑ j : Fin m, ∑ y ∈ C j, if T v y then w y else 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (comp v)), add_comm]
      congr 1
      have hother : ∀ j ∈ Finset.univ.erase (comp v),
          (∑ y ∈ C j, if T v y then w y else 0) = if comp v < j then Wc j else 0 := by
        intro j hj
        have hne : j ≠ comp v := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hne.symm with hlt | hgt
        · rw [ite_eq_left hlt]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hjy : comp y = j := (Finset.mem_filter.mp hy).2
          rw [ite_eq_left (hord v y (hjy.symm ▸ hlt))]
        · rw [ite_eq_right (not_lt_of_gt hgt)]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hjy : comp y = j := (Finset.mem_filter.mp hy).2
          rw [ite_eq_right (hasym y v (hord y v (hjy.symm ▸ hgt)))]
      rw [Finset.sum_congr rfl hother]
      have hself : (if comp v < comp v then Wc (comp v) else 0) = 0 := by simp
      rw [← Finset.add_sum_erase Finset.univ (fun j => if comp v < j then Wc j else 0)
        (Finset.mem_univ (comp v)), hself, zero_add]
    have hin : (∑ x ∈ inN T v, w x) =
        (∑ j : Fin m, if j < comp v then Wc j else 0) +
        (∑ x ∈ C (comp v), if T x v then w x else 0) := by
      rw [sum_inN_eq T v w]
      have hpart : (∑ x : V, if T x v then w x else 0) =
          ∑ j : Fin m, ∑ x ∈ C j, if T x v then w x else 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (comp v)), add_comm]
      congr 1
      have hother : ∀ j ∈ Finset.univ.erase (comp v),
          (∑ x ∈ C j, if T x v then w x else 0) = if j < comp v then Wc j else 0 := by
        intro j hj
        have hne : j ≠ comp v := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ite_eq_left hlt]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hjx : comp x = j := (Finset.mem_filter.mp hx).2
          rw [ite_eq_left (hord x v (hjx.symm ▸ hlt))]
        · rw [ite_eq_right (not_lt_of_gt hgt)]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hjx : comp x = j := (Finset.mem_filter.mp hx).2
          rw [ite_eq_right (hasym v x (hord v x (hjx.symm ▸ hgt)))]
      rw [Finset.sum_congr rfl hother]
      have hself : (if comp v < comp v then Wc (comp v) else 0) = 0 := by simp
      rw [← Finset.add_sum_erase Finset.univ (fun j => if j < comp v then Wc j else 0)
        (Finset.mem_univ (comp v)), hself, zero_add]
    rw [hout, hin]; dsimp only [s0, sint]; ring
  have hcomp_lb : ∀ k : Fin m, (s0 k - c) ^ 2 ≤ ∑ v ∈ C k, (s0 k + sint v - c) ^ 2 := by
    intro k
    obtain ⟨v0, hv0⟩ := hsurj k
    have hv0C : v0 ∈ C k := Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩
    have hskew_k : (∑ v ∈ C k, w v * sint v) = 0 := by
      have heq : ∀ v ∈ C k, sint v =
          (∑ y ∈ C k, if T v y then w y else 0) - (∑ x ∈ C k, if T x v then w x else 0) := by
        intro v hv
        have hkv : comp v = k := (Finset.mem_filter.mp hv).2
        dsimp only [sint]; rw [hkv]
      have h1 : (∑ v ∈ C k, w v * sint v) =
          (∑ v ∈ C k, ∑ y ∈ C k, if T v y then w v * w y else 0) -
          (∑ v ∈ C k, ∑ x ∈ C k, if T x v then w v * w x else 0) := by
        rw [Finset.sum_congr rfl fun v hv => by rw [heq v hv]]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
      rw [h1, Finset.sum_comm (s := C k) (t := C k) (f := fun v x => if T x v then w v * w x else 0)]
      have h2 : (∑ x ∈ C k, ∑ v ∈ C k, if T x v then w v * w x else 0) =
          ∑ x ∈ C k, ∑ v ∈ C k, if T x v then w x * w v else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [h2, sub_self]
    by_cases hsign : 0 ≤ s0 k - c
    · have hex : ∃ u ∈ C k, 0 ≤ sint u := by
        by_contra hall; push Not at hall
        have hw0 : ∀ u ∈ C k, w u = 0 := fun u hu => by
          by_contra hne
          have hpos : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hne)
          have hlt : (∑ v ∈ C k, w v * sint v) < 0 :=
            (Finset.sum_lt_sum (fun v hv => mul_nonpos_of_nonneg_of_nonpos (hw v) (hall v hv).le)
              ⟨u, hu, mul_neg_of_pos_of_neg hpos (hall u hu)⟩).trans_eq (by simp)
          linarith
        have hs0 : sint v0 = 0 := by
          dsimp only [sint]; rw [hv0]
          have h1 : (∑ y ∈ C k, if T v0 y then w y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by simp [hw0 y hy]
          have h2 : (∑ x ∈ C k, if T x v0 then w x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hw0 x hx]
          rw [h1, h2, sub_self]
        linarith [hall v0 hv0C]
      obtain ⟨u, huC, hus⟩ := hex
      have hterm : (s0 k - c) ^ 2 ≤ (s0 k + sint u - c) ^ 2 := by nlinarith only [hsign, hus]
      exact le_trans hterm
        (Finset.single_le_sum (f := fun v => (s0 k + sint v - c) ^ 2) (fun _ _ => sq_nonneg _) huC)
    · push Not at hsign
      have hex : ∃ u ∈ C k, sint u ≤ 0 := by
        by_contra hall; push Not at hall
        have hw0 : ∀ u ∈ C k, w u = 0 := fun u hu => by
          by_contra hne
          have hpos : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hne)
          have hgt : 0 < ∑ v ∈ C k, w v * sint v :=
            (Finset.sum_lt_sum (fun v hv => mul_nonneg (hw v) (hall v hv).le)
              ⟨u, hu, mul_pos hpos (hall u hu)⟩).trans_eq' (by simp)
          linarith
        have hs0 : sint v0 = 0 := by
          dsimp only [sint]; rw [hv0]
          have h1 : (∑ y ∈ C k, if T v0 y then w y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by simp [hw0 y hy]
          have h2 : (∑ x ∈ C k, if T x v0 then w x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hw0 x hx]
          rw [h1, h2, sub_self]
        linarith [hall v0 hv0C]
      obtain ⟨u, huC, hus⟩ := hex
      have hterm : (s0 k - c) ^ 2 ≤ (s0 k + sint u - c) ^ 2 := by nlinarith only [hsign, hus]
      exact le_trans hterm
        (Finset.single_le_sum (f := fun v => (s0 k + sint v - c) ^ 2) (fun _ _ => sq_nonneg _) huC)
  have hsq_ge : (∑ k : Fin m, (s0 k - c) ^ 2) ≤
      ∑ v : V, ((∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x) - c) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcongr : (∑ v ∈ C k, ((∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x) - c) ^ 2) =
        ∑ v ∈ C k, (s0 k + sint v - c) ^ 2 :=
      Finset.sum_congr rfl fun v hv => by
        rw [hs_split v, (Finset.mem_filter.mp hv).2]
    rw [hcongr]
    exact hcomp_lb k
  have hF_eq : (∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then Wc i * Wc j else 0 := by
    simp_rw [hfree_iff]
    rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ u ∈ C i, (∑ v : V, if comp u < comp v then w u * w v else 0) =
        ∑ j : Fin m, if i < j then w u * Wc j else 0 := fun u hu => by
      have hiu : comp u = i := (Finset.mem_filter.mp hu).2
      rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · rw [ite_eq_left hij]
        have h1 : (∑ v ∈ C j, if comp u < comp v then w u * w v else 0) = ∑ v ∈ C j, w u * w v :=
          Finset.sum_congr rfl fun v hv => by rw [hiu, (Finset.mem_filter.mp hv).2, ite_eq_left hij]
        rw [h1, ← Finset.mul_sum]
      · rw [ite_eq_right hij]
        exact Finset.sum_eq_zero fun v hv => by rw [hiu, (Finset.mem_filter.mp hv).2, ite_eq_right hij]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, ← Finset.sum_mul]; rfl
    · simp [hij]
  have hbase_nn : 0 ≤ mquadShift (fun i j : Fin m => i < j) Wc c := by
    rw [mquadShift_transitive_tournament m hm1 Wc c]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbase_eq : mquadShift (fun i j : Fin m => i < j) Wc c =
      (∑ k : Fin m, (s0 k - c) ^ 2) - c ^ 2 -
      2 * ∑ i : Fin m, ∑ j : Fin m, if i < j then Wc i * Wc j else 0 := by
    rw [tournament_mquadShift_eq (fun i j : Fin m => i < j)
      (fun v => lt_irrefl v) (fun u v h => not_lt_of_gt h) (fun u v h => lt_or_gt_of_ne h) Wc c]
    have hfree_lt : ∀ i j : Fin m, freeArc (fun a b : Fin m => a < b) i j ↔ i < j := fun i j => by
      constructor
      · exact fun h => h.1
      · intro hij; refine ⟨hij, ?_⟩
        rintro ⟨z, hjz, hzi⟩; exact not_lt_of_gt (lt_trans hij hjz) hzi
    have hsum_f : (∑ i : Fin m, ∑ j : Fin m,
        haveI := Classical.propDecidable (freeArc (fun a b : Fin m => a < b) i j)
        if freeArc (fun a b : Fin m => a < b) i j then Wc i * Wc j else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then Wc i * Wc j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : freeArc (fun a b : Fin m => a < b) i j
        · simp [h, (hfree_lt i j).mp h]
        · simp [h, mt (hfree_lt i j).mpr h]
    rw [hsum_f]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_outN_eq (fun a b : Fin m => a < b), sum_inN_eq (fun a b : Fin m => a < b)]
  rw [tournament_mquadShift_eq T hirr hasym htourn w c]
  have hF_congr : (∑ u : V, ∑ v : V,
      haveI := Classical.propDecidable (freeArc T u v)
      if freeArc T u v then w u * w v else 0) =
      ∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0 :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      by_cases h : freeArc T u v <;> simp [h]
  rw [hF_congr, hF_eq]
  linarith

/-- **Sullivan-2 Without `3`-Freeness for Out-Regular Oriented Graphs Without Transitive Triangles:**
    Requires ONLY `IsQFree D 2` (oriented) + no transitive triangles + `r`-out-regular (`r ≥ 1`),
    holding even on dense blowups of directed 3-cycles where Mantel's theorem fails. -/
theorem sullivan2_outRegular_no_transitive_triangle {V : Type*} [Fintype V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    {r : ℕ} (hr : 0 < r) (hreg : ∀ u : V, (outN D u).card = r) :
    ∃ v : V, 2 * r ≤ (outBall (revAdj D) 2 v).card := by
  classical
  have hineq := sullivan2_beta1_outRegular_no_transitive_triangle D hf ht hreg
  have hnonneg : 0 ≤ ∑ v : V, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have hsum_ge : (0 : ℝ) ≤ ∑ v : V, ((inN D v).card : ℝ) *
      (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) :=
    hnonneg.trans hineq
  have hex_v : ∃ v : V, 2 * r ≤ (exactSecondN (revAdj D) v).card + (inN D v).card := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ v : V,
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) < 0 := by
      intro v
      have hcast : (((exactSecondN (revAdj D) v).card + (inN D v).card : ℕ) : ℝ) <
          ((2 * r : ℕ) : ℝ) := Nat.cast_lt.mpr (hall v)
      push_cast at hcast; linarith
    have hsum_pos : (0 : ℕ) < ∑ v : V, (inN D v).card := by
      rw [sum_inN_card_eq_sum_outN_card]
      simp_rw [hreg]
      simp [Nat.mul_pos Fintype.card_pos hr]
    obtain ⟨v0, _, hv0_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    have hsum_lt : (∑ v : V, ((inN D v).card : ℝ) *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ))) < 0 := by
      refine (Finset.sum_lt_sum (s := Finset.univ)
          (f := fun v => ((inN D v).card : ℝ) *
            (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)))
          (g := fun _ => (0 : ℝ))
          (fun v _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hlt_all v).le)
          ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0_pos)) (hlt_all v0)⟩).trans_eq (by simp)
    linarith
  obtain ⟨v, hv⟩ := hex_v
  have hin_eq : (outN (revAdj D) v).card = (inN D v).card := by congr 1
  have hb2 := outN_card_add_exactSecondN_le_outBall2 (revAdj D) v
  rw [hin_eq] at hb2
  exact ⟨v, by omega⟩

/-- **Unconditional `BCW(3)` and Min-In/Out-Degree `CH(3)` Directly from SNC (No Minimality):**
    Every `3`-free digraph on `n` vertices with `δ⁺ ≥ r` and `δ⁻ ≥ r` (in particular every
    `r`-diregular or Eulerian `3`-free digraph) satisfies `3 * r < n`. -/
theorem ch3_of_minOut_minIn_snc {r n : ℕ} (hn : 0 < n)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 3)
    (hdeg : ∀ v : Fin n, r ≤ (outN D v).card ∧ r ≤ (inN D v).card) :
    3 * r < n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hori : OAI.SeymourSecondNeighborhood.IsOriented D :=
    ⟨fun v => isQFree_irrefl (by omega) hfree v, fun huv => isQFree_asym (by omega) hfree huv⟩
  obtain ⟨v, hv⟩ := weighted_secondNeighborhood_nat D hori (fun _ => 1) (fun _ => Nat.zero_lt_one)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hv
  have h1_eq : (OAI.SeymourSecondNeighborhood.firstNeighbors D v).card = (outN D v).card := by
    congr 1; ext u; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
  have h2_sub : OAI.SeymourSecondNeighborhood.firstNeighbors D v ∪
      OAI.SeymourSecondNeighborhood.secondNeighbors D v ⊆ outBall D 2 v := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, 1, le_rfl, by decide,
        ⟨u, OAI.SeymourSecondNeighborhood.mem_firstNeighbors.mp h1, rfl⟩⟩
    · obtain ⟨_, _, z, hvz, hzu⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, 2, by decide, le_rfl, ⟨z, hvz, u, hzu, rfl⟩⟩
  have hdisj12 := OAI.SeymourSecondNeighborhood.first_second_disjoint D v
  have hball2_ge : 2 * r ≤ (outBall D 2 v).card := by
    have hcard := Finset.card_le_card h2_sub
    rw [Finset.card_union_of_disjoint hdisj12, h1_eq] at hcard
    have := (hdeg v).1
    omega
  have hdisj : Disjoint (outBall D 2 v) (inN D v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨_, k, hk1, hk2, hw⟩ := Finset.mem_filter.mp hu1
    exact hfree (k + 1) (by omega) (by omega) v (hasWalk_append (j := k) (k := 1) hw ⟨v, mem_inN.mp hu2, rfl⟩)
  have hsub : outBall D 2 v ∪ inN D v ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    rintro rfl
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact not_mem_outBall_self (by decide : 2 ≤ 3) hfree u h1
    · exact isQFree_irrefl (by decide : 1 ≤ 3) hfree u (mem_inN.mp h2)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hc
  have := (hdeg v).2
  omega

/-- Direct bridge: on any 3-free digraph without transitive triangles, `Φ_3(D, w, t) ≥ 0` holds for
    every Eulerian nonnegative weight `w ≥ 0` and every `t ∈ ℝ`. -/
theorem normUsqShift_q3_of_no_transitive_triangle_eulerian {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (heul : ∀ v, (∑ y ∈ outN D v, w y) = ∑ x ∈ inN D v, w x) (t : ℝ) :
    0 ≤ normUsqShift 3 D w t := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf k hk1 (by omega)
  have hE := conjectureE_of_no_transitive_triangle_eulerian D hf2 ht w hw heul
  have hE' : (∑ u : V, w u * ∑ v ∈ outN D u, w v) ≤ ∑ u : V, w u * ∑ v ∈ exactSecondN D u, w v := by
    simpa only [Finset.mul_sum] using hE
  exact normUsqShift_q3_of_weighted_conjE D hf w hw t hE'

/-- Direct bridge: on any oriented graph without transitive triangles, `Ψ(D, w, c) ≥ 0` holds for
    every Eulerian nonnegative weight `w ≥ 0` and every `c ∈ ℝ`. -/
theorem mquadShift_of_no_transitive_triangle_eulerian {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (heul : ∀ v, (∑ y ∈ outN D v, w y) = ∑ x ∈ inN D v, w x) (c : ℝ) :
    0 ≤ mquadShift D w c := by
  have hE := conjectureE_of_no_transitive_triangle_eulerian D hf ht w hw heul
  exact mquadShift_of_conjectureE_nonneg D w hw c hE

/-! ### Part 18: Symmetrized Contraction-`U` Master Theorem, All-Shift Vector `Φ_q`
    Modular Substitution & Strong-Connectivity Reduction, Strict Tight-Circulant
    Spectral Gap, and No-Tight-Boundary-Zero Theorem -/

/-- **Symmetrized Contraction-`U` Master Theorem (Unifies `q = 2` Exact `SPN` and Contraction-`P`):**
    For ANY Euclidean contraction `U : V → V → ℝ` (`‖Uy‖₂ ≤ ‖y‖₂`) satisfying the symmetrized
    entrywise inequality `(U (J - q A))_{ux} + (U (J - q A))_{xu} ≥ 2 · 1_{u=x}`,
    `0 ≤ vectorNormUsq q D v` for every nonnegative-Gram vector family (`M_{Φ_q}(D) ∈ SPN`).
    Taking `U = I` at `q = 2` recovers `vectorNormUsq_q2_nonneg` immediately. -/
theorem vectorNormUsq_of_symContraction {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (U : V → V → ℝ)
    (hU_contr : ∀ y : V → ℝ, (∑ u : V, (∑ z : V, U u z * y z) ^ 2) ≤ ∑ z : V, (y z) ^ 2)
    (hSym_ge : ∀ u x : V, (if u = x then (2 : ℝ) else 0) ≤
      (∑ z : V, U u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))) +
      (∑ z : V, U x z * (1 - (q : ℝ) * (if D z u then (1 : ℝ) else 0))))
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  let R : V → V → ℝ := fun u x =>
    ∑ z : V, U u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))
  let G : V → V → ℝ := fun u x => ∑ k : ι, v u k * v x k
  let Y : V → ι → ℝ := fun z k => (∑ x : V, v x k) - (q : ℝ) * ∑ x ∈ outN D z, v x k
  have hG_sym : ∀ u x : V, G u x = G x u := fun u x =>
    Finset.sum_congr rfl fun k _ => mul_comm (v u k) (v x k)
  have hUY : ∀ u : V, ∀ k : ι, (∑ z : V, U u z * Y z k) = ∑ x : V, R u x * v x k := by
    intro u k
    have hY_rew : ∀ z : V, Y z k =
        ∑ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k := fun z => by
      dsimp only [Y]
      rw [sum_outN_eq D z (fun x => v x k)]
      have hterm : ∀ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k =
          v x k - (q : ℝ) * (if D z x then v x k else 0) := fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hY_rew, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ z : V, U u z * ((1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k) =
        (U u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))) * v x k := fun z => by ring
    simp_rw [hterm, ← Finset.sum_mul]
    rfl
  have hstep1 : (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) ≤
      ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := by
    calc (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2)
        = ∑ u : V, ∑ k : ι, (∑ z : V, U u z * Y z k) ^ 2 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by rw [hUY u k]
      _ = ∑ k : ι, ∑ u : V, (∑ z : V, U u z * Y z k) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : ι, ∑ z : V, (Y z k) ^ 2 :=
          Finset.sum_le_sum fun k _ => hU_contr (fun z => Y z k)
      _ = ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := Finset.sum_comm
  have hsq_lb : ∀ u : V, ∀ k : ι,
      2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2) ≤
        (∑ x : V, R u x * v x k) ^ 2 - (v u k) ^ 2 := fun u k => by
    have hnn : 0 ≤ ((∑ x : V, R u x * v x k) - v u k) ^ 2 := sq_nonneg _
    nlinarith only [hnn]
  have hcross_eq : (∑ u : V, ∑ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2)) =
      ∑ u : V, ∑ x : V, (R u x + R x u - if u = x then (2 : ℝ) else 0) * G u x := by
    have h1 : (∑ u : V, ∑ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2)) =
        2 * (∑ u : V, ∑ x : V, R u x * G u x) - 2 * (∑ u : V, G u u) := by
      have hA : (∑ u : V, ∑ k : ι, v u k * (∑ x : V, R u x * v x k)) =
          ∑ u : V, ∑ x : V, R u x * G u x := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hinner : ∀ k : ι, v u k * (∑ x : V, R u x * v x k) =
            ∑ x : V, R u x * (v u k * v x k) := fun k => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      have hB : (∑ u : V, ∑ k : ι, (v u k) ^ 2) = ∑ u : V, G u u := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => sq (v u k)
      have hpt : ∀ u : V, ∀ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2) =
          2 * (v u k * (∑ x : V, R u x * v x k)) - 2 * (v u k) ^ 2 := fun u k => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hB]
    have h2 : (∑ u : V, ∑ x : V, R x u * G u x) = ∑ u : V, ∑ x : V, R u x * G u x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by rw [hG_sym x u]
    have h3 : (∑ u : V, ∑ x : V, (if u = x then (2 : ℝ) else 0) * G u x) = 2 * ∑ u : V, G u u := by
      have hterm : ∀ u : V, (∑ x : V, (if u = x then (2 : ℝ) else 0) * G u x) = 2 * G u u := fun u => by
        simp [ite_mul, zero_mul]
      simp_rw [hterm, ← Finset.mul_sum]
    have h4 : (∑ u : V, ∑ x : V, (R u x + R x u - if u = x then (2 : ℝ) else 0) * G u x) =
        (∑ u : V, ∑ x : V, R u x * G u x) + (∑ u : V, ∑ x : V, R x u * G u x) -
        (∑ u : V, ∑ x : V, (if u = x then (2 : ℝ) else 0) * G u x) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h4, h2, h3]
    ring
  have hcross_nn : 0 ≤ ∑ u : V, ∑ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2) := by
    rw [hcross_eq]
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun x _ => ?_
    have hcoeff : 0 ≤ R u x + R x u - if u = x then (2 : ℝ) else 0 := by
      have h := hSym_ge u x
      dsimp only [R]
      linarith
    exact mul_nonneg hcoeff (hgram u x)
  have hsum_lb : (∑ u : V, ∑ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2)) ≤
      (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) - ∑ u : V, ∑ k : ι, (v u k) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ => hsq_lb u k
  unfold vectorNormUsq
  linarith

/-- **Symmetrized Sub-Doubly-Stochastic `PA` Criterion (`SPN`):**
    Relaxes `q (PA)_{ux} ≤ 1` to the symmetrized pair bound `q ((PA)_{ux} + (PA)_{xu}) ≤ 2`
    (with `(PA)_{uu} = 0`), recovering `q = 2` at `P = I` and widening `q = 3` LP coverage by ~9x. -/
theorem vectorNormUsq_of_symDoublyStochastic_PA {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) = 1)
    (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (hPA_diag : ∀ u, (∑ z : V, P u z * (if D z u then (1 : ℝ) else 0)) = 0)
    (hPA_sym : ∀ u x, (q : ℝ) *
      ((∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) +
       (∑ z : V, P x z * (if D z u then (1 : ℝ) else 0))) ≤ 2)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  refine vectorNormUsq_of_symContraction q D P
    (subDoublyStochastic_isContraction P hP_nn (fun u => (hP_row u).le) hP_col) ?_ v hgram
  intro u x
  have hrow : ∀ a b : V, (∑ z : V, P a z * (1 - (q : ℝ) * (if D z b then (1 : ℝ) else 0))) =
      1 - (q : ℝ) * ∑ z : V, P a z * (if D z b then (1 : ℝ) else 0) := fun a b => by
    have hterm : ∀ z : V, P a z * (1 - (q : ℝ) * (if D z b then (1 : ℝ) else 0)) =
        P a z - (q : ℝ) * (P a z * (if D z b then (1 : ℝ) else 0)) := fun z => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, hP_row a, ← Finset.mul_sum]
  rw [hrow u x, hrow x u]
  by_cases hux : u = x
  · subst hux
    simp only [↓reduceIte, hPA_diag u]
    linarith
  · simp only [hux, ↓reduceIte]
    linarith [hPA_sym u x]

/-- **Vector-Valued Density-Window Theorem at `t = W` (All `q`):**
    Whenever `q ∑_{u→z} ⟨v_u, v_z⟩ ≤ ‖∑ v_u‖₂² - ∑ ‖v_u‖₂²`, `0 ≤ vectorNormUsq q D v`. -/
theorem vectorNormUsq_of_gram_arc_le {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ)
    (hdens : (q : ℝ) * (∑ u : V, ∑ z ∈ outN D u, ∑ k : ι, v u k * v z k) ≤
      (∑ k : ι, (∑ u : V, v u k) ^ 2) - ∑ u : V, ∑ k : ι, (v u k) ^ 2) :
    0 ≤ vectorNormUsq q D v := by
  let g : V → ι → ℝ := fun u k => (∑ x : V, v x k) - v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k
  have hexp : vectorNormUsq q D v =
      (∑ u : V, ∑ k : ι, (g u k) ^ 2) + 2 * (∑ u : V, ∑ k : ι, v u k * g u k) := by
    unfold vectorNormUsq
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ u : V,
        ((∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
          ∑ k : ι, (v u k) ^ 2) =
        (∑ k : ι, (g u k) ^ 2) + 2 * (∑ k : ι, v u k * g u k) := fun u => by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [g]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : (∑ u : V, ∑ k : ι, v u k * g u k) =
      (∑ k : ι, (∑ u : V, v u k) ^ 2) - (∑ u : V, ∑ k : ι, (v u k) ^ 2) -
      (q : ℝ) * (∑ u : V, ∑ z ∈ outN D u, ∑ k : ι, v u k * v z k) := by
    have hpt : ∀ u : V, ∀ k : ι, v u k * g u k =
        v u k * (∑ x : V, v x k) - (v u k) ^ 2 - (q : ℝ) * (v u k * ∑ z ∈ outN D u, v z k) :=
      fun u k => by dsimp only [g]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, sq]
    · congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
  rw [hexp, hcross]
  have hg_nn : 0 ≤ ∑ u : V, ∑ k : ι, (g u k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **All-Shift Vector-Valued `Φ_q` Functional (`SPN` Dual of `M̃_{Φ_q}`):**
    `∑_k Φ_q(D, v_·k, t_k)`, whose minimum over `t ∈ ℝ^ι` equals `⟨M̃_{Φ_q}(D), G⟩`. -/
def vectorNormUsqShift {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) : ℝ :=
  ∑ k : ι, normUsqShift q D (fun u => v u k) (t k)

/-- At `t = ∑ u, v u`, `vectorNormUsqShift` reduces identically to `vectorNormUsq`. -/
theorem vectorNormUsqShift_at_sum {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) :
    vectorNormUsqShift q D v (fun k => ∑ u : V, v u k) = vectorNormUsq q D v := by
  unfold vectorNormUsqShift vectorNormUsq normUsqShift
  have hcancel : ∀ k : ι,
      ((∑ u : V, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
        (∑ x : V, v x k) ^ 2 + (∑ x : V, v x k) ^ 2 - ∑ u : V, (v u k) ^ 2) =
      (∑ u : V, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
        ∑ u : V, (v u k) ^ 2 := fun k => by ring
  simp_rw [hcancel, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k u => (v u k) ^ 2)]

/-- **Exact Unification Identity for All-Shift Vector `Φ_q` (`M̃_{Φ_q} ∈ SPN`):**
    `vectorNormUsqShift q D v t = ⟨M̃_{Φ_q}(D), G⟩ + ‖(n - 1) t - q ∑_u (A v)_u‖₂² / (n - 1)`. -/
theorem vectorNormUsqShift_eq_mSubMatForm_sum {V ι : Type*} [Fintype V] [Fintype ι]
    (hcard : 2 ≤ Fintype.card V) (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) :
    vectorNormUsqShift q D v t =
      (∑ k : ι, mSubMatForm (adjMat D) q (fun u => v u k)) +
      ∑ k : ι, (((Fintype.card V : ℝ) - 1) * t k - (q : ℝ) * ∑ u : V, ∑ z ∈ outN D u, v z k) ^ 2 /
        ((Fintype.card V : ℝ) - 1) := by
  unfold vectorNormUsqShift
  simp_rw [normUsqShift_eq_mSubMatForm_add_sq hcard q D, Finset.sum_add_distrib]

/-- Nonnegative Gram matrices are preserved by modular quotient weighting `substWeight`. -/
theorem substWeight_gram_nonneg {V₀ U ι : Type*} [Fintype U] [DecidableEq V₀] [Fintype ι]
    (x₀ : V₀) (v : ({u : V₀ // u ≠ x₀} ⊕ U) → ι → ℝ)
    (hgram : ∀ a b, 0 ≤ ∑ k : ι, v a k * v b k) :
    ∀ u z : V₀, 0 ≤ ∑ k : ι,
      substWeight x₀ (fun a => v a k) u * substWeight x₀ (fun a => v a k) z := by
  intro u z
  by_cases hu : u = x₀ <;> by_cases hz : z = x₀
  · simp only [substWeight, hu, hz, ↓reduceDIte]
    have hrew : (∑ k : ι, (∑ a : U, v (Sum.inr a) k) * ∑ b : U, v (Sum.inr b) k) =
        ∑ a : U, ∑ b : U, ∑ k : ι, v (Sum.inr a) k * v (Sum.inr b) k := by
      have hk : ∀ k : ι, (∑ a : U, v (Sum.inr a) k) * (∑ b : U, v (Sum.inr b) k) =
          ∑ a : U, ∑ b : U, v (Sum.inr a) k * v (Sum.inr b) k := fun k => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      simp_rw [hk]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hrew]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hgram (Sum.inr a) (Sum.inr b)
  · simp only [substWeight, hu, hz, ↓reduceDIte]
    have hrew : (∑ k : ι, (∑ a : U, v (Sum.inr a) k) * v (Sum.inl ⟨z, hz⟩) k) =
        ∑ a : U, ∑ k : ι, v (Sum.inr a) k * v (Sum.inl ⟨z, hz⟩) k := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hrew]
    exact Finset.sum_nonneg fun a _ => hgram (Sum.inr a) (Sum.inl ⟨z, hz⟩)
  · simp only [substWeight, hu, hz, ↓reduceDIte]
    have hrew : (∑ k : ι, v (Sum.inl ⟨u, hu⟩) k * ∑ b : U, v (Sum.inr b) k) =
        ∑ b : U, ∑ k : ι, v (Sum.inl ⟨u, hu⟩) k * v (Sum.inr b) k := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hrew]
    exact Finset.sum_nonneg fun b _ => hgram (Sum.inl ⟨u, hu⟩) (Sum.inr b)
  · simp only [substWeight, hu, hz, ↓reduceDIte]
    exact hgram (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨z, hz⟩)

/-- **Exact Zero-Loss Modular Substitution for All-Shift Vector `Φ_q` (`M̃_{Φ_q} ∈ SPN`):**
    Hence `M̃_{Φ_q} ∈ SPN` is closed under modular substitution! -/
theorem vectorNormUsqShift_subst_eq {V₀ U ι : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] [Fintype ι] (q : ℕ)
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (v : ({u : V₀ // u ≠ x₀} ⊕ U) → ι → ℝ) (t : ι → ℝ) :
    vectorNormUsqShift q (substAdj D₀ x₀ H) v t =
      vectorNormUsqShift q D₀ (fun u k => substWeight x₀ (fun a => v a k) u) t +
      vectorNormUsqShift q H (fun a k => v (Sum.inr a) k)
        (fun k => t k - (q : ℝ) * ∑ y ∈ outN D₀ x₀, substWeight x₀ (fun a => v a k) y) := by
  unfold vectorNormUsqShift
  simp_rw [normUsqShift_subst_eq q D₀ x₀ hirr_x₀ H, Finset.sum_add_distrib]

/-- **Out-Closed / Strong-Connectivity Reduction for All-Shift Vector `Φ_q` (`M̃_{Φ_q} ∈ SPN`):**
    Any minimum-order counterexample to `M̃_{Φ_q}(D) ∈ SPN` is prime and strongly connected. -/
theorem vectorNormUsqShift_outClosed_ge {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ z, D u z → z ∈ S)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) (t : ι → ℝ) :
    vectorNormUsqShift q (fun u z : {x // x ∈ S} => D u.1 z.1) (fun u k => v u.1 k) t ≤
      vectorNormUsqShift q D v t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u z => D u.1 z.1
  have hout_eq : ∀ u : {x // x ∈ S}, ∀ k : ι,
      (∑ z ∈ outN Ds u, v z.1 k) = ∑ z ∈ outN D u.1, v z k := fun u k => by
    rw [sum_outN_eq Ds, sum_outN_eq D]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun z => if D u.1 z then v z k else 0)]
    refine Finset.sum_subset (Finset.subset_univ S) fun z _ hzS => ?_
    have hnot : ¬ D u.1 z := fun h => hzS (hclosed u.1 u.2 z h)
    simp [hnot]
  have hsq_le : ∀ k : ι,
      (∑ u : {x // x ∈ S}, (t k - (q : ℝ) * ∑ z ∈ outN Ds u, v z.1 k) ^ 2) ≤
      ∑ u : V, (t k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 := fun k => by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => (t k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have hsq_sum_le :
      (∑ k : ι, ∑ u : {x // x ∈ S}, (t k - (q : ℝ) * ∑ z ∈ outN Ds u, v z.1 k) ^ 2) ≤
      ∑ k : ι, ∑ u : V, (t k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 :=
    Finset.sum_le_sum fun k _ => hsq_le k
  have hoff_eq : ∀ T : Finset V,
      (∑ k : ι, ((∑ u ∈ T, v u k) ^ 2 - ∑ u ∈ T, (v u k) ^ 2)) =
      ∑ u ∈ T, ∑ z ∈ T, if u ≠ z then ∑ k : ι, v u k * v z k else 0 := fun T => by
    have hk : ∀ k : ι, ((∑ u ∈ T, v u k) ^ 2 - ∑ u ∈ T, (v u k) ^ 2) =
        ∑ u ∈ T, ∑ z ∈ T, if u ≠ z then v u k * v z k else 0 := fun k => by
      have h1 : (∑ u ∈ T, v u k) ^ 2 = ∑ u ∈ T, ∑ z ∈ T, v u k * v z k := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      have h2 : (∑ u ∈ T, (v u k) ^ 2) = ∑ u ∈ T, ∑ z ∈ T, if u = z then v u k * v z k else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        simp [hu, sq]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by by_cases h : u = z <;> simp [h]
    simp_rw [hk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by by_cases h : u ≠ z <;> simp [h]
  have hoff_le :
      (∑ k : ι, ((∑ u : {x // x ∈ S}, v u.1 k) ^ 2 - ∑ u : {x // x ∈ S}, (v u.1 k) ^ 2)) ≤
      ∑ k : ι, ((∑ u : V, v u k) ^ 2 - ∑ u : V, (v u k) ^ 2) := by
    have hS_rew : (∑ k : ι, ((∑ u : {x // x ∈ S}, v u.1 k) ^ 2 - ∑ u : {x // x ∈ S}, (v u.1 k) ^ 2)) =
        ∑ k : ι, ((∑ u ∈ S, v u k) ^ 2 - ∑ u ∈ S, (v u k) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := fun u => v u k),
        Finset.sum_attach (s := S) (f := fun u => (v u k) ^ 2)]
    rw [hS_rew, hoff_eq S, hoff_eq Finset.univ]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_)
    · refine Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun z _ _ => by
          split_ifs
          · exact hgram u z
          · exact le_rfl
    · intro u _ _
      refine Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact hgram u z
        · exact le_rfl
  unfold vectorNormUsqShift normUsqShift
  dsimp only
  have hrew : ∀ (a b c d : ι → ℝ), (∑ k : ι, (a k - b k + c k - d k)) =
      (∑ k : ι, a k) - (∑ k : ι, b k) + (∑ k : ι, (c k - d k)) := fun a b c d => by
    have : ∀ k : ι, a k - b k + c k - d k = (a k - b k) + (c k - d k) := fun k => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hrew _ _ _ _, hrew _ _ _ _]
  linarith

/-- **Unconditional All-Shift `SPN` Sink / DAG Closure (`M̃_{Φ_q}(D) ∈ SPN`):**
    If `D` has a sink `v₀`, then `0 ≤ vectorNormUsqShift q D v t` for every `v` with nonnegative
    Gram matrix and every vector shift `t`. -/
theorem vectorNormUsqShift_of_sink {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v₀ : V) (hsink : outN D v₀ = ∅)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) (t : ι → ℝ) :
    0 ≤ vectorNormUsqShift q D v t := by
  have hclosed : ∀ u ∈ ({v₀} : Finset V), ∀ z, D u z → z ∈ ({v₀} : Finset V) := by
    intro u hu z huz
    rw [Finset.mem_singleton] at hu
    rw [hu] at huz
    have hmem : z ∈ outN D v₀ := mem_outN.mpr huz
    rw [hsink] at hmem
    exact False.elim (Finset.notMem_empty _ hmem)
  have hge := vectorNormUsqShift_outClosed_ge q D {v₀} hclosed v hgram t
  have hsub0 : vectorNormUsqShift q (fun u z : {x // x ∈ ({v₀} : Finset V)} => D u.1 z.1)
      (fun u k => v u.1 k) t = 0 := by
    unfold vectorNormUsqShift
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold normUsqShift
    have hout_empty : ∀ u : {x // x ∈ ({v₀} : Finset V)},
        outN (fun a b : {x // x ∈ ({v₀} : Finset V)} => D a.1 b.1) u = ∅ := by
      intro ⟨u, hu⟩
      rw [Finset.mem_singleton] at hu
      ext y
      simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hdy
      have hdy' : D v₀ y.1 := hu ▸ hdy
      have hmem : y.1 ∈ outN D v₀ := mem_outN.mpr hdy'
      rw [hsink] at hmem
      exact Finset.notMem_empty _ hmem
    simp [hout_empty]
  linarith

/-- **Strict Spectral Gap and Unique Zero Ray of Every Tight Circulant `C_{qr+1}(1, …, r)`:**
    Purely algebraic proof via `gcd(r, qr + 1) = 1` (zero trigonometry):
    for `q ≥ 2, r ≥ 1`, every nonzero `x ⊥ 1` satisfies `‖x‖₂² < q² ‖Ax‖₂²`,
    so `Φ_q(C_{qr+1}(1..r), w, t) = 0` holds iff `w = c · 1` and `t = (qr + 1) c`. -/
theorem tightCirculant_zero_iff {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (w : Fin (q * r + 1) → ℝ) (t : ℝ) :
    normUsqShift q (intervalCirculant (q * r + 1) r) w t = 0 ↔
      ∃ c : ℝ, (∀ u, w u = c) ∧ t = ((q * r + 1 : ℕ) : ℝ) * c := by
  let n := q * r + 1
  let D := intervalCirculant (q * r + 1) r
  have hn_pos : 0 < n := by omega
  have hrn : r < q * r + 1 := by nlinarith
  have hdir : (∀ u : Fin n, (outN D u).card = r) ∧ (∀ u : Fin n, (inN D u).card = r) :=
    ⟨fun u => (intervalCirculant_diregular hrn u).1, fun u => (intervalCirculant_diregular hrn u).2⟩
  constructor
  · intro hzero
    let W : ℝ := ∑ u : Fin n, w u
    let α : ℝ := W / (n : ℝ)
    let x : Fin n → ℝ := fun u => w u - α
    have hx_orth : (∑ u : Fin n, x u) = 0 := by
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, α, W]
      field_simp [hn_ne]
      ring
    have hAx_orth : (∑ u : Fin n, ∑ v ∈ outN D u, x v) = 0 := by
      have hswap : (∑ u : Fin n, ∑ v ∈ outN D u, x v) = ∑ v : Fin n, ((inN D v).card : ℝ) * x v := by
        simp_rw [sum_outN_eq D]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun u : Fin n => D u v) = inN D v := rfl
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      simp_rw [hdir.2, ← Finset.mul_sum, hx_orth, mul_zero]
    -- Exact algebraic expansion of (n - 1) * normUsqShift q D w t on r-diregular n = qr + 1
    have hAw : ∀ u : Fin n, (∑ v ∈ outN D u, w v) = (r : ℝ) * α + ∑ v ∈ outN D u, x v := fun u => by
      have hrew : ∀ v : Fin n, w v = α + x v := fun v => by dsimp only [x]; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, hdir.1 u, nsmul_eq_mul]
    have hS2 : (∑ u : Fin n, (w u) ^ 2) = (n : ℝ) * α ^ 2 + ∑ u : Fin n, (x u) ^ 2 := by
      have hrew : ∀ u : Fin n, (w u) ^ 2 = α ^ 2 + 2 * α * x u + (x u) ^ 2 := fun u => by
        dsimp only [x]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hx_orth, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq_sum : (∑ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
        (n : ℝ) * (t - (q : ℝ) * (r : ℝ) * α) ^ 2 +
        (q : ℝ) ^ 2 * ∑ u : Fin n, (∑ v ∈ outN D u, x v) ^ 2 := by
      have hrew : ∀ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 =
          (t - (q : ℝ) * (r : ℝ) * α) ^ 2 -
          (2 * (q : ℝ) * (t - (q : ℝ) * (r : ℝ) * α)) * (∑ v ∈ outN D u, x v) +
          (q : ℝ) ^ 2 * (∑ v ∈ outN D u, x v) ^ 2 := fun u => by rw [hAw u]; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hAx_orth, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hW_eq : W = (n : ℝ) * α := by
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      dsimp only [α]; field_simp [hn_ne]
    have hn_eq : (n : ℝ) - 1 = (q : ℝ) * (r : ℝ) := by
      dsimp only [n]; push_cast; ring
    have hexp : ((n : ℝ) - 1) * normUsqShift q D w t =
        (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 +
        ((n : ℝ) - 1) * ((q : ℝ) ^ 2 * (∑ u : Fin n, (∑ v ∈ outN D u, x v) ^ 2) - ∑ u : Fin n, (x u) ^ 2) := by
      unfold normUsqShift
      change ((n : ℝ) - 1) * ((∑ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
        W ^ 2 - ∑ u : Fin n, (w u) ^ 2) = _
      rw [hsq_sum, hS2, hW_eq]
      have hn_val : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by dsimp only [n]; push_cast; ring
      rw [hn_val]
      ring
    -- Partition-permutation cover of C_{qr+1}(1..r): y_u = (Ax)_u satisfies -x_u = ∑_{j<q} y_{u+jr}
    let y : Fin n → ℝ := fun u => ∑ v ∈ outN D u, x v
    let shift : Fin q → Equiv.Perm (Fin n) := fun j => cyclicShiftPerm hn_pos (j.val * r)
    have hcover : ∀ u : Fin n, -x u = ∑ j : Fin q, y (shift j u) := by
      intro u
      have hpart : ∀ v : Fin n,
          (∑ j : Fin q, if D (shift j u) v then (1 : ℝ) else 0) = if v = u then 0 else 1 := by
        intro v
        set d := (v.val + n - u.val) % n
        have hd_lt : d < n := Nat.mod_lt _ hn_pos
        have hcond : ∀ j : Fin q, D (shift j u) v ↔ j.val * r + 1 ≤ d ∧ d ≤ (j.val + 1) * r :=
          fun j => intervalCirculant_shift_iff (le_refl n) u v j
        by_cases hvu : v = u
        · subst hvu
          have hd0 : d = 0 := by
            dsimp only [d]
            have : v.val + n - v.val = n := by omega
            rw [this, Nat.mod_self]
          simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ D (shift j v) v := by rw [hcond j, hd0]; omega
          simp [hnot]
        · simp only [hvu, ↓reduceIte]
          have hd_pos : 1 ≤ d := by
            by_contra h0
            have hd0 : d = 0 := by omega
            have hu := u.isLt; have hv := v.isLt
            have hdiv : n ∣ v.val + n - u.val := Nat.dvd_of_mod_eq_zero hd0
            obtain ⟨k, hk⟩ := hdiv
            have : v.val = u.val := by
              rcases k with _ | _ | k
              · omega
              · omega
              · have hmul : n * (k + 1 + 1) = n * k + n + n := by ring
                omega
            exact hvu (Fin.ext this)
          have hr_pos : 0 < r := by omega
          let j0 : Fin q := ⟨(d - 1) / r, by
            rw [Nat.div_lt_iff_lt_mul hr_pos]
            have : d ≤ q * r := by dsimp only [n] at hd_lt; omega
            omega⟩
          have hj0_ok : D (shift j0 u) v := by
            rw [hcond j0]
            have hdiv := Nat.div_add_mod (d - 1) r
            have hmod := Nat.mod_lt (d - 1) hr_pos
            have hcomm : (d - 1) / r * r = r * ((d - 1) / r) := Nat.mul_comm _ _
            dsimp only [j0]
            have hmul1 : ((d - 1) / r + 1) * r = r * ((d - 1) / r) + r := by ring
            omega
          have huniq : ∀ j : Fin q, j ≠ j0 → ¬ D (shift j u) v := by
            intro j hjne hok
            rw [hcond j] at hok
            rw [hcond j0] at hj0_ok
            have hne_val : j.val ≠ j0.val := fun h => hjne (Fin.ext h)
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have : j.val + 1 ≤ j0.val := hlt; nlinarith
            · have : j0.val + 1 ≤ j.val := hgt; nlinarith
          rw [Finset.sum_eq_single j0]
          · simp [hj0_ok]
          · intro j _ hjne; simp [huniq j hjne]
          · intro h; exact absurd (Finset.mem_univ j0) h
      have hcalc : (∑ j : Fin q, y (shift j u)) =
          ∑ v : Fin n, (∑ j : Fin q, if D (shift j u) v then (1 : ℝ) else 0) * x v := by
        dsimp only [y]
        simp_rw [sum_outN_eq D]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hterm : ∀ j : Fin q, (if D (shift j u) v then x v else 0) =
            (if D (shift j u) v then (1 : ℝ) else 0) * x v := fun j => by split_ifs <;> ring
        simp_rw [hterm, ← Finset.sum_mul]
      rw [hcalc]
      simp_rw [hpart]
      have hterm : ∀ v : Fin n, (if v = u then (0 : ℝ) else 1) * x v =
          x v - if v = u then x v else 0 := fun v => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, hx_orth]
      simp
    -- Cauchy-Schwarz with exact remainder: q ∑_j y_{shift j u}^2 - (∑_j y_{shift j u})^2 ≥ 0
    have hcs_exact : ∀ u : Fin n,
        (q : ℝ) * (∑ j : Fin q, (y (shift j u)) ^ 2) - (x u) ^ 2 =
        (1 / 2 : ℝ) * ∑ j : Fin q, ∑ k : Fin q, (y (shift j u) - y (shift k u)) ^ 2 := fun u => by
      have hsqx : (x u) ^ 2 = (∑ j : Fin q, y (shift j u)) ^ 2 := by
        rw [← neg_sq (x u), hcover u]
      rw [hsqx]
      have hl : (∑ j : Fin q, ∑ k : Fin q, (y (shift j u) - y (shift k u)) ^ 2) =
          2 * ((q : ℝ) * (∑ j : Fin q, (y (shift j u)) ^ 2) - (∑ j : Fin q, y (shift j u)) ^ 2) := by
        have hterm : ∀ j k : Fin q, (y (shift j u) - y (shift k u)) ^ 2 =
            (y (shift j u)) ^ 2 + (y (shift k u)) ^ 2 - 2 * (y (shift j u) * y (shift k u)) :=
          fun j k => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hl]; ring
    have hsum_shift : (∑ u : Fin n, ∑ j : Fin q, (y (shift j u)) ^ 2) =
        (q : ℝ) * ∑ u : Fin n, (y u) ^ 2 := by
      rw [Finset.sum_comm]
      have hconst : ∀ j : Fin q, (∑ u : Fin n, (y (shift j u)) ^ 2) = ∑ u : Fin n, (y u) ^ 2 :=
        fun j => Equiv.sum_comp (shift j) (fun u => (y u) ^ 2)
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hgap_exact : (q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2 =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ j : Fin q, ∑ k : Fin q, (y (shift j u) - y (shift k u)) ^ 2 := by
      have h1 : (q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2 =
          ∑ u : Fin n, ((q : ℝ) * (∑ j : Fin q, (y (shift j u)) ^ 2) - (x u) ^ 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_shift]; ring
      rw [h1]
      simp_rw [hcs_exact, ← Finset.mul_sum]
    have hgap_nn : 0 ≤ (q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2 := by
      rw [hgap_exact]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : 2 ≤ n := by dsimp only [n]; nlinarith
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hzero, mul_zero] at hexp
    have hterm1_nn : 0 ≤ (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 := sq_nonneg _
    have hterm2_nn : 0 ≤ ((n : ℝ) - 1) * ((q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2) :=
      mul_nonneg hn1_pos.le hgap_nn
    have hterm1_0 : (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 = 0 := by
      change 0 = _ at hexp; linarith
    have hgap_0 : (q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2 = 0 := by
      change 0 = _ at hexp; nlinarith only [hexp, hn1_pos, hterm1_nn, hgap_nn]
    rw [hgap_exact] at hgap_0
    -- Every (y (shift 0 u) - y (shift 1 u))^2 = 0, so y u = y (u + r mod n) for all u!
    have hstep_eq : ∀ u : Fin n, y u = y ⟨(u.val + r) % n, Nat.mod_lt _ hn_pos⟩ := by
      intro u
      have hsum0 : (∑ u : Fin n, ∑ j : Fin q, ∑ k : Fin q, (y (shift j u) - y (shift k u)) ^ 2) = 0 := by
        linarith
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 u (Finset.mem_univ u)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hu0 ⟨0, by omega⟩ (Finset.mem_univ _)
      have hk1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hj0
        ⟨1, by omega⟩ (Finset.mem_univ _)
      have hsub0 : y (shift ⟨0, by omega⟩ u) - y (shift ⟨1, by omega⟩ u) = 0 := sq_eq_zero_iff.mp hk1
      have hs0 : shift ⟨0, by omega⟩ u = u :=
        Fin.ext (by dsimp only [shift, cyclicShiftPerm]; simp [Nat.mod_eq_of_lt u.isLt])
      have hs1 : shift ⟨1, by omega⟩ u = ⟨(u.val + r) % n, Nat.mod_lt _ hn_pos⟩ :=
        Fin.ext (by dsimp only [shift, cyclicShiftPerm]; simp)
      rw [hs0, hs1] at hsub0
      linarith
    -- Iterating +r mod (qr+1) by q steps gives -1 mod (qr+1), so y is constant on all of Fin n!
    have hiter : ∀ m : ℕ, ∀ u : Fin n, y u = y ⟨(u.val + m * r) % n, Nat.mod_lt _ hn_pos⟩ := by
      intro m
      induction m with
      | zero =>
        intro u; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      | succ m ih =>
        intro u
        rw [ih u, hstep_eq ⟨(u.val + m * r) % n, Nat.mod_lt _ hn_pos⟩]
        congr 1; apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod]
        have : u.val + m * r + r = u.val + (m + 1) * r := by ring
        rw [this]
    have hstep_dec : ∀ u : Fin n, y u = y ⟨(u.val + (n - 1)) % n, Nat.mod_lt _ hn_pos⟩ := by
      intro u
      have := hiter q u
      have hqr_eq : q * r = n - 1 := by dsimp only [n]; omega
      rwa [hqr_eq] at this
    have hiter_dec : ∀ k : ℕ, ∀ u : Fin n, y u = y ⟨(u.val + k * (n - 1)) % n, Nat.mod_lt _ hn_pos⟩ := by
      intro k
      induction k with
      | zero => intro u; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      | succ k ih =>
        intro u
        rw [ih u, hstep_dec ⟨(u.val + k * (n - 1)) % n, Nat.mod_lt _ hn_pos⟩]
        congr 1; apply Fin.ext; dsimp only
        rw [Nat.mod_add_mod]
        have : u.val + k * (n - 1) + (n - 1) = u.val + (k + 1) * (n - 1) := by ring
        rw [this]
    have hy_const : ∀ u : Fin n, y u = y ⟨0, hn_pos⟩ := by
      intro u
      have h := hiter_dec u.val u
      have hmod : (u.val + u.val * (n - 1)) % n = 0 := by
        have h1 : u.val + u.val * (n - 1) = u.val * n := by
          have : 1 + (n - 1) = n := by omega
          calc u.val + u.val * (n - 1) = u.val * (1 + (n - 1)) := by ring
            _ = u.val * n := by rw [this]
        rw [h1, Nat.mul_mod_left]
      rw [h]; congr 1; exact Fin.ext hmod
    have hy0 : ∀ u : Fin n, y u = 0 := by
      have hsum_y : (∑ u : Fin n, y u) = 0 := hAx_orth
      simp_rw [hy_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_y
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have h0 : y ⟨0, hn_pos⟩ = 0 := (mul_eq_zero.mp hsum_y).resolve_left hn_ne
      intro u; rw [hy_const u, h0]
    have hx0 : ∀ u : Fin n, x u = 0 := fun u => by
      have hc := hcover u
      simp_rw [hy0, Finset.sum_const_zero] at hc
      linarith
    have hw_eq : ∀ u : Fin n, w u = α := fun u => by
      have := hx0 u; dsimp only [x] at this; linarith
    have ht_eq : t = (n : ℝ) * α := by
      have h0 : ((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α = 0 := sq_eq_zero_iff.mp hterm1_0
      have hfac : ((n : ℝ) - 1) * (t - (n : ℝ) * α) = 0 := by
        linear_combination h0 - (n : ℝ) * α * hn_eq
      linarith [(mul_eq_zero.mp hfac).resolve_left hn1_pos.ne']
    exact ⟨α, hw_eq, ht_eq⟩
  · rintro ⟨c, hw, ht⟩
    change (∑ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
      (∑ u : Fin n, w u) ^ 2 - ∑ u : Fin n, (w u) ^ 2 = 0
    simp_rw [hw, ht, Finset.sum_const, hdir.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hqr_cast : ((q * r + 1 : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by push_cast; ring
    dsimp only [n]
    rw [hqr_cast]
    ring

/-- **No Tight Extremal Boundary-Zero Theorem for `Φ_q`:**
    If `S ⊊ V` is a proper subset of size `q r + 1` (`q ≥ 2`) on which `D[S]` has `Φ_q ≥ 0`
    and unique zero ray `w|_S = c · 1, t = (qr + 1) c` (e.g., any tight circulant `C_{qr+1}(1..r)`),
    then NO nonzero weight supported on `S` can vanish `Φ_q(D, w, t) = 0` at ANY `t ∈ ℝ`
    (because `q ∤ qr + 1` blocks every external vertex from matching `t = q (Aw)_u`). -/
theorem normUsqShift_pos_of_proper_extremal_support {V : Type*} [Fintype V] [DecidableEq V]
    (q r : ℕ) (hq : 2 ≤ q) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hS_proper : ∃ u₀ : V, u₀ ∉ S)
    (hS_nn : ∀ (wS : {x // x ∈ S} → ℝ) (t : ℝ),
      0 ≤ normUsqShift q (fun a b : {x // x ∈ S} => D a.1 b.1) wS t)
    (hS_uniq : ∀ (wS : {x // x ∈ S} → ℝ) (t : ℝ),
      normUsqShift q (fun a b : {x // x ∈ S} => D a.1 b.1) wS t = 0 →
        ∃ c : ℝ, (∀ a, wS a = c) ∧ t = ((q * r + 1 : ℕ) : ℝ) * c)
    (w : V → ℝ) (hsupp : ∀ v, v ∉ S → w v = 0) (hw_nz : ∃ a ∈ S, w a ≠ 0) (t : ℝ) :
    0 < normUsqShift q D w t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun a b => D a.1 b.1
  let ws : {x // x ∈ S} → ℝ := fun a => w a.1
  have hsum_sub : ∀ f : V → ℝ, (∀ v, v ∉ S → f v = 0) → (∑ a : {x // x ∈ S}, f a.1) = ∑ v : V, f v := by
    intro f hf
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := f)]
    exact Finset.sum_subset (Finset.subset_univ S) fun v _ hv => hf v hv
  have hout_eq : ∀ a : {x // x ∈ S}, (∑ b ∈ outN Ds a, ws b) = ∑ v ∈ outN D a.1, w v := fun a => by
    rw [sum_outN_eq Ds, sum_outN_eq D]
    exact hsum_sub (fun v => if D a.1 v then w v else 0) fun v hv => by simp [hsupp v hv]
  have hW_eq : (∑ a : {x // x ∈ S}, ws a) = ∑ v : V, w v := hsum_sub w hsupp
  have hS2_eq : (∑ a : {x // x ∈ S}, (ws a) ^ 2) = ∑ v : V, (w v) ^ 2 :=
    hsum_sub (fun v => (w v) ^ 2) fun v hv => by simp [hsupp v hv]
  have hsplit : normUsqShift q D w t =
      normUsqShift q Ds ws t +
      ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S), (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
    unfold normUsqShift
    have hpart : (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
        (∑ a : {x // x ∈ S}, (t - (q : ℝ) * ∑ b ∈ outN Ds a, ws b) ^ 2) +
        ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S), (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun u : V => u ∈ S)
        (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)).symm
      rw [h1]
      congr 1
      have hfilt : Finset.univ.filter (fun u : V => u ∈ S) = S := by ext u; simp
      rw [hfilt, Finset.univ_eq_attach]
      simp_rw [hout_eq]
      exact (Finset.sum_attach (s := S) (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)).symm
    rw [hpart, hW_eq, hS2_eq]
    ring
  by_contra hle
  push Not at hle
  rw [hsplit] at hle
  have h1_nn : 0 ≤ normUsqShift q Ds ws t := hS_nn ws t
  have h2_nn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S),
      (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1_0 : normUsqShift q Ds ws t = 0 := by linarith
  have h2_0 : (∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S),
      (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) = 0 := by linarith
  obtain ⟨c, hwc, htc⟩ := hS_uniq ws t h1_0
  obtain ⟨a₀, ha₀S, ha₀nz⟩ := hw_nz
  have hc_ne : c ≠ 0 := by
    have := hwc ⟨a₀, ha₀S⟩
    dsimp only [ws] at this
    rwa [this] at ha₀nz
  obtain ⟨u₀, hu₀⟩ := hS_proper
  have hu₀_mem : u₀ ∈ Finset.univ.filter (fun u : V => u ∉ S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩
  have hu₀_sq : (t - (q : ℝ) * ∑ v ∈ outN D u₀, w v) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2_0 u₀ hu₀_mem
  have ht_u₀ : t = (q : ℝ) * ∑ v ∈ outN D u₀, w v := sub_eq_zero.mp (sq_eq_zero_iff.mp hu₀_sq)
  have hout_u₀ : (∑ v ∈ outN D u₀, w v) = (((outN D u₀ ∩ S).card : ℕ) : ℝ) * c := by
    have hsub_sum : (∑ v ∈ outN D u₀, w v) = ∑ v ∈ outN D u₀ ∩ S, w v :=
      (Finset.sum_subset Finset.inter_subset_left fun v _ hv =>
        hsupp v (fun hvS => hv (Finset.mem_inter.mpr ⟨by assumption, hvS⟩))).symm
    rw [hsub_sum]
    have hconst : ∀ v ∈ outN D u₀ ∩ S, w v = c := fun v hv =>
      hwc ⟨v, (Finset.mem_inter.mp hv).2⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [htc, hout_u₀] at ht_u₀
  have hcast : ((q * r + 1 : ℕ) : ℝ) = ((q * (outN D u₀ ∩ S).card : ℕ) : ℝ) := by
    have hmul : ((q * r + 1 : ℕ) : ℝ) * c = ((q * (outN D u₀ ∩ S).card : ℕ) : ℝ) * c := by
      push_cast at ht_u₀ ⊢; linarith
    exact mul_right_cancel₀ hc_ne hmul
  have hnat : q * r + 1 = q * (outN D u₀ ∩ S).card := by exact_mod_cast hcast
  have hmod := congrArg (· % q) hnat
  simp only [Nat.mul_add_mod, Nat.mul_mod_right] at hmod
  have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  omega

/-! ### Part 19: Conjecture 7.1 Exterior Collapse & Conjecture 7.2 Spectral/SPN Bridges

#### Part 19A: Complete Exterior Join, Universal Two-Step Collapse, and Strict-Growth Dichotomy -/

/-- Exterior of the `(q - 1)`-ball of `N⁺(S)`: `W_q(S) = V \ B_{q-1}(N⁺(S))`. -/
def exteriorSet {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ \ relImage (fun x y => y ∈ outBall D (q - 1) x) (relImage D S)

/-- **Complete Exterior Join for Conjecture 7.1 (All `q ≥ 2`):**
    On any `q`-free, short-return-complete digraph, `w ∈ V \ B_{q-1}(N⁺(S))` if and only if
    `w` dominates every vertex of `N⁺(S) \ {w}` (`W(S) = ⋂_{x ∈ N⁺(S)} ({x} ∪ N⁻(x))`). -/
theorem mem_exteriorSet_iff_dom {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop}
    (hfree : IsQFree D q) (hcomp : ShortReturnComplete D q)
    (S : Finset V) (w : V) :
    w ∈ exteriorSet q D S ↔ ∀ x ∈ relImage D S, w ≠ x → D w x := by
  classical
  unfold exteriorSet
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hnot x hx hne
    rcases hcomp x w with hwx | ⟨k, hkq, hwalk⟩
    · exact hwx
    · cases k with
      | zero => exact False.elim (hne hwalk.symm)
      | succ k' =>
        exfalso
        apply hnot
        refine mem_relImage.mpr ⟨x, hx, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, k' + 1, by omega, by omega, hwalk⟩
  · intro hdom hmem
    obtain ⟨x, hx, hball⟩ := mem_relImage.mp hmem
    obtain ⟨_, k, hk1, hkq1, hwalk⟩ := Finset.mem_filter.mp hball
    by_cases hwx : w = x
    · subst hwx
      exact hfree k hk1 (by omega) w hwalk
    · have hdw : D w x := hdom x hx hwx
      exact hfree (k + 1) (by omega) (by omega) w ⟨x, hdw, hwalk⟩

/-- **At Most One Overlap Between `W(S)` and `N⁺(S)` (`|W(S) ∩ N⁺(S)| ≤ 1`):**
    Any two distinct vertices in `W(S) ∩ N⁺(S)` would form a digon. -/
theorem exteriorSet_inter_image_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop}
    (hfree : IsQFree D q) (hcomp : ShortReturnComplete D q) (S : Finset V) :
    (exteriorSet q D S ∩ relImage D S).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hne
  have haW : a ∈ exteriorSet q D S := (Finset.mem_inter.mp ha).1
  have haX : a ∈ relImage D S := (Finset.mem_inter.mp ha).2
  have hbW : b ∈ exteriorSet q D S := (Finset.mem_inter.mp hb).1
  have hbX : b ∈ relImage D S := (Finset.mem_inter.mp hb).2
  have hab : D a b := (mem_exteriorSet_iff_dom hq hfree hcomp S a).mp haW b hbX hne
  have hba : D b a := (mem_exteriorSet_iff_dom hq hfree hcomp S b).mp hbW a haX (Ne.symm hne)
  exact hfree 2 (by omega) hq a ⟨b, hab, ⟨a, hba, rfl⟩⟩

/-- **Exterior Image Inclusion & Monotone Contraction (`N⁺(S) ⊆ N⁺(W(S))` and `W(W(S)) ⊆ W(S)`):**
    Whenever `|W(S)| ≥ 2` (or `W(S)` is nonempty and disjoint from `N⁺(S)`), every vertex of `N⁺(S)`
    is dominated by some vertex of `W(S)`, so the second exterior contracts inside `W(S)`. -/
theorem image_subset_image_exteriorSet {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop}
    (hfree : IsQFree D q) (hcomp : ShortReturnComplete D q) (S : Finset V)
    (hW : 2 ≤ (exteriorSet q D S).card ∨
      ((exteriorSet q D S).Nonempty ∧ Disjoint (exteriorSet q D S) (relImage D S))) :
    relImage D S ⊆ relImage D (exteriorSet q D S) ∧
      exteriorSet q D (exteriorSet q D S) ⊆ exteriorSet q D S := by
  classical
  have hsubX : relImage D S ⊆ relImage D (exteriorSet q D S) := by
    intro x hx
    have hex : ∃ w ∈ exteriorSet q D S, w ≠ x := by
      rcases hW with h2 | ⟨⟨w, hw⟩, hdisj⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (exteriorSet q D S).card)
        by_cases hax : a = x
        · exact ⟨b, hb, fun hbx => hab (hax.trans hbx.symm)⟩
        · exact ⟨a, ha, hax⟩
      · exact ⟨w, hw, fun hwx => Finset.disjoint_left.mp hdisj hw (hwx ▸ hx)⟩
    obtain ⟨w, hw, hwx⟩ := hex
    exact mem_relImage.mpr ⟨w, hw, (mem_exteriorSet_iff_dom hq hfree hcomp S w).mp hw x hx hwx⟩
  refine ⟨hsubX, ?_⟩
  intro y hy
  unfold exteriorSet at hy ⊢
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy ⊢
  intro hbad
  obtain ⟨x, hx, hxy⟩ := mem_relImage.mp hbad
  exact hy (mem_relImage.mpr ⟨x, hsubX hx, hxy⟩)

/-- **Universal Two-Step Exterior Collapse (`|W(W(S))| ≤ 2`, All `q ≥ 2`):**
    On EVERY `q`-free, short-return-complete digraph (`q ≥ 2`), whenever `W₁ = W(S)` has
    `|W₁| ≥ 2` (or `W₁ ≠ ∅` disjoint from `N⁺(S)`), the second exterior `W₂ = W(W₁)` has
    cardinality at most `2` (equivalently `|B_{q-1}(N⁺(W₁))| ≥ |V| - 2`). Moreover, equality
    `|W₂| = 2` occurs only on a dominating out-twin arc `u → v` with `N⁺(u) = N⁺(W₁)` and
    `N⁺(v) = N⁺(W₁) \ {v}`. -/
theorem exteriorSet_twoStep_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop}
    (hfree : IsQFree D q) (hcomp : ShortReturnComplete D q) (S : Finset V)
    (hW : 2 ≤ (exteriorSet q D S).card ∨
      ((exteriorSet q D S).Nonempty ∧ Disjoint (exteriorSet q D S) (relImage D S))) :
    let W₁ := exteriorSet q D S
    let W₂ := exteriorSet q D W₁
    W₂.card ≤ 2 ∧
      (W₂.card = 2 → ∃ u v : V, u ∈ W₂ ∧ v ∈ W₂ ∧ u ≠ v ∧ D u v ∧
        u ∉ relImage D W₁ ∧ v ∈ relImage D W₁ ∧
        (∀ z : V, D u z ↔ z ∈ relImage D W₁) ∧
        (∀ z : V, D v z ↔ z ∈ relImage D W₁ ∧ z ≠ v)) := by
  classical
  dsimp only
  set W₁ := exteriorSet q D S
  set W₂ := exteriorSet q D W₁
  have hsub : W₂ ⊆ W₁ := (image_subset_image_exteriorSet hq hfree hcomp S hW).2
  have hinter : (W₂ ∩ relImage D W₁).card ≤ 1 :=
    exteriorSet_inter_image_card_le_one hq hfree hcomp W₁
  have hsdiff : (W₂ \ relImage D W₁).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hne
    have ha2 : a ∈ W₂ := (Finset.mem_sdiff.mp ha).1
    have haX : a ∉ relImage D W₁ := (Finset.mem_sdiff.mp ha).2
    have hb2 : b ∈ W₂ := (Finset.mem_sdiff.mp hb).1
    have hbX : b ∉ relImage D W₁ := (Finset.mem_sdiff.mp hb).2
    have ha1 : a ∈ W₁ := hsub ha2
    have hb1 : b ∈ W₁ := hsub hb2
    have hnab : ¬ D a b := fun h => hbX (mem_relImage.mpr ⟨a, ha1, h⟩)
    have hnba : ¬ D b a := fun h => haX (mem_relImage.mpr ⟨b, hb1, h⟩)
    rcases hcomp a b with hba | ⟨k, hkq, hwalk⟩
    · exact hnba hba
    · cases k with
      | zero => exact hne hwalk
      | succ k' =>
        cases k' with
        | zero =>
          obtain ⟨z, haz, hzb⟩ := hwalk
          change z = b at hzb
          exact hnab (hzb ▸ haz)
        | succ t =>
          obtain ⟨z, haz, hw'⟩ := hwalk
          have hzX : z ∈ relImage D W₁ := mem_relImage.mpr ⟨a, ha1, haz⟩
          have hb_ball : b ∈ outBall D (q - 1) z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, t + 1, by omega, by omega, hw'⟩
          have hb_img : b ∈ relImage (fun x y => y ∈ outBall D (q - 1) x) (relImage D W₁) :=
            mem_relImage.mpr ⟨z, hzX, hb_ball⟩
          have hb_not : b ∉ relImage (fun x y => y ∈ outBall D (q - 1) x) (relImage D W₁) := by
            have := hb2
            unfold W₂ exteriorSet at this
            exact (Finset.mem_sdiff.mp this).2
          exact hb_not hb_img
  have hsum : (W₂ ∩ relImage D W₁).card + (W₂ \ relImage D W₁).card = W₂.card :=
    Finset.card_inter_add_card_sdiff W₂ (relImage D W₁)
  refine ⟨by omega, fun h2 => ?_⟩
  have h1s : (W₂ \ relImage D W₁).card = 1 := by omega
  have h1i : (W₂ ∩ relImage D W₁).card = 1 := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W₂ \ relImage D W₁).card)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (W₂ ∩ relImage D W₁).card)
  have hu2 : u ∈ W₂ := (Finset.mem_sdiff.mp hu).1
  have huX : u ∉ relImage D W₁ := (Finset.mem_sdiff.mp hu).2
  have hv2 : v ∈ W₂ := (Finset.mem_inter.mp hv).1
  have hvX : v ∈ relImage D W₁ := (Finset.mem_inter.mp hv).2
  have huv : u ≠ v := fun h => huX (h ▸ hvX)
  have hduv : D u v := (mem_exteriorSet_iff_dom hq hfree hcomp W₁ u).mp hu2 v hvX huv
  refine ⟨u, v, hu2, hv2, huv, hduv, huX, hvX, ?_, ?_⟩
  · intro z
    constructor
    · intro huz; exact mem_relImage.mpr ⟨u, hsub hu2, huz⟩
    · intro hzX
      have huz_ne : u ≠ z := fun h => huX (h ▸ hzX)
      exact (mem_exteriorSet_iff_dom hq hfree hcomp W₁ u).mp hu2 z hzX huz_ne
  · intro z
    constructor
    · intro hvz
      refine ⟨mem_relImage.mpr ⟨v, hsub hv2, hvz⟩, fun hzv => ?_⟩
      rw [hzv] at hvz
      exact hfree 1 (by omega) (by omega) v ⟨v, hvz, rfl⟩
    · rintro ⟨hzX, hzv⟩
      exact (mem_exteriorSet_iff_dom hq hfree hcomp W₁ v).mp hv2 z hzX (Ne.symm hzv)

/-- **Strict-Growth Exterior Dichotomy for Conjecture 7.1 (All `q ≥ 2`):**
    Under `StrictBallSubsetGrowth q D` on a `q`-free, short-return-complete digraph, EVERY nonempty
    proper `S ⊊ V` satisfies either `|B_{q-1}(N⁺(S))| ≥ |V| - 1` (forcing `q |N⁺(S)| ≥ |V| + (q-1)|S|`),
    or its exterior `W₁ = V \ B_{q-1}(N⁺(S))` has `|W₁| ≥ 2`, `W₁ ⊊ V`, `N⁺(S) ⊆ N⁺(W₁)`,
    `|B_{q-1}(N⁺(W₁))| ≥ |V| - 2`, and `q |N⁺(W₁)| ≥ |V| - 1 + (q-1)|W₁|`. -/
theorem StrictBallSubsetGrowth.exterior_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop}
    (hfree : IsQFree D q) (hcomp : ShortReturnComplete D q)
    (hs : StrictBallSubsetGrowth q D)
    (S : Finset V) (hS : S.Nonempty) (hSp : S ≠ Finset.univ) :
    let X := relImage D S
    let Y := relImage (fun x y => y ∈ outBall D (q - 1) x) X
    let W₁ := exteriorSet q D S
    (Fintype.card V - 1 ≤ Y.card ∧ Fintype.card V + (q - 1) * S.card ≤ q * X.card) ∨
      (2 ≤ W₁.card ∧ W₁ ≠ Finset.univ ∧ X ⊆ relImage D W₁ ∧
        Fintype.card V - 2 ≤ (relImage (fun x y => y ∈ outBall D (q - 1) x) (relImage D W₁)).card ∧
        Fintype.card V - 1 + (q - 1) * W₁.card ≤ q * (relImage D W₁).card) := by
  classical
  dsimp only
  set X := relImage D S
  set Y := relImage (fun x y => y ∈ outBall D (q - 1) x) X
  set W₁ := exteriorSet q D S
  have hWY : W₁.card + Y.card = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
    simpa only [W₁, exteriorSet, Finset.card_univ] using h1
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hSX : S.card < X.card := hs.card_lt_image hq S hS hSp
  have hstrictS : (q - 1) * S.card + Y.card < q * X.card := hs S hS hSp
  by_cases hW1 : W₁.card ≤ 1
  · left
    exact ⟨by omega, by omega⟩
  · right
    have hW2 : 2 ≤ W₁.card := by omega
    have hV2 : 2 ≤ Fintype.card V := by omega
    have hY_ne : Y.Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      have hsing_ne : ({x} : Finset V) ≠ Finset.univ := by
        intro h
        have hc := congrArg Finset.card h
        simp only [Finset.card_singleton, Finset.card_univ] at hc
        omega
      have hx_grow : 1 < (relImage D {x}).card := by
        simpa only [Finset.card_singleton] using
          hs.card_lt_image hq {x} (Finset.singleton_nonempty x) hsing_ne
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (relImage D {x}).card)
      obtain ⟨x', hx', hx'z⟩ := mem_relImage.mp hz
      rw [Finset.mem_singleton] at hx'
      rw [hx'] at hx'z
      have hz_ball : z ∈ outBall D (q - 1) x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, 1, by omega, by omega, z, hx'z, rfl⟩
      exact ⟨z, mem_relImage.mpr ⟨x, hx, hz_ball⟩⟩
    have hW1_ne_univ : W₁ ≠ Finset.univ := by
      intro huniv
      have hYc : Y.card = 0 := by
        have := hWY; rw [huniv, Finset.card_univ] at this; omega
      exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp hYc) hY_ne
    have hXsub : X ⊆ relImage D W₁ :=
      (image_subset_image_exteriorSet hq hfree hcomp S (Or.inl hW2)).1
    set Y₁ := relImage (fun x y => y ∈ outBall D (q - 1) x) (relImage D W₁)
    set W₂ := exteriorSet q D W₁
    have hW2Y1 : W₂.card + Y₁.card = Fintype.card V := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y₁)
      simpa only [W₂, exteriorSet, Finset.card_univ] using h1
    have hW2_le : W₂.card ≤ 2 :=
      (exteriorSet_twoStep_card_le_two hq hfree hcomp S (Or.inl hW2)).1
    have hstrictW1 : (q - 1) * W₁.card + Y₁.card < q * (relImage D W₁).card :=
      hs W₁ (Finset.card_pos.mp (by omega)) hW1_ne_univ
    exact ⟨hW2, hW1_ne_univ, hXsub, by omega, by omega⟩

/-- **Forced Out-Neighborhood Dominator at Small Out-Degree under `StrictBallSubsetGrowth`:**
    Any vertex `v` with `q * d⁺(v) ≤ |V| + q - 2` (for example, any fiber sink in a minimal CH
    counterexample blowup) MUST admit a distinct vertex `w ≠ v` dominating all of `N⁺(v) \ {w}`. -/
theorem StrictBallSubsetGrowth.exists_dominator_of_small_outdeg {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) (hcard : 2 ≤ Fintype.card V) {D : V → V → Prop}
    (hfree : IsQFree D q) (hcomp : ShortReturnComplete D q)
    (hs : StrictBallSubsetGrowth q D) (v : V)
    (hdeg : q * (relImage D {v}).card ≤ Fintype.card V + q - 2) :
    ∃ w : V, w ≠ v ∧ ∀ x ∈ relImage D {v}, w ≠ x → D w x := by
  classical
  have hne_univ : ({v} : Finset V) ≠ Finset.univ := by
    intro h
    have hc := congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ] at hc
    omega
  rcases hs.exterior_dichotomy hq hfree hcomp {v} (Finset.singleton_nonempty v) hne_univ with
    ⟨_, hbig⟩ | ⟨hW2, _, _, _, _⟩
  · simp only [Finset.card_singleton, mul_one] at hbig
    omega
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (exteriorSet q D {v}).card)
    by_cases hav : a = v
    · exact ⟨b, fun hbv => hab (hav.trans hbv.symm),
        (mem_exteriorSet_iff_dom hq hfree hcomp {v} b).mp hb⟩
    · exact ⟨a, hav, (mem_exteriorSet_iff_dom hq hfree hcomp {v} a).mp ha⟩

/-! #### Part 19B: Conjecture 7.2 — `PSD ⇒ Contraction-U`, `M̃_{Φ_q}` Rank-1 Defect,
    Clipped `Φ_q⁺ ⇒ SmallRow`, and Normal Spectral Commutator Splitting -/

/-- **Every `PSD` Graph Admits an Exact Contraction Left Inverse (`M_{Φ_q}(D) ⪰ 0 ⇒ Contraction-U`):**
    Whenever `M_{Φ_q}(D) ⪰ 0` (including every tight circulant and composite blowup such as
    `C₄[C₄]` where nonnegative `P ≥ 0` in the `PA`-LP fails), `B = J - qA` is bijective and
    `U = B⁻¹` is a Euclidean contraction (`‖U‖₂ ≤ 1`) satisfying `U(J - qA) = I` (hence
    `U(J - qA) + (J - qA)ᵀ Uᵀ = 2I`). Thus the symmetrized contraction-`U` master theorem strictly
    subsumes ALL `PSD` digraphs as well as all symmetrized `PA`-LP digraphs. -/
theorem exists_contraction_leftInv_of_normUsq_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (hpsd : ∀ x : V → ℝ, 0 ≤ normUsqShift q D x (∑ u : V, x u)) :
    ∃ U : V → V → ℝ,
      (∀ y : V → ℝ, (∑ u : V, (∑ z : V, U u z * y z) ^ 2) ≤ ∑ z : V, (y z) ^ 2) ∧
      (∀ u x : V, (∑ z : V, U u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))) =
        if u = x then 1 else 0) := by
  let B : V → V → ℝ := fun u v => 1 - (q : ℝ) * (if D u v then (1 : ℝ) else 0)
  have hBx : ∀ x : V → ℝ, ∀ u : V,
      matVec B x u = (∑ v : V, x v) - (q : ℝ) * ∑ v ∈ outN D u, x v := fun x u => by
    unfold matVec
    dsimp only [B]
    have hterm : ∀ v : V, (1 - (q : ℝ) * (if D u v then (1 : ℝ) else 0)) * x v =
        x v - (q : ℝ) * (if D u v then x v else 0) := fun v => by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_outN_eq D u x]
  have hnorm_ge : ∀ x : V → ℝ, (∑ u : V, (x u) ^ 2) ≤ ∑ u : V, (matVec B x u) ^ 2 := fun x => by
    have h := hpsd x
    unfold normUsqShift at h
    simp_rw [hBx x]
    linarith
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := matVec B
      map_add' := fun a b => funext fun u => by
        dsimp only [matVec, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun u => by
        dsimp only [matVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : (∑ u : V, (matVec B x u) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hu : matVec B x u = 0 := congrFun hx u
      rw [hu]; ring
    have hle : (∑ u : V, (x u) ^ 2) ≤ 0 := (hnorm_ge x).trans_eq h0
    have hsq0 : (∑ u : V, (x u) ^ 2) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext u
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq0 u (Finset.mem_univ u))
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  let e : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let U : V → V → ℝ := fun u z => e.symm (Pi.single z (1 : ℝ)) u
  have hUy : ∀ y : V → ℝ, ∀ u : V, (∑ z : V, U u z * y z) = e.symm y u := by
    intro y u
    have hy_decomp : y = ∑ z : V, y z • Pi.single z (1 : ℝ) := by
      funext v
      simp [Finset.sum_apply, Pi.single_apply]
    have hsymm : e.symm y = ∑ z : V, y z • e.symm (Pi.single z (1 : ℝ)) := by
      conv_lhs => rw [hy_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => map_smul e.symm (y z) _
    rw [hsymm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, U]
    ring
  refine ⟨U, ?_, ?_⟩
  · intro y
    have h1 : (∑ u : V, (∑ z : V, U u z * y z) ^ 2) = ∑ u : V, (e.symm y u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hUy y u]
    have h2 : (∑ u : V, (matVec B (e.symm y) u) ^ 2) = ∑ u : V, (y u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have he : matVec B (e.symm y) u = y u := congrFun (e.apply_symm_apply y) u
      rw [he]
    rw [h1, ← h2]
    exact hnorm_ge (e.symm y)
  · intro u x
    have hcol : ∀ z : V, B z x = L (Pi.single x (1 : ℝ)) z := fun z => by
      change B z x = ∑ v : V, B z v * (Pi.single x (1 : ℝ) : V → ℝ) v
      simp [Pi.single_apply]
    have hlhs : (∑ z : V, U u z * B z x) = e.symm (e (Pi.single x (1 : ℝ))) u := by
      simp_rw [hcol]
      exact hUy (L (Pi.single x (1 : ℝ))) u
    change (∑ z : V, U u z * B z x) = if u = x then 1 else 0
    rw [hlhs, e.symm_apply_apply]
    simp [Pi.single_apply]

/-- **Exact `PSD` + Rank-1 Defect Decomposition of `M̃_{Φ_q}(D)` (All Digraphs, All `q`):**
    Splitting `I - J/(n-1) = (I - J/n) - J/(n(n-1))` isolates the exact non-`PSD` rank-1 defect
    `J - I - (q² / (n(n-1))) d⁻ (d⁻)ᵀ` from the always-`PSD` centered variance `q² ‖(I - J/n)Aw‖₂²`. -/
theorem mSubMatForm_eq_centered_var_add_rankOneDefect {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (q : ℕ) (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    mSubMatForm (adjMat D) q w =
      (q : ℝ) ^ 2 *
        (∑ u : V, (matVec (adjMat D) w u -
          (∑ z : V, matVec (adjMat D) w z) / (Fintype.card V : ℝ)) ^ 2) +
      (((∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) -
        (q : ℝ) ^ 2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
          (∑ u : V, ((inN D u).card : ℝ) * w u) ^ 2) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have h2n : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn1_ne : n - 1 ≠ 0 := hn1_pos.ne'
  set S : ℝ := ∑ u : V, matVec (adjMat D) w u
  have hS_inN : S = ∑ v : V, ((inN D v).card : ℝ) * w v := by
    dsimp only [S, matVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hfilt : (∑ u : V, adjMat D u v) = ∑ u ∈ inN D v, (1 : ℝ) := by
      unfold adjMat inN
      rw [Finset.sum_filter]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hvar : (∑ u : V, (matVec (adjMat D) w u - S / n) ^ 2) =
      (∑ u : V, (matVec (adjMat D) w u) ^ 2) - S ^ 2 / n := by
    have hterm : ∀ u : V, (matVec (adjMat D) w u - S / n) ^ 2 =
        (matVec (adjMat D) w u) ^ 2 - (2 * S / n) * matVec (adjMat D) w u + (S / n) ^ 2 :=
      fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ u : V, (matVec (adjMat D) w u) ^ 2) - (2 * S / n) * S + n * (S / n) ^ 2 =
      (∑ u : V, (matVec (adjMat D) w u) ^ 2) - S ^ 2 / n
    field_simp [hn_ne]
    ring
  unfold mSubMatForm
  change (q : ℝ) ^ 2 * ((∑ u : V, (matVec (adjMat D) w u) ^ 2) - S ^ 2 / (n - 1)) +
      ((∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) =
    (q : ℝ) ^ 2 * (∑ u : V, (matVec (adjMat D) w u - S / n) ^ 2) +
      (((∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) -
        (q : ℝ) ^ 2 / (n * (n - 1)) * (∑ u : V, ((inN D u).card : ℝ) * w u) ^ 2)
  rw [hvar, ← hS_inN]
  field_simp [hn_ne, hn1_ne]
  ring

/-- **Exact Equalized-Equilibrium Identity for `Φ_q` (LCP Bridge):**
    At any equalized weight `(I + qA)w = c W · 1`, setting `t = c W` cancels `‖w‖₂²` identically
    and gives `Φ_q(D, w, c W) = (1 - c²) W²` (strictly negative whenever `W > 0, c > 1`). -/
theorem normUsqShift_of_equalized_row {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : ℝ)
    (heq : ∀ u : V, w u + (q : ℝ) * ∑ v ∈ outN D u, w v = c * ∑ v : V, w v) :
    normUsqShift q D w (c * ∑ v : V, w v) = (1 - c ^ 2) * (∑ v : V, w v) ^ 2 := by
  unfold normUsqShift
  have hpt : ∀ u : V, (c * (∑ v : V, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 = (w u) ^ 2 :=
    fun u => by congr 1; linarith [heq u]
  simp_rw [hpt]
  ring

/-- Shifted clipped quadratic functional `Φ_q⁺(D, w, t) = ∑ max(t - q(Aw)_u, 0)² - t² + W² - S₂`. -/
def posNormUsqShift {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (max (t - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- **Direct Clipped-`Φ_q⁺ ⇒ SmallRow` Theorem (Zero Minimality, Per-Graph):**
    If `posNormUsqShift q D w t ≥ 0` for all `t ∈ ℝ` at a nonnegative weight `w` with `W > 0`,
    then some vertex `u` satisfies `w_u + q(Aw)_u ≤ W`. -/
theorem smallRow_of_posNormUsqShift {V : Type*} [Fintype V] [Nonempty V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (hw : ∀ u : V, 0 ≤ w u) (hW : 0 < ∑ u : V, w u)
    (hpos : ∀ t : ℝ, 0 ≤ posNormUsqShift q D w t) :
    ∃ u : V, w u + (q : ℝ) * ∑ v ∈ outN D u, w v ≤ ∑ v : V, w v := by
  by_contra h
  push Not at h
  let f : V → ℝ := fun u => w u + (q : ℝ) * ∑ v ∈ outN D u, w v
  obtain ⟨u₀, _, hu₀_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set t : ℝ := f u₀
  have ht_gt : ∑ v : V, w v < t := h u₀
  have hsum_le : (∑ u : V, (max (t - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2) ≤
      ∑ u : V, (w u) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hle : t - (q : ℝ) * ∑ v ∈ outN D u, w v ≤ w u := by
      have hmin := hu₀_min u (Finset.mem_univ u)
      dsimp only [t, f] at hmin ⊢
      linarith
    have hmax_le : max (t - (q : ℝ) * ∑ v ∈ outN D u, w v) 0 ≤ w u := max_le hle (hw u)
    have hmax_nn : 0 ≤ max (t - (q : ℝ) * ∑ v ∈ outN D u, w v) 0 := le_max_right _ _
    nlinarith only [hmax_le, hmax_nn]
  have hge := hpos t
  unfold posNormUsqShift at hge
  nlinarith only [hge, hsum_le, ht_gt, hW]

/-- **Per-Graph Literal Out-Degree Bound from `Φ_q⁺(D, 1, t) ≥ 0` (Zero Minimality):** -/
theorem outdeg_bound_of_posNormUsqShift {V : Type*} [Fintype V] [Nonempty V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (hpos : ∀ t : ℝ, 0 ≤ posNormUsqShift q D (fun _ => 1) t) :
    ∃ u : V, q * (outN D u).card + 1 ≤ Fintype.card V := by
  have hW : (0 : ℝ) < ∑ _u : V, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos (α := V)
  obtain ⟨u, hu⟩ := smallRow_of_posNormUsqShift q D (fun _ => 1) (fun _ => zero_le_one) hW hpos
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hu
  refine ⟨u, ?_⟩
  have hcast : ((q * (outN D u).card + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    push_cast; linarith
  exact_mod_cast hcast

/-- Non-edge symmetric matrix `C = J - I - A - Aᵀ` (equals adjacency of `D̄` when `D` is oriented). -/
def nonEdgeMat {V : Type*} [DecidableEq V] (D : V → V → Prop) [DecidableRel D] (u v : V) : ℝ :=
  1 - (if u = v then 1 else 0) - adjMat D u v - adjMat D v u

/-- Skew-adjacency matrix `S = A - Aᵀ`. -/
def skewAdjMat {V : Type*} (D : V → V → Prop) [DecidableRel D] (u v : V) : ℝ :=
  adjMat D u v - adjMat D v u

/-- **Exact Spectral Commutator Identity (All Digraphs, All `x ⊥ 1`):**
    Writing `C = J - I - (A + Aᵀ)` and `S = A - Aᵀ`, every `x` with `∑ x = 0` satisfies
    `4 ‖Ax‖₂² = ‖(I + C)x‖₂² + ‖Sx‖₂² + xᵀ [S, C] x`. -/
theorem four_mul_adj_sq_eq_nonedge_add_skew_add_comm {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (hx : (∑ u : V, x u) = 0) :
    4 * (∑ u : V, (matVec (adjMat D) x u) ^ 2) =
      (∑ u : V, (x u + matVec (nonEdgeMat D) x u) ^ 2) +
      (∑ u : V, (matVec (skewAdjMat D) x u) ^ 2) +
      ∑ u : V, x u * (matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u -
        matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u) := by
  have h2A : ∀ u : V, 2 * matVec (adjMat D) x u =
      -(x u + matVec (nonEdgeMat D) x u) + matVec (skewAdjMat D) x u := fun u => by
    unfold matVec nonEdgeMat skewAdjMat
    have h1 : (∑ v : V, (1 - (if u = v then (1 : ℝ) else 0) - adjMat D u v - adjMat D v u) * x v) =
        (∑ v : V, x v) - x u - (∑ v : V, adjMat D u v * x v) - ∑ v : V, adjMat D v u * x v := by
      have hpt : ∀ v : V, (1 - (if u = v then (1 : ℝ) else 0) - adjMat D u v - adjMat D v u) * x v =
          x v - (if u = v then x v else 0) - adjMat D u v * x v - adjMat D v u * x v :=
        fun v => by split_ifs <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      have hdiag : (∑ v : V, if u = v then x v else 0) = x u := by simp
      rw [hdiag]
    have h2 : (∑ v : V, (adjMat D u v - adjMat D v u) * x v) =
        (∑ v : V, adjMat D u v * x v) - ∑ v : V, adjMat D v u * x v := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [h1, h2, hx]
    ring
  have hexp : 4 * (∑ u : V, (matVec (adjMat D) x u) ^ 2) =
      (∑ u : V, (x u + matVec (nonEdgeMat D) x u) ^ 2) +
      (∑ u : V, (matVec (skewAdjMat D) x u) ^ 2) -
      2 * (∑ u : V, (x u + matVec (nonEdgeMat D) x u) * matVec (skewAdjMat D) x u) := by
    rw [Finset.mul_sum]
    have hpt : ∀ u : V, 4 * (matVec (adjMat D) x u) ^ 2 =
        (x u + matVec (nonEdgeMat D) x u) ^ 2 + (matVec (skewAdjMat D) x u) ^ 2 -
        2 * ((x u + matVec (nonEdgeMat D) x u) * matVec (skewAdjMat D) x u) := fun u => by
      have hsq : 4 * (matVec (adjMat D) x u) ^ 2 = (2 * matVec (adjMat D) x u) ^ 2 := by ring
      rw [hsq, h2A u]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hxSx : (∑ u : V, x u * matVec (skewAdjMat D) x u) = 0 := by
    have hswap : (∑ u : V, x u * matVec (skewAdjMat D) x u) =
        -(∑ u : V, x u * matVec (skewAdjMat D) x u) := by
      unfold matVec skewAdjMat
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hC_sym : ∀ u v : V, nonEdgeMat D u v = nonEdgeMat D v u := fun u v => by
    unfold nonEdgeMat
    by_cases h : u = v
    · subst h; ring
    · have h' : v ≠ u := Ne.symm h
      simp only [h, h', ↓reduceIte]; ring
  have hS_skew : ∀ u v : V, skewAdjMat D u v = -skewAdjMat D v u := fun u v => by
    unfold skewAdjMat; ring
  have hCS : (∑ u : V, matVec (nonEdgeMat D) x u * matVec (skewAdjMat D) x u) =
      ∑ u : V, x u * matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u := by
    unfold matVec
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [hC_sym v u]; ring
  have hSC : (∑ u : V, matVec (nonEdgeMat D) x u * matVec (skewAdjMat D) x u) =
      -(∑ u : V, x u * matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u) := by
    let y : V → ℝ := matVec (nonEdgeMat D) x
    change (∑ u : V, y u * matVec (skewAdjMat D) x u) = -(∑ u : V, x u * matVec (skewAdjMat D) y u)
    unfold matVec
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hS_skew v u]; ring
  have hcross : (∑ u : V, (x u + matVec (nonEdgeMat D) x u) * matVec (skewAdjMat D) x u) =
      ∑ u : V, matVec (nonEdgeMat D) x u * matVec (skewAdjMat D) x u := by
    simp_rw [add_mul, Finset.sum_add_distrib, hxSx, zero_add]
  have hcomm : (∑ u : V, x u * (matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u -
      matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u)) =
      (∑ u : V, x u * matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u) -
      ∑ u : V, x u * matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hexp, hcross, hcomm]
  linarith

/-- **Normal Eulerian Spectral Splitting (`[S, C] = 0`, `4 ‖Ax‖₂² = ‖(I + C)x‖₂² + ‖Sx‖₂²`):**
    On every normal (`A Aᵀ = Aᵀ A`) Eulerian (`d⁺ = d⁻`) digraph (covering all Abelian Cayley
    digraphs, circulants, and normal association-scheme digraphs), `[S, C] = 0` identically. -/
theorem four_mul_adj_sq_normal_eulerian {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (heul : ∀ u : V, (outN D u).card = (inN D u).card)
    (hnorm : ∀ u v : V, (∑ z : V, adjMat D u z * adjMat D v z) =
      ∑ z : V, adjMat D z u * adjMat D z v)
    (x : V → ℝ) (hx : (∑ u : V, x u) = 0) :
    4 * (∑ u : V, (matVec (adjMat D) x u) ^ 2) =
      (∑ u : V, (x u + matVec (nonEdgeMat D) x u) ^ 2) +
      (∑ u : V, (matVec (skewAdjMat D) x u) ^ 2) := by
  have hS_row : ∀ u : V, (∑ z : V, skewAdjMat D u z) = 0 := fun u => by
    unfold skewAdjMat
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ z : V, adjMat D u z) = ((outN D u).card : ℝ) := by
      have : (∑ z : V, adjMat D u z) = ∑ z ∈ outN D u, (1 : ℝ) := by
        unfold adjMat outN; rw [Finset.sum_filter]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (∑ z : V, adjMat D z u) = ((inN D u).card : ℝ) := by
      have : (∑ z : V, adjMat D z u) = ∑ z ∈ inN D u, (1 : ℝ) := by
        unfold adjMat inN; rw [Finset.sum_filter]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, h2, heul u, sub_self]
  have hS_col : ∀ v : V, (∑ z : V, skewAdjMat D z v) = 0 := fun v => by
    have hneg : (∑ z : V, skewAdjMat D z v) = -(∑ z : V, skewAdjMat D v z) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ => by unfold skewAdjMat; ring
    rw [hneg, hS_row v, neg_zero]
  have hSC_eq : ∀ u v : V, (∑ z : V, skewAdjMat D u z * nonEdgeMat D z v) =
      ∑ z : V, nonEdgeMat D u z * skewAdjMat D z v := fun u v => by
    have hdiff : (∑ z : V, (skewAdjMat D u z * nonEdgeMat D z v -
        nonEdgeMat D u z * skewAdjMat D z v)) = 0 := by
      have hpt : ∀ z : V, skewAdjMat D u z * nonEdgeMat D z v -
          nonEdgeMat D u z * skewAdjMat D z v =
          (skewAdjMat D u z - skewAdjMat D z v) +
          ((if u = z then skewAdjMat D z v else 0) - (if z = v then skewAdjMat D u z else 0)) -
          2 * (adjMat D u z * adjMat D v z - adjMat D z u * adjMat D z v) := fun z => by
        unfold nonEdgeMat skewAdjMat
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hS_row u, hS_col v, sub_self, zero_add]
      have hd1 : (∑ z : V, if u = z then skewAdjMat D z v else 0) = skewAdjMat D u v := by simp
      have hd2 : (∑ z : V, if z = v then skewAdjMat D u z else 0) = skewAdjMat D u v := by simp
      rw [hd1, hd2, sub_self, hnorm u v, sub_self, mul_zero, sub_self]
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hcomm0 : ∀ u : V, matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u =
      matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u := fun u => by
    unfold matVec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hL : (∑ z : V, skewAdjMat D u z * (nonEdgeMat D z v * x v)) =
        (∑ z : V, skewAdjMat D u z * nonEdgeMat D z v) * x v := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
    have hR : (∑ z : V, nonEdgeMat D u z * (skewAdjMat D z v * x v)) =
        (∑ z : V, nonEdgeMat D u z * skewAdjMat D z v) * x v := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [hL, hR, hSC_eq u v]
  rw [four_mul_adj_sq_eq_nonedge_add_skew_add_comm D x hx]
  simp_rw [hcomm0, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Normal Diregular Non-Edge / Skew Spectral Criterion for All-Shift `Φ_q ≥ 0`:**
    On any normal `r`-diregular digraph of order `n ≥ qr + 1` (`n ≥ 2`), if every `x ⊥ 1`
    satisfies `4 ‖x‖₂² ≤ q² (‖(I + C)x‖₂² + ‖Sx‖₂²)`, then `Φ_q(D, w, t) ≥ 0` holds for every
    signed weight `w ∈ ℝ^n` and every shift `t ∈ ℝ`. -/
theorem normUsqShift_of_normal_diregular_nonedge_skew_gap {q r n : ℕ}
    (hn2 : 2 ≤ n) (hn : q * r + 1 ≤ n)
    (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (hnorm : ∀ u v : Fin n, (∑ z : Fin n, adjMat D u z * adjMat D v z) =
      ∑ z : Fin n, adjMat D z u * adjMat D z v)
    (hgap : ∀ x : Fin n → ℝ, (∑ u : Fin n, x u) = 0 →
      4 * (∑ u : Fin n, (x u) ^ 2) ≤
        (q : ℝ) ^ 2 * ((∑ u : Fin n, (x u + matVec (nonEdgeMat D) x u) ^ 2) +
          ∑ u : Fin n, (matVec (skewAdjMat D) x u) ^ 2))
    (w : Fin n → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  refine normUsqShift_of_diregular_spectral_gap hn2 hn D hreg ?_ w t
  intro x hx
  have heul : ∀ u : Fin n, (outN D u).card = (inN D u).card := fun u =>
    (hreg u).1.trans (hreg u).2.symm
  have hsplit := four_mul_adj_sq_normal_eulerian D heul hnorm x hx
  have hmat_eq : ∀ u : Fin n, matVec (adjMat D) x u = ∑ v ∈ outN D u, x v := fun u => by
    unfold matVec adjMat
    rw [sum_outN_eq D u x]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  simp_rw [hmat_eq] at hsplit
  have hg := hgap x hx
  rw [← hsplit] at hg
  linarith

/-! ### Part 20: Exact `(n + 1)`-Dimensional Lift `C_q = [[-qA, 1], [1ᵀ, 0]]` for All-Shift `Φ_q` -/

/-- Exact `(n + 1) × (n + 1)` linear operator `C_q(D) = [[-qA, 1], [1ᵀ, 0]]` on `Option V`:
    `some u` indexes vertices `V` and `none` indexes the free shift coordinate `t`. -/
def liftMat {V : Type*} (q : ℕ) (D : V → V → Prop) [DecidableRel D] :
    Option V → Option V → ℝ
  | some u, some v => -(q : ℝ) * adjMat D u v
  | some _, none   => 1
  | none,   some _ => 1
  | none,   none   => 0

/-- **Exact `(n + 1)`-Dimensional Factorization of All-Shift `Φ_q` (Zero `n - 1` Denominator):**
    For `z = (w, t) ∈ ℝ^{V ⊕ 1}`, `Φ_q(D, w, t) = ‖C_q z‖₂² - ‖z‖₂²` holds identically for all `n`. -/
theorem normUsqShift_eq_liftMat_sq_sub {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (z : Option V → ℝ) :
    normUsqShift q D (fun u => z (some u)) (z none) =
      (∑ o : Option V, (matVec (liftMat q D) z o) ^ 2) - ∑ o : Option V, (z o) ^ 2 := by
  have hsome : ∀ u : V, matVec (liftMat q D) z (some u) =
      z none - (q : ℝ) * ∑ v ∈ outN D u, z (some v) := fun u => by
    unfold matVec
    rw [Fintype.sum_option]
    dsimp only [liftMat]
    rw [one_mul, sum_outN_eq D u (fun v => z (some v))]
    have hpt : ∀ v : V, -(q : ℝ) * adjMat D u v * z (some v) =
        -(q : ℝ) * (if D u v then z (some v) else 0) := fun v => by
      unfold adjMat; split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum]
    ring
  have hnone : matVec (liftMat q D) z none = ∑ v : V, z (some v) := by
    unfold matVec
    rw [Fintype.sum_option]
    dsimp only [liftMat]
    simp
  rw [Fintype.sum_option, Fintype.sum_option, hnone]
  simp_rw [hsome]
  unfold normUsqShift
  ring

/-- **Exact `(n + 1)`-Dimensional Vector Factorization of All-Shift `Φ_q^{vec}`:** -/
theorem vectorNormUsqShift_eq_liftMat {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) :
    let z : Option V → ι → ℝ := fun o k => Option.elim o (t k) (fun u => v u k)
    vectorNormUsqShift q D v t =
      (∑ o : Option V, ∑ k : ι, (∑ p : Option V, liftMat q D o p * z p k) ^ 2) -
        ∑ o : Option V, ∑ k : ι, (z o k) ^ 2 := by
  dsimp only
  let z : Option V → ι → ℝ := fun o k => Option.elim o (t k) (fun u => v u k)
  have hk : ∀ k : ι, normUsqShift q D (fun u => v u k) (t k) =
      (∑ o : Option V, (∑ p : Option V, liftMat q D o p * z p k) ^ 2) -
        ∑ o : Option V, (z o k) ^ 2 := fun k => by
    simpa only [z, Option.elim_some, Option.elim_none, matVec] using
      normUsqShift_eq_liftMat_sq_sub q D (fun o => z o k)
  unfold vectorNormUsqShift
  simp_rw [hk, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm (f := fun o k => (z o k) ^ 2)]

/-- **All-Shift Symmetrized Contraction-`U` Master Theorem on `ℝ^{n+1}` (`M̃_{Φ_q}(D) ∈ SPN`):**
    If an `(n + 1) × (n + 1)` Euclidean contraction `U` satisfies `R = U C_q` with
    `R_{ww} + R_{ww}ᵀ ≥ 2 I_n` (entrywise), `R_{wt} + R_{tw} = 0` (exact zero on the free-sign
    `w–t` block), and `R_{tt} ≥ 1`, then `0 ≤ vectorNormUsqShift q D v t` for every nonnegative-Gram
    vector family `v` and every vector shift `t` (hence `M̃_{Φ_q}(D) ∈ SPN`). -/
theorem vectorNormUsqShift_of_liftSymContraction {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (U : Option V → Option V → ℝ)
    (hU_contr : ∀ y : Option V → ℝ,
      (∑ o : Option V, (∑ p : Option V, U o p * y p) ^ 2) ≤ ∑ p : Option V, (y p) ^ 2)
    (hR_ww : ∀ u x : V, (if u = x then (2 : ℝ) else 0) ≤
      (∑ a : Option V, U (some u) a * liftMat q D a (some x)) +
      (∑ a : Option V, U (some x) a * liftMat q D a (some u)))
    (hR_wt : ∀ u : V,
      (∑ a : Option V, U (some u) a * liftMat q D a none) +
      (∑ a : Option V, U none a * liftMat q D a (some u)) = 0)
    (hR_tt : (1 : ℝ) ≤ ∑ a : Option V, U none a * liftMat q D a none)
    (v : V → ι → ℝ) (hgram : ∀ u x : V, 0 ≤ ∑ k : ι, v u k * v x k) (t : ι → ℝ) :
    0 ≤ vectorNormUsqShift q D v t := by
  let z : Option V → ι → ℝ := fun o k => Option.elim o (t k) (fun u => v u k)
  let R : Option V → Option V → ℝ := fun o p => ∑ a : Option V, U o a * liftMat q D a p
  let Y : Option V → ι → ℝ := fun a k => ∑ p : Option V, liftMat q D a p * z p k
  let G : Option V → Option V → ℝ := fun o p => ∑ k : ι, z o k * z p k
  have hG_sym : ∀ o p : Option V, G o p = G p o := fun o p =>
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hUY : ∀ o : Option V, ∀ k : ι, (∑ a : Option V, U o a * Y a k) = ∑ p : Option V, R o p * z p k := by
    intro o k
    dsimp only [Y, R]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpt : ∀ a : Option V, U o a * (liftMat q D a p * z p k) =
        (U o a * liftMat q D a p) * z p k := fun a => by ring
    simp_rw [hpt, ← Finset.sum_mul]
  have hstep1 : (∑ o : Option V, ∑ k : ι, (∑ p : Option V, R o p * z p k) ^ 2) ≤
      ∑ a : Option V, ∑ k : ι, (Y a k) ^ 2 := by
    calc (∑ o : Option V, ∑ k : ι, (∑ p : Option V, R o p * z p k) ^ 2)
        = ∑ o : Option V, ∑ k : ι, (∑ a : Option V, U o a * Y a k) ^ 2 :=
          Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun k _ => by rw [hUY o k]
      _ = ∑ k : ι, ∑ o : Option V, (∑ a : Option V, U o a * Y a k) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : ι, ∑ a : Option V, (Y a k) ^ 2 :=
          Finset.sum_le_sum fun k _ => hU_contr (fun a => Y a k)
      _ = ∑ a : Option V, ∑ k : ι, (Y a k) ^ 2 := Finset.sum_comm
  have hsq_lb : ∀ o : Option V, ∀ k : ι,
      2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2) ≤
        (∑ p : Option V, R o p * z p k) ^ 2 - (z o k) ^ 2 := fun o k => by
    have hnn : 0 ≤ ((∑ p : Option V, R o p * z p k) - z o k) ^ 2 := sq_nonneg _
    nlinarith only [hnn]
  have hcross_eq : (∑ o : Option V, ∑ k : ι, 2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2)) =
      ∑ o : Option V, ∑ p : Option V, (R o p + R p o - if o = p then (2 : ℝ) else 0) * G o p := by
    have hA : (∑ o : Option V, ∑ k : ι, z o k * (∑ p : Option V, R o p * z p k)) =
        ∑ o : Option V, ∑ p : Option V, R o p * G o p := by
      refine Finset.sum_congr rfl fun o _ => ?_
      have hinner : ∀ k : ι, z o k * (∑ p : Option V, R o p * z p k) =
          ∑ p : Option V, R o p * (z o k * z p k) := fun k => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    have hB : (∑ o : Option V, ∑ k : ι, (z o k) ^ 2) = ∑ o : Option V, G o o :=
      Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun k _ => sq (z o k)
    have h1 : (∑ o : Option V, ∑ k : ι, 2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2)) =
        2 * (∑ o : Option V, ∑ p : Option V, R o p * G o p) - 2 * (∑ o : Option V, G o o) := by
      have hpt : ∀ o : Option V, ∀ k : ι,
          2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2) =
          2 * (z o k * (∑ p : Option V, R o p * z p k)) - 2 * (z o k) ^ 2 := fun o k => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hB]
    have h2 : (∑ o : Option V, ∑ p : Option V, R p o * G o p) =
        ∑ o : Option V, ∑ p : Option V, R o p * G o p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ => by rw [hG_sym p o]
    have h3 : (∑ o : Option V, ∑ p : Option V, (if o = p then (2 : ℝ) else 0) * G o p) =
        2 * ∑ o : Option V, G o o := by
      have hterm : ∀ o : Option V, (∑ p : Option V, (if o = p then (2 : ℝ) else 0) * G o p) = 2 * G o o :=
        fun o => by simp [ite_mul, zero_mul]
      simp_rw [hterm, ← Finset.mul_sum]
    have h4 : (∑ o : Option V, ∑ p : Option V, (R o p + R p o - if o = p then (2 : ℝ) else 0) * G o p) =
        (∑ o : Option V, ∑ p : Option V, R o p * G o p) +
        (∑ o : Option V, ∑ p : Option V, R p o * G o p) -
        (∑ o : Option V, ∑ p : Option V, (if o = p then (2 : ℝ) else 0) * G o p) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h4, h2, h3]; ring
  have hcross_nn : 0 ≤ ∑ o : Option V, ∑ p : Option V,
      (R o p + R p o - if o = p then (2 : ℝ) else 0) * G o p := by
    rw [Fintype.sum_option]
    have hnone_row : (∑ p : Option V, (R none p + R p none - if none = p then (2 : ℝ) else 0) * G none p) =
        (R none none + R none none - 2) * G none none := by
      rw [Fintype.sum_option]
      simp only [↓reduceIte, reduceCtorEq]
      have hzero : (∑ u : V, (R none (some u) + R (some u) none - 0) * G none (some u)) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hwt := hR_wt u
        dsimp only [R] at hwt ⊢
        have : R none (some u) + R (some u) none - 0 = 0 := by linarith
        rw [this, zero_mul]
      rw [hzero, add_zero]
    have hsome_row : ∀ u : V, 0 ≤ ∑ p : Option V,
        (R (some u) p + R p (some u) - if some u = p then (2 : ℝ) else 0) * G (some u) p := fun u => by
      rw [Fintype.sum_option]
      have hwt0 : (R (some u) none + R none (some u) - if some u = none then (2 : ℝ) else 0) * G (some u) none = 0 := by
        simp only [reduceCtorEq, ↓reduceIte, sub_zero]
        have hwt := hR_wt u
        dsimp only [R] at hwt ⊢
        rw [hwt, zero_mul]
      rw [hwt0, zero_add]
      refine Finset.sum_nonneg fun x _ => ?_
      have hcoeff : 0 ≤ R (some u) (some x) + R (some x) (some u) -
          if some u = some x then (2 : ℝ) else 0 := by
        have hww := hR_ww u x
        dsimp only [R] at hww ⊢
        by_cases hux : u = x
        · subst hux; simp only [↓reduceIte] at hww ⊢; linarith
        · have hsne : (some u : Option V) ≠ some x := fun h => hux (Option.some.inj h)
          simp only [hux, hsne, ↓reduceIte] at hww ⊢; linarith
      exact mul_nonneg hcoeff (by simpa only [G, z, Option.elim_some] using hgram u x)
    have hGtt_nn : 0 ≤ G none none :=
      Finset.sum_nonneg fun k _ => by dsimp only [G, z]; exact mul_self_nonneg (t k)
    have htt_nn : 0 ≤ (R none none + R none none - 2) * G none none :=
      mul_nonneg (by dsimp only [R]; linarith) hGtt_nn
    rw [hnone_row]
    exact add_nonneg htt_nn (Finset.sum_nonneg fun u _ => hsome_row u)
  have hsum_lb : (∑ o : Option V, ∑ k : ι, 2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2)) ≤
      (∑ o : Option V, ∑ k : ι, (∑ p : Option V, R o p * z p k) ^ 2) - ∑ o : Option V, ∑ k : ι, (z o k) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ => hsq_lb o k
  rw [vectorNormUsqShift_eq_liftMat q D v t]
  change 0 ≤ (∑ a : Option V, ∑ k : ι, (Y a k) ^ 2) - ∑ o : Option V, ∑ k : ι, (z o k) ^ 2
  linarith

/-- **All-Shift `PSD ⇒` Exact `(n + 1)`-Dimensional Contraction Left Inverse (`U = C_q⁻¹`):**
    Whenever `Φ_q(D, w, t) ≥ 0` holds for all signed `w` and all `t` (i.e. `M̃_{Φ_q}(D) ⪰ 0`),
    `C_q` is bijective on `ℝ^{V ⊕ 1}` and `U = C_q⁻¹` is a contraction satisfying `U C_q = I_{n+1}`. -/
theorem exists_liftContraction_leftInv_of_normUsqShift_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (hpsd : ∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShift q D w t) :
    ∃ U : Option V → Option V → ℝ,
      (∀ y : Option V → ℝ,
        (∑ o : Option V, (∑ p : Option V, U o p * y p) ^ 2) ≤ ∑ p : Option V, (y p) ^ 2) ∧
      (∀ o p : Option V, (∑ a : Option V, U o a * liftMat q D a p) = if o = p then 1 else 0) := by
  have hnorm_ge : ∀ z : Option V → ℝ,
      (∑ o : Option V, (z o) ^ 2) ≤ ∑ o : Option V, (matVec (liftMat q D) z o) ^ 2 := fun z => by
    have h := hpsd (fun u => z (some u)) (z none)
    rw [normUsqShift_eq_liftMat_sq_sub q D z] at h
    linarith
  let L : (Option V → ℝ) →ₗ[ℝ] (Option V → ℝ) :=
    { toFun := matVec (liftMat q D)
      map_add' := fun a b => funext fun o => by
        dsimp only [matVec, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun o => by
        dsimp only [matVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 : (∑ o : Option V, (matVec (liftMat q D) z o) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      have ho : matVec (liftMat q D) z o = 0 := congrFun hz o
      rw [ho]; ring
    have hsq0 : (∑ o : Option V, (z o) ^ 2) = 0 :=
      le_antisymm ((hnorm_ge z).trans_eq h0) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext o
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq0 o (Finset.mem_univ o))
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  let e : (Option V → ℝ) ≃ₗ[ℝ] (Option V → ℝ) := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let U : Option V → Option V → ℝ := fun o a => e.symm (Pi.single a (1 : ℝ)) o
  have hUy : ∀ y : Option V → ℝ, ∀ o : Option V, (∑ a : Option V, U o a * y a) = e.symm y o := by
    intro y o
    have hy_decomp : y = ∑ a : Option V, y a • Pi.single a (1 : ℝ) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    have hsymm : e.symm y = ∑ a : Option V, y a • e.symm (Pi.single a (1 : ℝ)) := by
      conv_lhs => rw [hy_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul e.symm (y a) _
    rw [hsymm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, U]; ring
  refine ⟨U, ?_, ?_⟩
  · intro y
    have h1 : (∑ o : Option V, (∑ a : Option V, U o a * y a) ^ 2) = ∑ o : Option V, (e.symm y o) ^ 2 :=
      Finset.sum_congr rfl fun o _ => by rw [hUy y o]
    have h2 : (∑ o : Option V, (matVec (liftMat q D) (e.symm y) o) ^ 2) = ∑ o : Option V, (y o) ^ 2 := by
      refine Finset.sum_congr rfl fun o _ => ?_
      have he : matVec (liftMat q D) (e.symm y) o = y o := congrFun (e.apply_symm_apply y) o
      rw [he]
    rw [h1, ← h2]
    exact hnorm_ge (e.symm y)
  · intro o p
    have hcol : ∀ a : Option V, liftMat q D a p = L (Pi.single p (1 : ℝ)) a := fun a => by
      change liftMat q D a p = ∑ b : Option V, liftMat q D a b * (Pi.single p (1 : ℝ) : Option V → ℝ) b
      simp [Pi.single_apply]
    have hlhs : (∑ a : Option V, U o a * liftMat q D a p) = e.symm (e (Pi.single p (1 : ℝ))) o := by
      simp_rw [hcol]
      exact hUy (L (Pi.single p (1 : ℝ))) o
    rw [hlhs, e.symm_apply_apply]
    simp [Pi.single_apply]

/-! ### Part 21: Truncated Arc-Monotone `Φ_q^+`, Reverse-PSD Symmetry, and Maximal Pure-PSD Critical Obstruction -/

/-- Real-parameter all-shift quadratic functional `Φ_λ(D, w, t)` for any `λ : ℝ`. -/
def normUsqShiftR {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (t - lam * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- Real-parameter matrix all-shift quadratic functional `Φ_λ(B, w, t)` for any matrix `B`. -/
def normUsqShiftMat {V : Type*} [Fintype V] (lam : ℝ)
    (B : V → V → ℝ) (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (t - lam * matVec B w u) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- Truncated, arc-monotone all-shift functional
    `Φ_λ^+(D, w, t) = ∑_u max(t - λ (A w)_u, 0)² - t² + (∑ w)² - ∑ w²`. -/
def normUsqShiftPos {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- Real-parameter subdiagonal quadratic form `wᵀ M̃_{Φ_λ}(B) w` for any `λ : ℝ`. -/
def mSubMatFormR {V : Type*} [Fintype V] (B : V → V → ℝ) (lam : ℝ) (x : V → ℝ) : ℝ :=
  lam ^ 2 * ((∑ u : V, (matVec B x u) ^ 2) -
    (∑ u : V, matVec B x u) ^ 2 / ((Fintype.card V : ℝ) - 1)) +
    ((∑ u : V, x u) ^ 2 - ∑ u : V, (x u) ^ 2)

/-- Real-parameter `(n + 1) × (n + 1)` lift operator `C_λ(D) = [[-λ A, 1], [1ᵀ, 0]]`. -/
def liftMatR {V : Type*} (lam : ℝ) (D : V → V → Prop) [DecidableRel D] :
    Option V → Option V → ℝ
  | some u, some v => -lam * adjMat D u v
  | some _, none   => 1
  | none,   some _ => 1
  | none,   none   => 0

private lemma matVec_adjMat_eq_outN {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : V) :
    matVec (adjMat D) w u = ∑ v ∈ outN D u, w v := by
  unfold matVec adjMat
  rw [sum_outN_eq D u w]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

private lemma normUsqShiftR_eq_normUsqShiftMat {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    normUsqShiftR lam D w t = normUsqShiftMat lam (adjMat D) w t := by
  unfold normUsqShiftR normUsqShiftMat
  simp_rw [matVec_adjMat_eq_outN]

private lemma normUsqShift_eq_normUsqShiftR {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    normUsqShift q D w t = normUsqShiftR (q : ℝ) D w t := rfl

private lemma mSubMatFormR_eq_mSubMatForm_one {V : Type*} [Fintype V]
    (B : V → V → ℝ) (lam : ℝ) (x : V → ℝ) :
    mSubMatFormR B lam x = mSubMatForm (fun u v => lam * B u v) 1 x := by
  have hmv : ∀ u : V, matVec (fun a b => lam * B a b) x u = lam * matVec B x u := fun u => by
    unfold matVec
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  unfold mSubMatFormR mSubMatForm
  simp_rw [hmv, mul_pow, ← Finset.mul_sum]
  rw [mul_pow, Nat.cast_one, one_pow, one_mul]
  ring

private lemma mSubMatFormR_eq_mSubMatForm {V : Type*} [Fintype V]
    (B : V → V → ℝ) (q : ℕ) (x : V → ℝ) :
    mSubMatFormR B (q : ℝ) x = mSubMatForm B q x := rfl

private lemma normUsqShiftMat_eq_mSubMatFormR_add_sq {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (lam : ℝ) (B : V → V → ℝ) (w : V → ℝ) (t : ℝ) :
    normUsqShiftMat lam B w t =
      mSubMatFormR B lam w +
      ((Fintype.card V : ℝ) - 1) *
        (t - lam * (∑ u : V, matVec B w u) / ((Fintype.card V : ℝ) - 1)) ^ 2 := by
  have hm1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  unfold normUsqShiftMat mSubMatFormR
  have hsq : (∑ u : V, (t - lam * matVec B w u) ^ 2) =
      (Fintype.card V : ℝ) * t ^ 2 - 2 * t * (lam * ∑ u : V, matVec B w u) +
      lam ^ 2 * ∑ u : V, (matVec B w u) ^ 2 := by
    have ht : ∀ u : V, (t - lam * matVec B w u) ^ 2 =
        t ^ 2 - (2 * t * lam) * matVec B w u + lam ^ 2 * (matVec B w u) ^ 2 := fun u => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsq]
  field_simp [hm1_ne]
  ring

private lemma mSubMatFormR_le_normUsqShiftMat {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (lam : ℝ) (B : V → V → ℝ) (w : V → ℝ) (t : ℝ) :
    mSubMatFormR B lam w ≤ normUsqShiftMat lam B w t := by
  rw [normUsqShiftMat_eq_mSubMatFormR_add_sq hcard lam B w t]
  have hm1_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  linarith [mul_nonneg hm1_nn (sq_nonneg (t - lam * (∑ u : V, matVec B w u) / ((Fintype.card V : ℝ) - 1)))]

/-- **Truncated Domination (`Φ_λ^+ ≤ Φ_λ`):** -/
theorem normUsqShiftPos_le_normUsqShiftR {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    normUsqShiftPos lam D w t ≤ normUsqShiftR lam D w t := by
  unfold normUsqShiftPos normUsqShiftR
  have hle : (∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) ≤
      ∑ u : V, (t - lam * ∑ v ∈ outN D u, w v) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h : 0 ≤ t - lam * ∑ v ∈ outN D u, w v
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), zero_pow (by decide)]
      exact sq_nonneg _
  linarith

/-- **Unconditional Arc Monotonicity of `Φ_λ^+`:**
    Adding arcs to a digraph only decreases `Φ_λ^+(D, w, t)` for all `λ ≥ 0`, `w ≥ 0`, `t ∈ ℝ`. -/
theorem normUsqShiftPos_antitone_arcs {V : Type*} [Fintype V] (lam : ℝ) (hlam : 0 ≤ lam)
    (D₁ D₂ : V → V → Prop) [DecidableRel D₁] [DecidableRel D₂]
    (hsub : ∀ u v : V, D₁ u v → D₂ u v) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    normUsqShiftPos lam D₂ w t ≤ normUsqShiftPos lam D₁ w t := by
  unfold normUsqShiftPos
  have hle : (∑ u : V, (max (t - lam * ∑ v ∈ outN D₂ u, w v) 0) ^ 2) ≤
      ∑ u : V, (max (t - lam * ∑ v ∈ outN D₁ u, w v) 0) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hout : (∑ v ∈ outN D₁ u, w v) ≤ ∑ v ∈ outN D₂ u, w v :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun v hv => mem_outN.mpr (hsub u v (mem_outN.mp hv))) (fun v _ _ => hw v)
    have harg : t - lam * ∑ v ∈ outN D₂ u, w v ≤ t - lam * ∑ v ∈ outN D₁ u, w v := by
      nlinarith
    have hm : max (t - lam * ∑ v ∈ outN D₂ u, w v) 0 ≤
        max (t - lam * ∑ v ∈ outN D₁ u, w v) 0 := max_le_max harg le_rfl
    have hnn : 0 ≤ max (t - lam * ∑ v ∈ outN D₂ u, w v) 0 := le_max_right _ _
    nlinarith
  linarith

/-- **Universal Fractional-Box Domination (`Φ_λ^+(D, w, t) ≤ Φ_λ(B, w, t)` for all `0 ≤ B ≤ A_D`):** -/
theorem normUsqShiftPos_le_matBox {V : Type*} [Fintype V] (lam : ℝ) (hlam : 0 ≤ lam)
    (D : V → V → Prop) [DecidableRel D]
    (B : V → V → ℝ) (hB : ∀ u v : V, 0 ≤ B u v ∧ B u v ≤ adjMat D u v)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    normUsqShiftPos lam D w t ≤ normUsqShiftMat lam B w t := by
  unfold normUsqShiftPos normUsqShiftMat
  have hle : (∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) ≤
      ∑ u : V, (t - lam * matVec B w u) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hmv : matVec B w u ≤ ∑ v ∈ outN D u, w v := by
      rw [← matVec_adjMat_eq_outN D w u]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hB u v).2 (hw v)
    have harg : t - lam * ∑ v ∈ outN D u, w v ≤ t - lam * matVec B w u := by nlinarith
    by_cases h : 0 ≤ t - lam * ∑ v ∈ outN D u, w v
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h), zero_pow (by decide)]
      exact sq_nonneg _
  linarith

/-- **Exact Constructive Fractional-Box Attainment (`Φ_λ^+(D, w, t) = min_{0 ≤ B ≤ A_D} Φ_λ(B, w, t)`):**
    For `λ > 0`, `w ≥ 0`, `t ≥ 0`, row-rescaling every truncated row to hit `t / λ` produces an
    explicit `0 ≤ B ≤ A_D` attaining `normUsqShiftMat lam B w t = normUsqShiftPos lam D w t`. -/
theorem normUsqShiftPos_eq_matBox_attained {V : Type*} [Fintype V] (lam : ℝ) (hlam : 0 < lam)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (_hw : ∀ v, 0 ≤ w v) (t : ℝ) (ht : 0 ≤ t) :
    ∃ B : V → V → ℝ, (∀ u v : V, 0 ≤ B u v ∧ B u v ≤ adjMat D u v) ∧
      normUsqShiftMat lam B w t = normUsqShiftPos lam D w t := by
  let scale : V → ℝ := fun u =>
    if t < lam * ∑ v ∈ outN D u, w v then t / (lam * ∑ v ∈ outN D u, w v) else 1
  let B : V → V → ℝ := fun u v => scale u * adjMat D u v
  refine ⟨B, ?_, ?_⟩
  · intro u v
    have hA_nn : 0 ≤ adjMat D u v := by unfold adjMat; split_ifs <;> norm_num
    have hs_bounds : 0 ≤ scale u ∧ scale u ≤ 1 := by
      dsimp only [scale]
      split_ifs with hlt
      · have hden_pos : 0 < lam * ∑ v ∈ outN D u, w v := lt_of_le_of_lt ht hlt
        exact ⟨div_nonneg ht hden_pos.le, (div_le_one hden_pos).mpr hlt.le⟩
      · exact ⟨zero_le_one, le_rfl⟩
    exact ⟨mul_nonneg hs_bounds.1 hA_nn, by nlinarith [hs_bounds.2, hA_nn]⟩
  · unfold normUsqShiftMat normUsqShiftPos
    have hsum : (∑ u : V, (t - lam * matVec B w u) ^ 2) =
        ∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hmv : matVec B w u = scale u * ∑ v ∈ outN D u, w v := by
        rw [← matVec_adjMat_eq_outN D w u]
        unfold matVec B
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hmv]
      dsimp only [scale]
      split_ifs with hlt
      · have hden_ne : lam * ∑ v ∈ outN D u, w v ≠ 0 := ne_of_gt (lt_of_le_of_lt ht hlt)
        have hsum_ne : ∑ v ∈ outN D u, w v ≠ 0 := right_ne_zero_of_mul hden_ne
        have hmul : lam * (t / (lam * ∑ v ∈ outN D u, w v) * ∑ v ∈ outN D u, w v) = t := by
          field_simp [ne_of_gt hlam, hsum_ne]
        rw [hmul, sub_self, max_eq_right (by linarith)]
      · rw [one_mul, max_eq_left (by linarith)]
    rw [hsum]

private theorem normUsqShiftMat_of_weighted_arc_le {V : Type*} [Fintype V] [Nonempty V]
    (lam : ℝ) (hlam : 0 ≤ lam) (B : V → V → ℝ) (hB_nn : ∀ u v : V, 0 ≤ B u v)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ)
    (harc : lam * (∑ u : V, w u * matVec B w u) ≤ (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) :
    0 ≤ normUsqShiftMat lam B w t := by
  let W : ℝ := ∑ u : V, w u
  let S2 : ℝ := ∑ u : V, (w u) ^ 2
  have hS2_le : S2 ≤ W ^ 2 := sum_sq_le_sq_sum_of_nonneg w hw
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun u _ => hw u
  have hmv_nn : ∀ u : V, 0 ≤ matVec B w u := fun u =>
    Finset.sum_nonneg fun v _ => mul_nonneg (hB_nn u v) (hw v)
  by_cases ht0 : t ≤ 0
  · have hterm : ∀ u : V, t ^ 2 ≤ (t - lam * matVec B w u) ^ 2 := fun u => by
      have hqa : 0 ≤ lam * matVec B w u := mul_nonneg hlam (hmv_nn u)
      nlinarith only [ht0, hqa]
    let v0 : V := Classical.arbitrary V
    have hsum : t ^ 2 ≤ ∑ u : V, (t - lam * matVec B w u) ^ 2 :=
      le_trans (hterm v0)
        (Finset.single_le_sum (f := fun u => (t - lam * matVec B w u) ^ 2)
          (fun u _ => sq_nonneg _) (Finset.mem_univ v0))
    unfold normUsqShiftMat
    change 0 ≤ (∑ u : V, (t - lam * matVec B w u) ^ 2) - t ^ 2 + W ^ 2 - S2
    linarith
  push Not at ht0
  by_cases htW : W ≤ t
  · let c : ℝ := t - W
    have hc : 0 ≤ c := by dsimp only [c]; linarith
    let g : V → ℝ := fun u => W - w u - lam * matVec B w u
    have hrew : ∀ u : V, t - lam * matVec B w u = w u + (g u + c) := fun u => by
      dsimp only [c, g]; ring
    have hwg : (∑ u : V, w u * g u) = W ^ 2 - S2 - lam * ∑ u : V, w u * matVec B w u := by
      have hterm : ∀ u : V, w u * g u = W * w u - (w u) ^ 2 - lam * (w u * matVec B w u) :=
        fun u => by dsimp only [g]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change W * W - S2 - _ = _
      ring
    have hwg_nn : 0 ≤ ∑ u : V, w u * g u := by rw [hwg]; linarith
    have hid : normUsqShiftMat lam B w t =
        2 * (∑ u : V, w u * g u) + (∑ u : V, (g u + c) ^ 2) - c ^ 2 := by
      unfold normUsqShiftMat
      have hsq : ∀ u : V, (t - lam * matVec B w u) ^ 2 =
          (w u) ^ 2 + 2 * (w u * g u) + 2 * c * w u + (g u + c) ^ 2 := fun u => by
        rw [hrew u]; ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (S2 + 2 * ∑ u : V, w u * g u + 2 * c * W + ∑ u : V, (g u + c) ^ 2) -
          t ^ 2 + W ^ 2 - S2 = _
      have ht_eq : t = W + c := by dsimp only [c]; ring
      rw [ht_eq]; ring
    have hex : ∃ j : V, c ^ 2 ≤ (g j + c) ^ 2 := by
      by_contra hno
      push Not at hno
      have hneg : ∀ u : V, g u < 0 := fun u => by
        by_contra hu; push Not at hu
        exact (hno u).not_ge (by nlinarith only [hc, hu])
      have hw0 : ∀ u : V, w u = 0 := fun u => by
        by_contra hu
        have hwp : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hu)
        have hlt : (∑ v : V, w v * g v) < 0 :=
          (Finset.sum_lt_sum (s := Finset.univ) (f := fun v => w v * g v) (g := fun _ => (0 : ℝ))
            (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hw v) (hneg v).le)
            ⟨u, Finset.mem_univ u, mul_neg_of_pos_of_neg hwp (hneg u)⟩).trans_eq (by simp)
        linarith
      let v0 : V := Classical.arbitrary V
      have hg0 : g v0 = 0 := by
        dsimp only [g, W, matVec]
        simp [hw0]
      linarith [hneg v0]
    obtain ⟨j, hj⟩ := hex
    have hsum_gc : c ^ 2 ≤ ∑ u : V, (g u + c) ^ 2 :=
      le_trans hj (Finset.single_le_sum (fun u _ => sq_nonneg (g u + c)) (Finset.mem_univ j))
    rw [hid]; linarith
  push Not at htW
  by_cases hgap : S2 ≤ W ^ 2 - t ^ 2
  · unfold normUsqShiftMat
    have hsq_nn : 0 ≤ ∑ u : V, (t - lam * matVec B w u) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    change 0 ≤ (∑ u : V, (t - lam * matVec B w u) ^ 2) - t ^ 2 + W ^ 2 - S2
    linarith
  push Not at hgap
  have hW2t2_pos : 0 < W ^ 2 - t ^ 2 := by nlinarith only [ht0, htW]
  have hS2_pos : 0 < S2 := by linarith
  have hdot : S2 - W * (W - t) ≤ ∑ u : V, w u * (t - lam * matVec B w u) := by
    have hterm : ∀ u : V, w u * (t - lam * matVec B w u) =
        t * w u - lam * (w u * matVec B w u) := fun u => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change S2 - W * (W - t) ≤ t * W - lam * ∑ u : V, w u * matVec B w u
    linarith
  have hlhs_pos : 0 < S2 - W * (W - t) := by nlinarith only [ht0, htW, hgap]
  have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq w (fun u => t - lam * matVec B w u)
  have hsq_le : (S2 - W * (W - t)) ^ 2 ≤ (∑ u : V, w u * (t - lam * matVec B w u)) ^ 2 := by
    nlinarith only [hlhs_pos, hdot]
  have halg : (S2 - W * (W - t)) ^ 2 = S2 * (S2 - (W ^ 2 - t ^ 2)) + (W - t) ^ 2 * (W ^ 2 - S2) := by
    ring
  have hextra : 0 ≤ (W - t) ^ 2 * (W ^ 2 - S2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hprod_le : S2 * (S2 - (W ^ 2 - t ^ 2)) ≤ S2 * (∑ u : V, (t - lam * matVec B w u) ^ 2) := by
    linarith
  have hfinal : S2 - (W ^ 2 - t ^ 2) ≤ ∑ u : V, (t - lam * matVec B w u) ^ 2 := by
    nlinarith only [hS2_pos, hprod_le]
  unfold normUsqShiftMat
  change 0 ≤ (∑ u : V, (t - lam * matVec B w u) ^ 2) - t ^ 2 + W ^ 2 - S2
  linarith

/-- **Unconditional Fractional Oriented-Graph `Φ₂ ≥ 0` (`B ∈ matBox D`):**
    For EVERY oriented graph `D`, EVERY fractional subgraph `0 ≤ B ≤ A_D`, EVERY `w ≥ 0`,
    and EVERY `t ∈ ℝ`, `0 ≤ normUsqShiftMat 2 B w t`. -/
theorem normUsqShiftMat_q2_nonneg_of_matBox {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (B : V → V → ℝ) (hB : ∀ u v : V, 0 ≤ B u v ∧ B u v ≤ adjMat D u v)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    0 ≤ normUsqShiftMat 2 B w t := by
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨v, h1, u, h2, rfl⟩
  refine normUsqShiftMat_of_weighted_arc_le 2 (by norm_num) B (fun u v => (hB u v).1) w hw t ?_
  have hpair : ∀ u v : V, (B u v + B v u) * (w u * w v) ≤ (if u = v then 0 else w u * w v) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have h0 : adjMat D u u = 0 := by simp [adjMat, hirr u]
      have hBuu : B u u = 0 := le_antisymm (by linarith [(hB u u).2]) (hB u u).1
      simp [hBuu]
    · simp only [huv, ↓reduceIte]
      have hsum1 : adjMat D u v + adjMat D v u ≤ 1 := by
        unfold adjMat
        by_cases h1 : D u v
        · simp [h1, hasym u v h1]
        · by_cases h2 : D v u <;> simp [h1, h2]
      have hBsum : B u v + B v u ≤ 1 := by linarith [(hB u v).2, (hB v u).2, hsum1]
      nlinarith [mul_nonneg (hw u) (hw v)]
  have h1 : (∑ u : V, w u * matVec B w u) = ∑ u : V, ∑ v : V, B u v * (w u * w v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold matVec; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : (∑ u : V, ∑ v : V, B v u * (w u * w v)) = ∑ u : V, ∑ v : V, B u v * (w u * w v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have h2sum : 2 * (∑ u : V, w u * matVec B w u) =
      ∑ u : V, ∑ v : V, (B u v + B v u) * (w u * w v) := by
    rw [h1, two_mul]
    conv_lhs => arg 2; rw [← h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hW2 : (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2 =
      ∑ u : V, ∑ v : V, if u = v then 0 else w u * w v := by
    have hsq : (∑ u : V, w u) ^ 2 = ∑ u : V, ∑ v : V, w u * w v := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    have hdiag : (∑ u : V, (w u) ^ 2) = ∑ u : V, ∑ v : V, if u = v then w u * w v else 0 := by
      refine Finset.sum_congr rfl fun u _ => by simp [sq]
    rw [hsq, hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [h2sum, hW2]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair u v

/-- **Unconditional Truncated `Φ₂^+ ≥ 0` on Every Oriented Graph (All `w ≥ 0`, All `t ≥ 0`):** -/
theorem normUsqShiftPos_q2_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ normUsqShiftPos 2 D w t := by
  obtain ⟨B, hB, hEq⟩ := normUsqShiftPos_eq_matBox_attained 2 (by norm_num) D w hw t ht
  rw [← hEq]
  exact normUsqShiftMat_q2_nonneg_of_matBox D hf B hB w hw t

/-- **Support Monotonicity of `Φ_λ^+`:** dropping zero-weight vertices only decreases `Φ_λ^+`. -/
theorem normUsqShiftPos_support_monotone {V : Type*} [Fintype V] [DecidableEq V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (S : Finset V) (w : V → ℝ)
    (hsupp : ∀ v, v ∉ S → w v = 0) (t : ℝ) :
    normUsqShiftPos lam (fun u v : {x // x ∈ S} => D u.1 v.1) (fun u => w u.1) t ≤
      normUsqShiftPos lam D w t := by
  classical
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u v => D u.1 v.1
  let ws : {x // x ∈ S} → ℝ := fun u => w u.1
  have hsum_sub : ∀ f : V → ℝ, (∀ v, v ∉ S → f v = 0) →
      (∑ u : {x // x ∈ S}, f u.1) = ∑ v : V, f v := fun f hf => by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := f)]
    exact Finset.sum_subset (Finset.subset_univ S) (fun v _ hvS => hf v hvS)
  have hW_eq : (∑ u : {x // x ∈ S}, ws u) = ∑ v : V, w v := hsum_sub w hsupp
  have hS2_eq : (∑ u : {x // x ∈ S}, (ws u) ^ 2) = ∑ v : V, (w v) ^ 2 :=
    hsum_sub (fun v => (w v) ^ 2) (fun v hv => by rw [hsupp v hv]; ring)
  have hout_eq : ∀ u : {x // x ∈ S}, (∑ v ∈ outN Ds u, ws v) = ∑ v ∈ outN D u.1, w v := fun u => by
    rw [sum_outN_eq Ds u ws, sum_outN_eq D u.1 w]
    exact hsum_sub (fun v => if D u.1 v then w v else 0) (fun v hv => by simp [hsupp v hv])
  have hsq_le : (∑ u : {x // x ∈ S}, (max (t - lam * ∑ v ∈ outN Ds u, ws v) 0) ^ 2) ≤
      ∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2 := by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  unfold normUsqShiftPos
  change (∑ u : {x // x ∈ S}, (max (t - lam * ∑ v ∈ outN Ds u, ws v) 0) ^ 2) - t ^ 2 +
      (∑ u : {x // x ∈ S}, ws u) ^ 2 - (∑ u : {x // x ∈ S}, (ws u) ^ 2) ≤ _
  rw [hW_eq, hS2_eq]
  linarith

/-- **Modular Substitution Inequality for `Φ_λ^+` (All `λ ≥ 0`, All Loopless Bases):** -/
theorem normUsqShiftPos_subst_ge {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] (lam : ℝ) (hlam : 0 ≤ lam)
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (hw : ∀ z, 0 ≤ w z) (t : ℝ) :
    normUsqShiftPos lam D₀ (substWeight x₀ w) t +
      normUsqShiftPos lam H (fun a => w (Sum.inr a))
        (max (t - lam * ∑ y ∈ outN D₀ x₀, substWeight x₀ w y) 0) ≤
      normUsqShiftPos lam (substAdj D₀ x₀ H) w t := by
  classical
  let D := substAdj D₀ x₀ H
  let w₀ := substWeight x₀ w
  let wH : U → ℝ := fun a => w (Sum.inr a)
  let WH : ℝ := ∑ a : U, wH a
  let tH : ℝ := t - lam * ∑ y ∈ outN D₀ x₀, w₀ y
  have hw₀_x : w₀ x₀ = WH := by simp [w₀, substWeight, WH, wH]
  have hw₀_ne : ∀ u : {u : V₀ // u ≠ x₀}, w₀ u.1 = w (Sum.inl u) := fun u => by
    simp [w₀, substWeight, u.2]
  have hout_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ y ∈ outN D (Sum.inl u), w y) = ∑ y ∈ outN D₀ u.1, w₀ y := fun u => by
    rw [sum_outN_eq D, sum_outN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ u.1 v then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases hux : D₀ u.1 x₀
      · simp [hux, hw₀_x, WH, wH]
      · simp [hux]
  have hout_inr : ∀ a : U,
      (∑ y ∈ outN D (Sum.inr a), w y) =
        (∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b := fun a => by
    rw [sum_outN_eq D, sum_outN_eq D₀, sum_outN_eq H, Fintype.sum_sum_type]
    dsimp only [D, substAdj]
    congr 1
    rw [← sum_ne_add_at x₀ (fun v => if D₀ x₀ v then w₀ v else 0)]
    simp only [hirr_x₀, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  have hW_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, w u) = ∑ v : V₀, w₀ v := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ w₀, hw₀_x]
    congr 1; exact Finset.sum_congr rfl fun u _ => (hw₀_ne u).symm
  have hW2_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (w u) ^ 2) =
      (∑ v : V₀, (w₀ v) ^ 2) - WH ^ 2 + ∑ a : U, (wH a) ^ 2 := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ (fun v => (w₀ v) ^ 2), hw₀_x]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (w (Sum.inl u)) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (w₀ u.1) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hw₀_ne u]
    rw [h1]; dsimp only [wH]; ring
  have hterm_inr : ∀ a : U,
      (max (max tH 0 - lam * ∑ b ∈ outN H a, wH b) 0) ^ 2 =
        (max (t - lam * ∑ y ∈ outN D (Sum.inr a), w y) 0) ^ 2 := fun a => by
    rw [hout_inr a]
    have hnn : 0 ≤ lam * ∑ b ∈ outN H a, wH b :=
      mul_nonneg hlam (Finset.sum_nonneg fun b _ => hw (Sum.inr b))
    by_cases htH : 0 ≤ tH
    · rw [max_eq_left htH]
      have heq : tH - lam * ∑ b ∈ outN H a, wH b =
          t - lam * ((∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b) := by
        dsimp only [tH]; ring
      rw [heq]
    · push Not at htH
      rw [max_eq_right htH.le]
      have h1 : 0 - lam * ∑ b ∈ outN H a, wH b ≤ 0 := by linarith
      have h2 : t - lam * ((∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b) ≤ 0 := by
        dsimp only [tH] at htH; linarith
      rw [max_eq_right h1, max_eq_right h2]
  have hsq_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) =
      (∑ v : V₀, (max (t - lam * ∑ y ∈ outN D₀ v, w₀ y) 0) ^ 2) - (max tH 0) ^ 2 +
      ∑ a : U, (max (max tH 0 - lam * ∑ b ∈ outN H a, wH b) 0) ^ 2 := by
    rw [Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => (max (t - lam * ∑ y ∈ outN D₀ v, w₀ y) 0) ^ 2)]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (max (t - lam * ∑ v ∈ outN D (Sum.inl u), w v) 0) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (max (t - lam * ∑ y ∈ outN D₀ u.1, w₀ y) 0) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hout_inl u]
    have h2 : (∑ a : U, (max (t - lam * ∑ v ∈ outN D (Sum.inr a), w v) 0) ^ 2) =
        ∑ a : U, (max (max tH 0 - lam * ∑ b ∈ outN H a, wH b) 0) ^ 2 :=
      Finset.sum_congr rfl fun a _ => (hterm_inr a).symm
    rw [h1, h2]; dsimp only [tH]; ring
  unfold normUsqShiftPos
  change _ ≤ (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) - t ^ 2 +
      (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, w u) ^ 2 - (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (w u) ^ 2)
  rw [hsq_eq, hW_eq, hW2_eq]
  dsimp only [w₀, wH, WH, tH]
  linarith

/-- **Exact Reverse-Duality Identity for `Φ_λ^+`:**
    Whenever `w ≥ 0` (`∑ w = 1`), `r_u = max(t - λ (A w)_u, 0)` satisfies `∑ r = t`,
    `∀ v, λ (Aᵀ r)_v + w_v = 1 + ε`, and `Φ_λ^+(D, w, t) = -ε`, then on the reversed digraph `Dᵀ`,
    `Φ_λ^+(Dᵀ, r, 1 + ε) = -ε (1 + ε)`. -/
theorem normUsqShiftPos_reverse_duality {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ u : V, w u = 1)
    (t ε : ℝ)
    (hr_sum : ∑ u : V, max (t - lam * ∑ v ∈ outN D u, w v) 0 = t)
    (hKKT : ∀ v : V, lam * (∑ u ∈ outN (revAdj D) v, max (t - lam * ∑ z ∈ outN D u, w z) 0) +
      w v = 1 + ε)
    (hval : normUsqShiftPos lam D w t = -ε) :
    normUsqShiftPos lam (revAdj D) (fun u => max (t - lam * ∑ v ∈ outN D u, w v) 0) (1 + ε) =
      -ε * (1 + ε) := by
  let r : V → ℝ := fun u => max (t - lam * ∑ v ∈ outN D u, w v) 0
  have hrev_term : ∀ v : V,
      max ((1 + ε) - lam * ∑ u ∈ outN (revAdj D) v, r u) 0 = w v := fun v => by
    have hv := hKKT v
    have hdiff : (1 + ε) - lam * ∑ u ∈ outN (revAdj D) v, r u = w v := by
      dsimp only [r]; linarith
    rw [hdiff, max_eq_left (hw v)]
  unfold normUsqShiftPos at hval ⊢
  change (∑ v : V, (max ((1 + ε) - lam * ∑ u ∈ outN (revAdj D) v, r u) 0) ^ 2) - (1 + ε) ^ 2 +
      (∑ u : V, r u) ^ 2 - ∑ u : V, (r u) ^ 2 = -ε * (1 + ε)
  simp_rw [hrev_term]
  rw [hr_sum]
  change (∑ u : V, (r u) ^ 2) - t ^ 2 + (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2 = -ε at hval
  rw [hw1, one_pow] at hval
  linarith

/-- **Exact Transpose Identity for the `(n + 1)`-Dimensional Lift (`C_λ(D)ᵀ = C_λ(Dᵀ)`):** -/
theorem liftMatR_transpose_eq_revAdj {V : Type*} (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (o p : Option V) :
    liftMatR lam D p o = liftMatR lam (revAdj D) o p := by
  cases o with
  | none => cases p <;> rfl
  | some a =>
    cases p with
    | none => rfl
    | some b => by_cases h : D b a <;> simp [liftMatR, adjMat, revAdj, h]

/-- **Exact `(n + 1)`-Dimensional Factorization for Real-Parameter `normUsqShiftR`:** -/
theorem normUsqShiftR_eq_liftMatR_sq_sub {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (z : Option V → ℝ) :
    normUsqShiftR lam D (fun u => z (some u)) (z none) =
      (∑ o : Option V, (matVec (liftMatR lam D) z o) ^ 2) - ∑ o : Option V, (z o) ^ 2 := by
  have hsome : ∀ u : V, matVec (liftMatR lam D) z (some u) =
      z none - lam * ∑ v ∈ outN D u, z (some v) := fun u => by
    unfold matVec
    rw [Fintype.sum_option]
    dsimp only [liftMatR]
    rw [one_mul, sum_outN_eq D u (fun v => z (some v))]
    have hpt : ∀ v : V, -lam * adjMat D u v * z (some v) =
        -lam * (if D u v then z (some v) else 0) := fun v => by
      unfold adjMat; split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum]
    ring
  have hnone : matVec (liftMatR lam D) z none = ∑ v : V, z (some v) := by
    unfold matVec
    rw [Fintype.sum_option]
    dsimp only [liftMatR]
    simp
  rw [Fintype.sum_option, Fintype.sum_option, hnone]
  simp_rw [hsome]
  unfold normUsqShiftR
  ring

private lemma exists_liftR_contraction_inv {V : Type*} [Fintype V] [DecidableEq V]
    (lam : ℝ) (D : V → V → Prop) [DecidableRel D]
    (hpsd : ∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam D w t) :
    ∃ U : Option V → Option V → ℝ,
      (∀ y : Option V → ℝ,
        (∑ o : Option V, (∑ p : Option V, U o p * y p) ^ 2) ≤ ∑ p : Option V, (y p) ^ 2) ∧
      (∀ o p : Option V, (∑ a : Option V, U o a * liftMatR lam D a p) = if o = p then 1 else 0) ∧
      (∀ o p : Option V, (∑ a : Option V, liftMatR lam D o a * U a p) = if o = p then 1 else 0) := by
  have hnorm_ge : ∀ z : Option V → ℝ,
      (∑ o : Option V, (z o) ^ 2) ≤ ∑ o : Option V, (matVec (liftMatR lam D) z o) ^ 2 := fun z => by
    have h := hpsd (fun u => z (some u)) (z none)
    rw [normUsqShiftR_eq_liftMatR_sq_sub lam D z] at h
    linarith
  let L : (Option V → ℝ) →ₗ[ℝ] (Option V → ℝ) :=
    { toFun := matVec (liftMatR lam D)
      map_add' := fun a b => funext fun o => by
        dsimp only [matVec, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun o => by
        dsimp only [matVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 : (∑ o : Option V, (matVec (liftMatR lam D) z o) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      have ho : matVec (liftMatR lam D) z o = 0 := congrFun hz o
      rw [ho]; ring
    have hsq0 : (∑ o : Option V, (z o) ^ 2) = 0 :=
      le_antisymm ((hnorm_ge z).trans_eq h0) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext o
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq0 o (Finset.mem_univ o))
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  let e : (Option V → ℝ) ≃ₗ[ℝ] (Option V → ℝ) := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let U : Option V → Option V → ℝ := fun o a => e.symm (Pi.single a (1 : ℝ)) o
  have hUy : ∀ y : Option V → ℝ, ∀ o : Option V, (∑ a : Option V, U o a * y a) = e.symm y o := by
    intro y o
    have hy_decomp : y = ∑ a : Option V, y a • Pi.single a (1 : ℝ) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    have hsymm : e.symm y = ∑ a : Option V, y a • e.symm (Pi.single a (1 : ℝ)) := by
      conv_lhs => rw [hy_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul e.symm (y a) _
    rw [hsymm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, U]; ring
  refine ⟨U, ?_, ?_, ?_⟩
  · intro y
    have h1 : (∑ o : Option V, (∑ a : Option V, U o a * y a) ^ 2) = ∑ o : Option V, (e.symm y o) ^ 2 :=
      Finset.sum_congr rfl fun o _ => by rw [hUy y o]
    have h2 : (∑ o : Option V, (matVec (liftMatR lam D) (e.symm y) o) ^ 2) = ∑ o : Option V, (y o) ^ 2 :=
      Finset.sum_congr rfl fun o _ => by
        have he : matVec (liftMatR lam D) (e.symm y) o = y o := congrFun (e.apply_symm_apply y) o
        rw [he]
    rw [h1, ← h2]
    exact hnorm_ge (e.symm y)
  · intro o p
    have hcol : ∀ a : Option V, liftMatR lam D a p = L (Pi.single p (1 : ℝ)) a := fun a => by
      change liftMatR lam D a p = ∑ b : Option V, liftMatR lam D a b * (Pi.single p (1 : ℝ) : Option V → ℝ) b
      simp [Pi.single_apply]
    have hlhs : (∑ a : Option V, U o a * liftMatR lam D a p) = e.symm (e (Pi.single p (1 : ℝ))) o := by
      simp_rw [hcol]; exact hUy (L (Pi.single p (1 : ℝ))) o
    rw [hlhs, e.symm_apply_apply]; simp [Pi.single_apply]
  · intro o p
    have hright : (∑ a : Option V, liftMatR lam D o a * U a p) = e (e.symm (Pi.single p (1 : ℝ))) o := rfl
    rw [hright, e.apply_symm_apply]; simp [Pi.single_apply]

/-- **Exact Singular-Value Reverse-PSD Symmetry (`M̃_{Φ_λ}(D) ⪰ 0 ↔ M̃_{Φ_λ}(Dᵀ) ⪰ 0`):**
    Because `C_λ(D)ᵀ = C_λ(Dᵀ)` is a finite square operator, `‖C_λ(D) z‖₂ ≥ ‖z‖₂` for all `z`
    iff `‖C_λ(Dᵀ) z‖₂ ≥ ‖z‖₂` for all `z`. -/
theorem normUsqShiftR_psd_iff_revAdj {V : Type*} [Fintype V] [DecidableEq V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] :
    (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam D w t) ↔
      (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam (revAdj D) w t) := by
  have himp : ∀ (G : V → V → Prop) [DecidableRel G],
      (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam G w t) →
      (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam (revAdj G) w t) := by
    intro G _ hpsd
    obtain ⟨U, hU_contr, _, hCU⟩ := exists_liftR_contraction_inv lam G hpsd
    have hUT_contr : ∀ x : Option V → ℝ,
        (∑ o : Option V, (∑ p : Option V, U p o * x p) ^ 2) ≤ ∑ p : Option V, (x p) ^ 2 := by
      intro x
      let y : Option V → ℝ := fun o => ∑ p : Option V, U p o * x p
      set Y2 : ℝ := ∑ o : Option V, (y o) ^ 2
      have hY2_nn : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rcases eq_or_lt_of_le hY2_nn with hY0 | hYpos
      · exact hY0.symm.trans_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · have hdot : Y2 = ∑ p : Option V, x p * (∑ o : Option V, U p o * y o) := by
          dsimp only [Y2]
          have h1 : (∑ o : Option V, (y o) ^ 2) = ∑ o : Option V, (∑ p : Option V, U p o * x p) * y o :=
            Finset.sum_congr rfl fun o _ => by dsimp only [y]; ring
          rw [h1]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => by ring
        have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq x (fun p => ∑ o : Option V, U p o * y o)
        rw [← hdot] at hcs
        have hUy := hU_contr y
        have hprod : Y2 * Y2 ≤ (∑ p : Option V, (x p) ^ 2) * Y2 := by
          calc Y2 * Y2 = Y2 ^ 2 := by ring
            _ ≤ (∑ p : Option V, (x p) ^ 2) * ∑ p : Option V, (∑ o : Option V, U p o * y o) ^ 2 := hcs
            _ ≤ (∑ p : Option V, (x p) ^ 2) * Y2 :=
                mul_le_mul_of_nonneg_left hUy (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact le_of_mul_le_mul_right hprod hYpos
    intro w t
    let z : Option V → ℝ := fun o => Option.elim o t w
    have hz_eq : normUsqShiftR lam (revAdj G) w t =
        (∑ o : Option V, (matVec (liftMatR lam (revAdj G)) z o) ^ 2) - ∑ o : Option V, (z o) ^ 2 := by
      simpa only [z, Option.elim_some, Option.elim_none] using
        normUsqShiftR_eq_liftMatR_sq_sub lam (revAdj G) z
    rw [hz_eq]
    let x : Option V → ℝ := matVec (liftMatR lam (revAdj G)) z
    have hrec : ∀ o : Option V, (∑ p : Option V, U p o * x p) = z o := fun o => by
      dsimp only [x, matVec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ q : Option V,
          (∑ p : Option V, U p o * (liftMatR lam (revAdj G) p q * z q)) =
          (if q = o then 1 else 0) * z q := fun q => by
        have h1 : (∑ p : Option V, U p o * (liftMatR lam (revAdj G) p q * z q)) =
            (∑ p : Option V, liftMatR lam G q p * U p o) * z q := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by
            rw [← liftMatR_transpose_eq_revAdj lam G p q]; ring
        rw [h1, hCU q o]
      simp_rw [hinner]
      simp
    have hle := hUT_contr x
    simp_rw [hrec] at hle
    linarith
  exact ⟨himp D, fun h => by
    have hrev : revAdj (revAdj D) = D := rfl
    have := himp (revAdj D) h
    simpa only [hrev] using this⟩

/-- **Exact Reverse-PSD Symmetry for Integer `q` (`M̃_{Φ_q}(D) ⪰ 0 ↔ M̃_{Φ_q}(Dᵀ) ⪰ 0`):** -/
theorem normUsqShift_psd_iff_revAdj {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] :
    (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShift q D w t) ↔
      (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShift q (revAdj D) w t) :=
  normUsqShiftR_psd_iff_revAdj (q : ℝ) D

/-- **THE MAXIMAL PURE-PSD CRITICAL OBSTRUCTION (`PurePSDCriticalObstruction q m`):**
    A prime, strongly connected, **maximally `q`-free** digraph `adj` on `Fin m` (`3 ≤ q < m`)
    at its exact real critical threshold `q₀ ∈ [2, q)`, carrying:
    - full fractional hereditary induction `hIH_frac` on all `2 ≤ k < m`,
    - strictly positive primal/dual weights `w, r > 0` (`∑ w = 1`, `∑ r = t > 0`),
    - exact coupled zero-defect balance `q₀ A w + r = t 1` and `q₀ Aᵀ r + w = 1`,
    - **global pure PSD** on BOTH `D` and `Dᵀ` (`0 ≤ Φ_{q₀}(D, z, s)` and `0 ≤ Φ_{q₀}(Dᵀ, z, s)`
      for ALL signed `z ∈ ℝ^m` and ALL `s ∈ ℝ`, with ZERO SPN matrix `N` and ZERO `μ` defect!).
    Refuting `PurePSDCriticalObstruction q m` for all `q, m` proves literal `CH.CaccettaHaggkvistConjecture`. -/
structure PurePSDCriticalObstruction (q m : ℕ) where
  hq : 3 ≤ q
  hm : q < m
  adj : Fin m → Fin m → Prop
  decAdj : DecidableRel adj
  hfree : IsQFree adj q
  hmax : ∀ u v : Fin m, u ≠ v → ¬ adj u v →
    ¬ IsQFree (fun a b => adj a b ∨ (a = u ∧ b = v)) q
  hIH_frac : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos q k
  q₀ : ℝ
  hq₀_ge : (2 : ℝ) ≤ q₀
  hq₀_lt : q₀ < (q : ℝ)
  w : Fin m → ℝ
  hw_pos : ∀ u : Fin m, 0 < w u
  hw_sum : ∑ u : Fin m, w u = 1
  t : ℝ
  ht_pos : 0 < t
  r : Fin m → ℝ
  hr_def : ∀ u : Fin m, r u = t - q₀ * matVec (adjMat adj) w u
  hr_pos : ∀ u : Fin m, 0 < r u
  hr_sum : ∑ u : Fin m, r u = t
  hKKT : ∀ v : Fin m, q₀ * (∑ u : Fin m, adjMat adj u v * r u) + w v = 1
  hPSD : ∀ (z : Fin m → ℝ) (s : ℝ), 0 ≤ normUsqShiftR q₀ adj z s
  hPSD_rev : ∀ (z : Fin m → ℝ) (s : ℝ), 0 ≤ normUsqShiftR q₀ (revAdj adj) z s
  hzero : normUsqShiftR q₀ adj w t = 0
  hzero_rev : normUsqShiftR q₀ (revAdj adj) r 1 = 0

/-- **Exact Contraction Inverse on `ℝ^{m+1}` at a Pure-PSD Critical Obstruction:**
    `C_{q₀}(D)` is bijective with Euclidean-contraction inverse `U = C_{q₀}(D)⁻¹`. -/
theorem PurePSDCriticalObstruction.exists_liftContraction_leftInv {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    ∃ U : Option (Fin m) → Option (Fin m) → ℝ,
      (∀ y : Option (Fin m) → ℝ,
        (∑ o : Option (Fin m), (∑ p : Option (Fin m), U o p * y p) ^ 2) ≤
          ∑ p : Option (Fin m), (y p) ^ 2) ∧
      (∀ o p : Option (Fin m),
        (∑ a : Option (Fin m), U o a * liftMatR P.q₀ P.adj a p) = if o = p then 1 else 0) := by
  let _ := P.decAdj
  obtain ⟨U, hU, hUC, _⟩ := exists_liftR_contraction_inv P.q₀ P.adj P.hPSD
  exact ⟨U, hU, hUC⟩

/-- **Maximal `3`-Free Mutual Distance-2 Non-Edge Property:**
    In any `PurePSDCriticalObstruction 3 m`, every non-edge `{u, v}` (`u ≠ v`, `¬ adj u v`,
    `¬ adj v u`) has BOTH a directed 2-path `u → z₁ → v` AND a directed 2-path `v → z₂ → u`. -/
theorem PurePSDCriticalObstruction.nonedge_mutual_dist2_at_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) {u v : Fin m}
    (huv : u ≠ v) (h1 : ¬ P.adj u v) (h2 : ¬ P.adj v u) :
    (∃ z₁ : Fin m, P.adj u z₁ ∧ P.adj z₁ v) ∧ (∃ z₂ : Fin m, P.adj v z₂ ∧ P.adj z₂ u) := by
  have hwalk : ∀ a b : Fin m, a ≠ b → ¬ P.adj a b → ¬ P.adj b a →
      ∃ z : Fin m, P.adj b z ∧ P.adj z a := by
    intro a b hab hna hnb
    have hnotfree := P.hmax a b hab hna
    unfold IsQFree at hnotfree
    push Not at hnotfree
    obtain ⟨k, hk1, hk3, x, hx⟩ := hnotfree
    have hcase : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcase with rfl | rfl | rfl
    · obtain ⟨y, hxy, hyx⟩ := hx
      subst hyx
      rcases hxy with h | ⟨rfl, h⟩
      · exact (P.hfree 1 (by decide) (by decide) y ⟨y, h, rfl⟩).elim
      · exact (hab h).elim
    · obtain ⟨y, hxy, z, hyz, hzx⟩ := hx
      subst hzx
      rcases hxy with h1' | ⟨rfl, rfl⟩
      · rcases hyz with h2' | ⟨rfl, rfl⟩
        · exact (P.hfree 2 (by decide) (by decide) z ⟨y, h1', z, h2', rfl⟩).elim
        · exact (hnb h1').elim
      · rcases hyz with h2' | ⟨hEq, _⟩
        · exact (hnb h2').elim
        · exact (hab hEq.symm).elim
    · obtain ⟨y, hxy, z, hyz, w, hzw, hwx⟩ := hx
      subst hwx
      rcases hxy with h1' | ⟨rfl, rfl⟩
      · rcases hyz with h2' | ⟨rfl, rfl⟩
        · rcases hzw with h3' | ⟨rfl, rfl⟩
          · exact (P.hfree 3 (by decide) (by decide) w ⟨y, h1', z, h2', w, h3', rfl⟩).elim
          · exact ⟨y, h1', h2'⟩
        · rcases hzw with h3' | ⟨hEq, _⟩
          · exact ⟨w, h3', h1'⟩
          · exact (hab hEq.symm).elim
      · rcases hyz with h2' | ⟨hEq, _⟩
        · rcases hzw with h3' | ⟨rfl, _⟩
          · exact ⟨z, h2', h3'⟩
          · exact (hnb h2').elim
        · exact (hab hEq.symm).elim
  exact ⟨hwalk v u huv.symm h2 h1, hwalk u v huv h1 h2⟩

-- Helper lemmas for `literal_CH_of_no_purePSDCriticalObstruction`

private lemma mSubMatFormR_corner_lower_bound {m : ℕ} (hm3 : 3 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (hno_full_in : ∀ v : Fin m, (inN adj v).card ≤ m - 2)
    (A : Fin m → Fin m → ℝ) (hA : A ∈ matBox adj)
    (lam : ℝ) (_hlam_nn : 0 ≤ lam)
    (x : Fin m → ℝ) (hx : x ∈ simplex m) (v : Fin m) :
    2 * (1 - x v) * (1 - (lam ^ 2 + 1) * (1 - x v)) ≤ mSubMatFormR A lam x := by
  set η : ℝ := 1 - x v
  have hxv_le1 : x v ≤ 1 := by
    rw [← hx.2]; exact Finset.single_le_sum (fun u _ => hx.1 u) (Finset.mem_univ v)
  have hη_nn : 0 ≤ η := by dsimp only [η]; linarith
  have hη_le1 : η ≤ 1 := by dsimp only [η]; linarith [hx.1 v]
  -- Bound `1 - ∑ x^2 ≥ 2 η (1 - η)`
  have h1mS2 : 2 * η * (1 - η) ≤ (∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2 := by
    rw [hx.2, one_pow]
    have hrest_sum : ∑ u ∈ Finset.univ.erase v, x u = η := by
      have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
      dsimp only [η]; linarith [hx.2]
    have hrest_sq : ∑ u ∈ Finset.univ.erase v, (x u) ^ 2 ≤ η ^ 2 := by
      rw [← hrest_sum, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [sq, Finset.mul_sum]
      exact Finset.single_le_sum (fun z _ => mul_nonneg (hx.1 u) (hx.1 z)) hu
    have hsp2 := Finset.add_sum_erase Finset.univ (fun u => (x u) ^ 2) (Finset.mem_univ v)
    have hxv_eq : x v = 1 - η := by dsimp only [η]; ring
    nlinarith [hrest_sq, hsp2, hxv_eq]
  -- Bound `∑ (Ax)_u^2 - (∑ (Ax)_u)^2 / (m - 1) ≥ -2 η^2`
  let K : Finset (Fin m) := inN adj v
  let R : Finset (Fin m) := Finset.univ \ K
  have hK_sub : K ⊆ Finset.univ := Finset.subset_univ K
  have hdisj : Disjoint K R := disjoint_sdiff
  have hunion : K ∪ R = Finset.univ := Finset.union_sdiff_of_subset hK_sub
  have hcard_sum : K.card + R.card = m := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hK_le : K.card ≤ m - 2 := hno_full_in v
  have hR_ge2 : 2 ≤ R.card := by omega
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast (by omega : 0 < R.card)
  have hR1_pos : (0 : ℝ) < (R.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_ge2
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  let b : Fin m → ℝ := matVec A x
  have hb_nn : ∀ u : Fin m, 0 ≤ b u := fun u =>
    Finset.sum_nonneg fun w _ => mul_nonneg (hA u w).1 (hx.1 w)
  have hb_R : ∀ u ∈ R, b u ≤ η := fun u hu => by
    have hnot : ¬ adj u v := fun h => (Finset.mem_sdiff.mp hu).2 (mem_inN.mpr h)
    have hAuv0 : A u v = 0 := by
      have h0 : adjMat adj u v = 0 := by simp [adjMat, hnot]
      exact le_antisymm (by linarith [(hA u v).2]) (hA u v).1
    have hsp := Finset.add_sum_erase Finset.univ (fun w => A u w * x w) (Finset.mem_univ v)
    have hle : ∑ w ∈ Finset.univ.erase v, A u w * x w ≤ ∑ w ∈ Finset.univ.erase v, x w := by
      refine Finset.sum_le_sum fun w _ => ?_
      have h1 : adjMat adj u w ≤ 1 := by unfold adjMat; split_ifs <;> norm_num
      nlinarith [(hA u w).2, hx.1 w]
    have hrest : ∑ w ∈ Finset.univ.erase v, x w = η := by
      have hs := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
      dsimp only [η]; linarith [hx.2]
    dsimp only [b, matVec]; rw [← hsp, hAuv0, zero_mul, zero_add]; linarith
  set S1 : ℝ := ∑ u ∈ K, b u
  set S2 : ℝ := ∑ u ∈ R, b u
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun u _ => hb_nn u
  have hS2_le : S2 ≤ (R.card : ℝ) * η := by
    calc S2 = ∑ u ∈ R, b u := rfl
      _ ≤ ∑ _u ∈ R, η := Finset.sum_le_sum hb_R
      _ = (R.card : ℝ) * η := by simp
  have hsum_b : ∑ u : Fin m, b u = S1 + S2 := by
    rw [← hunion, Finset.sum_union hdisj]
  have hsum_b2 : ∑ u : Fin m, (b u) ^ 2 = (∑ u ∈ K, (b u) ^ 2) + ∑ u ∈ R, (b u) ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
  have hcs_R : S2 ^ 2 / (R.card : ℝ) ≤ ∑ u ∈ R, (b u) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) b
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact (div_le_iff₀ hR_pos).mpr (by linarith)
  have hC1_ge : -(S2 ^ 2 / ((R.card : ℝ) * ((R.card : ℝ) - 1))) ≤
      (∑ u : Fin m, (b u) ^ 2) - (∑ u : Fin m, b u) ^ 2 / ((m : ℝ) - 1) := by
    rw [hsum_b, hsum_b2]
    by_cases hK0 : K.card = 0
    · have hKe : K = ∅ := Finset.card_eq_zero.mp hK0
      have hS1_0 : S1 = 0 := by dsimp only [S1]; rw [hKe]; simp
      have hRm : (R.card : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : R.card = m)
      have hKb2 : (∑ u ∈ K, (b u) ^ 2) = 0 := by rw [hKe]; simp
      rw [hS1_0, hKb2, zero_add, zero_add, ← hRm]
      have hdiff : S2 ^ 2 / (R.card : ℝ) - S2 ^ 2 / ((R.card : ℝ) - 1) =
          -(S2 ^ 2 / ((R.card : ℝ) * ((R.card : ℝ) - 1))) := by
        field_simp [ne_of_gt hR_pos, ne_of_gt hR1_pos]; ring
      linarith
    · have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hK0)
      have hcs_K : S1 ^ 2 / (K.card : ℝ) ≤ ∑ u ∈ K, (b u) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ)) b
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        exact (div_le_iff₀ hK_pos).mpr (by linarith)
      have hm_eq : (m : ℝ) = (K.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hcard_sum.symm
      have halg : S1 ^ 2 / (K.card : ℝ) + S2 ^ 2 / (R.card : ℝ) - (S1 + S2) ^ 2 / ((m : ℝ) - 1) +
          S2 ^ 2 / ((R.card : ℝ) * ((R.card : ℝ) - 1)) =
          (((R.card : ℝ) - 1) * S1 - (K.card : ℝ) * S2) ^ 2 /
            ((K.card : ℝ) * ((m : ℝ) - 1) * ((R.card : ℝ) - 1)) := by
        rw [hm_eq]
        have hden1 : (K.card : ℝ) + (R.card : ℝ) - 1 ≠ 0 := by linarith
        field_simp [ne_of_gt hK_pos, ne_of_gt hR_pos, ne_of_gt hR1_pos, hden1]; ring
      have hsq_nn : 0 ≤ (((R.card : ℝ) - 1) * S1 - (K.card : ℝ) * S2) ^ 2 /
          ((K.card : ℝ) * ((m : ℝ) - 1) * ((R.card : ℝ) - 1)) :=
        div_nonneg (sq_nonneg _) (mul_pos (mul_pos hK_pos hm1_pos) hR1_pos).le
      linarith
  have hS2_bound : S2 ^ 2 / ((R.card : ℝ) * ((R.card : ℝ) - 1)) ≤ 2 * η ^ 2 := by
    have hnum : S2 ^ 2 ≤ ((R.card : ℝ) * η) ^ 2 := by nlinarith
    have hR2 : (R.card : ℝ) ≤ 2 * ((R.card : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_ge2
      linarith
    rw [div_le_iff₀ (mul_pos hR_pos hR1_pos)]
    calc S2 ^ 2 ≤ (R.card : ℝ) * ((R.card : ℝ) * η ^ 2) := by nlinarith
      _ ≤ (R.card : ℝ) * (2 * ((R.card : ℝ) - 1) * η ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR2 (sq_nonneg η)) hR_pos.le
      _ = 2 * η ^ 2 * ((R.card : ℝ) * ((R.card : ℝ) - 1)) := by ring
  have hC1_final : -2 * η ^ 2 ≤ (∑ u : Fin m, (b u) ^ 2) - (∑ u : Fin m, b u) ^ 2 / ((m : ℝ) - 1) := by
    linarith
  unfold mSubMatFormR
  rw [Fintype.card_fin]
  have hmul : lam ^ 2 * (-2 * η ^ 2) ≤
      lam ^ 2 * ((∑ u : Fin m, (b u) ^ 2) - (∑ u : Fin m, b u) ^ 2 / ((m : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hC1_final (sq_nonneg lam)
  dsimp only [b] at hmul
  nlinarith

private lemma purePSD_critical_extract {q m₀ : ℕ} (hq3 : 3 ≤ q) (hmq : q < m₀)
    (adj : Fin m₀ → Fin m₀ → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m₀ → MSubFracCopos q k)
    (q₀ : ℝ) (hq₀_ge : (2 : ℝ) ≤ q₀) (hq₀_lt : q₀ < (q : ℝ))
    (A_star : Fin m₀ → Fin m₀ → ℝ) (hA_star : A_star ∈ matBox adj)
    (w_star : Fin m₀ → ℝ) (hw_simp : w_star ∈ simplex m₀)
    (hw_lt1 : ∀ u : Fin m₀, w_star u < 1)
    (hw_1mS2 : 0 < 1 - ∑ u : Fin m₀, (w_star u) ^ 2)
    (hzero_star : mSubMatFormR A_star q₀ w_star = 0)
    (hmin_all : ∀ A ∈ matBox adj, ∀ x ∈ simplex m₀,
      mSubMatFormR A_star q₀ w_star ≤ mSubMatFormR A q₀ x) :
    let t_star : ℝ := q₀ / ((m₀ : ℝ) - 1) * ∑ u : Fin m₀, matVec (adjMat adj) w_star u
    let r_star : Fin m₀ → ℝ := fun u => t_star - q₀ * matVec (adjMat adj) w_star u
    (∀ u : Fin m₀, 0 < w_star u) ∧
    0 < t_star ∧
    (∀ u : Fin m₀, 0 < r_star u) ∧
    (∑ u : Fin m₀, r_star u = t_star) ∧
    (∀ v : Fin m₀, q₀ * (∑ u : Fin m₀, adjMat adj u v * r_star u) + w_star v = 1) ∧
    (∀ z : Fin m₀ → ℝ, 0 ≤ mSubMatFormR (adjMat adj) q₀ z) ∧
    mSubMatFormR (adjMat adj) q₀ w_star = 0 := by
  have hm3 : 3 ≤ m₀ := by omega
  have hm2₀ : 2 ≤ m₀ := by omega
  have hm1_pos : (0 : ℝ) < (m₀ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm3
    linarith
  have hm1_ne : (m₀ : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  have hq₀_pos : 0 < q₀ := by linarith
  have hw_star_pos : ∀ u : Fin m₀, 0 < w_star u := by
    intro v; by_contra hle; push Not at hle
    have hwv0 : w_star v = 0 := le_antisymm hle (hw_simp.1 v)
    have hdrop := mSubMatForm_zero_coord_titu (fun a b => q₀ * A_star a b) 1
      (by rw [Fintype.card_fin]; exact hm3) hwv0
    rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one, hzero_star] at hdrop
    let Vsub := {u : Fin m₀ // u ≠ v}
    let Asub : Vsub → Vsub → ℝ := fun a b => A_star a.1 b.1
    let wsub : Vsub → ℝ := fun a => w_star a.1
    have hcard_sub : Fintype.card Vsub = m₀ - 1 := by simp [Vsub]
    have hwsub_sum : ∑ a : Vsub, wsub a = 1 := by
      have hsp := Finset.add_sum_erase Finset.univ w_star (Finset.mem_univ v)
      rw [hwv0, zero_add] at hsp
      have hsub : ∑ a : Vsub, wsub a = ∑ u ∈ Finset.univ.erase v, w_star u :=
        Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsub, hsp, hw_simp.2]
    have hwsub_sq : ∑ a : Vsub, (wsub a) ^ 2 = ∑ u : Fin m₀, (w_star u) ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun u => (w_star u) ^ 2) (Finset.mem_univ v)
      have h0 : (w_star v) ^ 2 = 0 := by rw [hwv0]; ring
      have hsub : ∑ a : Vsub, (wsub a) ^ 2 = ∑ u ∈ Finset.univ.erase v, (w_star u) ^ 2 :=
        Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsub]; linarith
    have hscale : mSubMatForm Asub q wsub =
        ((q : ℝ) / q₀) ^ 2 * mSubMatFormR Asub q₀ wsub -
        (((q : ℝ) / q₀) ^ 2 - 1) * (1 - ∑ a : Vsub, (wsub a) ^ 2) := by
      unfold mSubMatForm mSubMatFormR
      rw [hwsub_sum, one_pow]
      field_simp [ne_of_gt hq₀_pos]; ring
    have hq_ratio : 1 < ((q : ℝ) / q₀) ^ 2 := by
      have h1 : 1 < (q : ℝ) / q₀ := (one_lt_div hq₀_pos).mpr hq₀_lt
      nlinarith
    have hneg_sub : mSubMatForm Asub q wsub < 0 := by
      rw [hscale, hwsub_sq]
      nlinarith [sq_nonneg ((q : ℝ) / q₀)]
    have hnn := mSubFracCopos_transport (hIH (m₀ - 1) (by omega) (by omega)) hcard_sub
      (fun a b : Vsub => adj a.1 b.1) (isQFree_subtype hfree _) Asub
      (fun a b => by simpa [adjMat] using hA_star a.1 b.1) wsub
      (fun a => hw_simp.1 a.1) hwsub_sum
    linarith
  let Aq₀ : Fin m₀ → Fin m₀ → ℝ := fun u v => q₀ * A_star u v
  have hmv_Aq₀ : ∀ (z : Fin m₀ → ℝ) (u : Fin m₀), matVec Aq₀ z u = q₀ * matVec A_star z u := fun z u => by
    unfold matVec Aq₀; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  obtain ⟨hc_val₀, hPSD₀⟩ := mSubMatForm_interior_kkt_psd hm2₀ Aq₀ w_star hw_simp hw_star_pos
    (fun x' hx' => by
      rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one]
      exact hmin_all A_star hA_star x' hx')
  set t_star : ℝ := q₀ / ((m₀ : ℝ) - 1) * ∑ u : Fin m₀, matVec A_star w_star u
  let r_star : Fin m₀ → ℝ := fun u => t_star - q₀ * matVec A_star w_star u
  have hG_eq_one : ((1 : ℕ) : ℝ) / ((m₀ : ℝ) - 1) * ∑ u : Fin m₀, matVec Aq₀ w_star u = t_star := by
    simp_rw [hmv_Aq₀, ← Finset.mul_sum, Nat.cast_one]
    dsimp only [t_star]; ring
  have hKKT_star : ∀ v : Fin m₀, q₀ * (∑ u : Fin m₀, A_star u v * r_star u) + w_star v = 1 := by
    intro v
    have hv := hc_val₀ v
    rw [← mSubMatFormR_eq_mSubMatForm_one, hzero_star, sub_zero] at hv
    simp_rw [hG_eq_one, hmv_Aq₀, Nat.cast_one, one_mul] at hv
    have hsum_eq : (∑ u : Fin m₀, Aq₀ u v * (t_star - q₀ * matVec A_star w_star u)) =
        q₀ * (∑ u : Fin m₀, A_star u v * r_star u) := by
      dsimp only [Aq₀, r_star]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsum_eq] at hv; exact hv
  have hPSD_star : ∀ z : Fin m₀ → ℝ, 0 ≤ mSubMatFormR A_star q₀ z := fun z => by
    have hz := hPSD₀ z
    rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one, hzero_star,
      zero_mul, sub_zero] at hz
    exact hz
  have hr_sum_star : ∑ u : Fin m₀, r_star u = t_star := by
    simp_rw [r_star, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hqY : q₀ * ∑ u : Fin m₀, matVec A_star w_star u = ((m₀ : ℝ) - 1) * t_star := by
      dsimp only [t_star]; field_simp [hm1_ne]
    linarith
  have ht_star_pos : 0 < t_star := by
    have hY_nn : 0 ≤ ∑ u : Fin m₀, matVec A_star w_star u :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hA_star u v).1 (hw_star_pos v).le
    have hY_pos : 0 < ∑ u : Fin m₀, matVec A_star w_star u := by
      by_contra hle; push Not at hle
      have hY0 : ∑ u : Fin m₀, matVec A_star w_star u = 0 := le_antisymm hle hY_nn
      have hy0 : ∀ u : Fin m₀, matVec A_star w_star u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
          Finset.sum_nonneg fun j _ => mul_nonneg (hA_star w j).1 (hw_star_pos j).le)).mp hY0 u (Finset.mem_univ u)
      have h0_eq : mSubMatFormR A_star q₀ w_star = 1 - ∑ u : Fin m₀, (w_star u) ^ 2 := by
        unfold mSubMatFormR; simp_rw [hy0]; simp [hw_simp.2]
      linarith
    exact mul_pos (div_pos hq₀_pos hm1_pos) hY_pos
  have hr_nn : ∀ v : Fin m₀, 0 ≤ r_star v := by
    intro v
    set yv : ℝ := matVec A_star w_star v
    have hyv_nn : 0 ≤ yv := Finset.sum_nonneg fun w _ => mul_nonneg (hA_star v w).1 (hw_star_pos w).le
    rcases eq_or_lt_of_le hyv_nn with hyv0 | hyv_pos
    · change 0 ≤ t_star - q₀ * yv; rw [← hyv0]; linarith
    · by_contra hrv_neg; push Not at hrv_neg
      let ε : ℝ := min 1 ((-r_star v) / (q₀ * yv))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (mul_pos hq₀_pos hyv_pos))
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hε_le2 : ε * (q₀ * yv) ≤ -r_star v :=
        (le_div_iff₀ (mul_pos hq₀_pos hyv_pos)).mp (min_le_right _ _)
      let A' : Fin m₀ → Fin m₀ → ℝ := fun u w => if u = v then (1 - ε) * A_star u w else A_star u w
      have hA' : A' ∈ matBox adj := fun u w => by
        dsimp only [A']; split_ifs
        · exact ⟨mul_nonneg (by linarith) (hA_star u w).1, by nlinarith [(hA_star u w).1, (hA_star u w).2]⟩
        · exact hA_star u w
      have hdiff := mSubMatForm_single_row_shift hm2₀ Aq₀ (fun u w => q₀ * A' u w) 1 w_star v
        (-(ε * (q₀ * yv))) t_star (r_star v) hG_eq_one.symm
        (by dsimp only [r_star]; rw [hmv_Aq₀, Nat.cast_one, one_mul])
        (fun u hu => by
          rw [hmv_Aq₀]; unfold matVec A'
          simp_rw [ite_eq_right hu]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring)
        (by
          rw [hmv_Aq₀]; unfold matVec A'
          simp only [↓reduceIte]
          have h1 : (∑ w : Fin m₀, q₀ * ((1 - ε) * A_star v w) * w_star w) =
              q₀ * (1 - ε) * yv := by
            dsimp only [yv, matVec]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
          rw [h1]; dsimp only [yv, matVec]; ring)
      rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one] at hdiff
      have hge0 : 0 ≤ mSubMatFormR A' q₀ w_star - mSubMatFormR A_star q₀ w_star :=
        sub_nonneg.mpr (hmin_all A' hA' w_star hw_simp)
      have hfrac_le1 : ((m₀ : ℝ) - 2) / ((m₀ : ℝ) - 1) ≤ 1 := by rw [div_le_one hm1_pos]; linarith
      have hterm2 : ((1 : ℕ) : ℝ) ^ 2 * (-(ε * (q₀ * yv))) ^ 2 * (((m₀ : ℝ) - 2) / ((m₀ : ℝ) - 1)) ≤
          (ε * (q₀ * yv)) ^ 2 := by
        rw [Nat.cast_one, one_pow, one_mul, neg_sq]; nlinarith only [hfrac_le1, sq_nonneg (ε * (q₀ * yv))]
      rw [Nat.cast_one, mul_one] at hdiff
      have hpos_step : 0 < ε * (q₀ * yv) := mul_pos hε_pos (mul_pos hq₀_pos hyv_pos)
      nlinarith only [hdiff, hge0, hterm2, hε_le2, hpos_step]
  have hr_pos : ∀ v : Fin m₀, 0 < r_star v := by
    intro v; by_contra hle; push Not at hle
    have hrv0 : r_star v = 0 := le_antisymm hle (hr_nn v)
    have hdual := mSubMatForm_transpose_dual hm2₀ Aq₀ 1 w_star r_star t_star 0 hw_simp.2
      hG_eq_one.symm (ne_of_gt ht_star_pos)
      (fun u => by dsimp only [r_star]; rw [hmv_Aq₀, Nat.cast_one, one_mul])
      (fun u => by
        have hu := hKKT_star u; rw [Nat.cast_one, one_mul, sub_zero]
        have : ∑ a : Fin m₀, Aq₀ a u * r_star a = q₀ * ∑ a : Fin m₀, A_star a u * r_star a := by
          dsimp only [Aq₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [this]; exact hu)
      (by rw [← mSubMatFormR_eq_mSubMatForm_one, hzero_star])
    rw [zero_mul] at hdual
    have hdual_zero : mSubMatFormR (fun u w => A_star w u) q₀ (fun u => r_star u / t_star) = 0 := by
      have hfac_ne : t_star ^ 2 * ((m₀ : ℝ) - 1) ≠ 0 := ne_of_gt (mul_pos (sq_pos_of_pos ht_star_pos) hm1_pos)
      have heq : mSubMatForm (fun u w => Aq₀ w u) 1 (fun u => r_star u / t_star) = 0 :=
        (mul_eq_zero.mp hdual).resolve_left hfac_ne
      rwa [← mSubMatFormR_eq_mSubMatForm_one] at heq
    have hr_1mS2_pos : 0 < 1 - ∑ u : Fin m₀, (r_star u / t_star) ^ 2 := by
      have hr_simp : (fun u => r_star u / t_star) ∈ simplex m₀ :=
        ⟨fun u => div_nonneg (hr_nn u) ht_star_pos.le, by
          rw [← Finset.sum_div, hr_sum_star, div_self (ne_of_gt ht_star_pos)]⟩
      have hnn := sum_sq_le_sq_sum_of_nonneg (fun u => r_star u / t_star) hr_simp.1
      rw [hr_simp.2, one_pow] at hnn
      by_contra hle1; push Not at hle1
      have heq1 : ∑ u : Fin m₀, (r_star u / t_star) ^ 2 = 1 := le_antisymm hnn (by linarith)
      have hmax_r : ∃ u₀ : Fin m₀, r_star u₀ / t_star = 1 := by
        by_contra hlt_all; push Not at hlt_all
        have hlt1 : ∀ u : Fin m₀, r_star u / t_star < 1 := fun u =>
          lt_of_le_of_ne (by rw [← hr_simp.2]; exact Finset.single_le_sum (fun z _ => hr_simp.1 z) (Finset.mem_univ u))
            (hlt_all u)
        obtain ⟨u₁, _, hu₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hr_simp.2]; norm_num)
        have hu₁_pos : 0 < r_star u₁ / t_star := lt_of_le_of_ne (hr_simp.1 u₁) (Ne.symm hu₁)
        have hsum_lt : ∑ u : Fin m₀, (r_star u / t_star) ^ 2 < ∑ u : Fin m₀, r_star u / t_star :=
          Finset.sum_lt_sum (fun u _ => by nlinarith [hr_simp.1 u, hlt1 u])
            ⟨u₁, Finset.mem_univ u₁, by nlinarith [hu₁_pos, hlt1 u₁]⟩
        rw [hr_simp.2] at hsum_lt; linarith
      obtain ⟨u₀, hu₀⟩ := hmax_r
      have hother0 : ∀ u : Fin m₀, u ≠ u₀ → r_star u = 0 := fun u hu => by
        have hsp := Finset.add_sum_erase Finset.univ (fun z => r_star z / t_star) (Finset.mem_univ u₀)
        rw [hu₀, hr_simp.2] at hsp
        have hsum0 : ∑ z ∈ Finset.univ.erase u₀, r_star z / t_star = 0 := by linarith
        have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hr_simp.1 z)).mp hsum0 u
          (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
        exact (div_eq_zero_iff.mp hz0).resolve_right (ne_of_gt ht_star_pos)
      have hloop0 : A_star u₀ u₀ = 0 := by
        have hnl : ¬ adj u₀ u₀ := fun h => hfree 1 (by omega) (by omega) u₀ ⟨u₀, h, rfl⟩
        have h0 : adjMat adj u₀ u₀ = 0 := by simp [adjMat, hnl]
        exact le_antisymm (by linarith [(hA_star u₀ u₀).2]) (hA_star u₀ u₀).1
      have hsum_A : ∑ u : Fin m₀, A_star u u₀ * r_star u = 0 :=
        Finset.sum_eq_zero fun u _ => by
          by_cases hu : u = u₀
          · subst hu; rw [hloop0, zero_mul]
          · rw [hother0 u hu, mul_zero]
      have hwu₀ := hKKT_star u₀
      rw [hsum_A, mul_zero, zero_add] at hwu₀
      linarith [hw_lt1 u₀]
    have hdrop := mSubMatForm_zero_coord_titu (fun a b => q₀ * A_star b a) 1
      (by rw [Fintype.card_fin]; exact hm3) (x := fun u => r_star u / t_star) (v := v) (by simp [hrv0])
    rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one, hdual_zero] at hdrop
    let Vsub := {u : Fin m₀ // u ≠ v}
    let Bsub : Vsub → Vsub → ℝ := fun a b => A_star b.1 a.1
    let rsub : Vsub → ℝ := fun a => r_star a.1 / t_star
    have hcard_sub : Fintype.card Vsub = m₀ - 1 := by simp [Vsub]
    have hrsub_sum : ∑ a : Vsub, rsub a = 1 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun u => r_star u / t_star) (Finset.mem_univ v)
      rw [hrv0, zero_div, zero_add] at hsp
      have hsub : ∑ a : Vsub, rsub a = ∑ u ∈ Finset.univ.erase v, r_star u / t_star :=
        Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsub, hsp, ← Finset.sum_div, hr_sum_star, div_self (ne_of_gt ht_star_pos)]
    have hrsub_sq : ∑ a : Vsub, (rsub a) ^ 2 = ∑ u : Fin m₀, (r_star u / t_star) ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun u => (r_star u / t_star) ^ 2) (Finset.mem_univ v)
      have h0 : (r_star v / t_star) ^ 2 = 0 := by rw [hrv0, zero_div]; ring
      have hsub : ∑ a : Vsub, (rsub a) ^ 2 = ∑ u ∈ Finset.univ.erase v, (r_star u / t_star) ^ 2 :=
        Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsub]; linarith
    have hscale : mSubMatForm Bsub q rsub =
        ((q : ℝ) / q₀) ^ 2 * mSubMatFormR Bsub q₀ rsub -
        (((q : ℝ) / q₀) ^ 2 - 1) * (1 - ∑ a : Vsub, (rsub a) ^ 2) := by
      unfold mSubMatForm mSubMatFormR
      rw [hrsub_sum, one_pow]
      field_simp [ne_of_gt hq₀_pos]; ring
    have hq_ratio : 1 < ((q : ℝ) / q₀) ^ 2 := by
      have h1 : 1 < (q : ℝ) / q₀ := (one_lt_div hq₀_pos).mpr hq₀_lt
      nlinarith
    have hneg_sub : mSubMatForm Bsub q rsub < 0 := by
      rw [hscale, hrsub_sq]; nlinarith [sq_nonneg ((q : ℝ) / q₀)]
    have hnn := mSubFracCopos_transport (hIH (m₀ - 1) (by omega) (by omega)) hcard_sub
      (fun a b : Vsub => revAdj adj a.1 b.1) (isQFree_subtype (isQFree_revAdj hfree) _) Bsub
      (fun a b => by
        have h := hA_star b.1 a.1
        dsimp [adjMat, revAdj] at h ⊢
        by_cases hab : adj b.1 a.1 <;> simp [hab] at h ⊢ <;> exact h)
      rsub (fun a => div_nonneg (hr_nn a.1) ht_star_pos.le) hrsub_sum
    linarith
  have hA_eq : A_star = adjMat adj := by
    funext u v
    by_cases huv : adj u v
    · have h1 : adjMat adj u v = 1 := by simp [adjMat, huv]
      rw [h1]; by_contra hne1
      have hlt1 : A_star u v < 1 := lt_of_le_of_ne (by linarith [(hA_star u v).2]) hne1
      let δ : ℝ := min (1 - A_star u v) (r_star u / (q₀ * w_star v))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (hr_pos u) (mul_pos hq₀_pos (hw_star_pos v)))
      have hδ_le1 : δ ≤ 1 - A_star u v := min_le_left _ _
      have hδ_le2 : δ * (q₀ * w_star v) ≤ r_star u :=
        (le_div_iff₀ (mul_pos hq₀_pos (hw_star_pos v))).mp (min_le_right _ _)
      let A' : Fin m₀ → Fin m₀ → ℝ := fun i j => if i = u ∧ j = v then A_star i j + δ else A_star i j
      have hA' : A' ∈ matBox adj := fun i j => by
        dsimp only [A']; split_ifs with hij
        · rcases hij with ⟨rfl, rfl⟩
          exact ⟨by linarith [(hA_star i j).1], by rw [h1]; linarith⟩
        · exact hA_star i j
      have hdiff := mSubMatForm_single_row_shift hm2₀ Aq₀ (fun i j => q₀ * A' i j) 1 w_star u
        (q₀ * (δ * w_star v)) t_star (r_star u) hG_eq_one.symm
        (by dsimp only [r_star]; rw [hmv_Aq₀, Nat.cast_one, one_mul])
        (fun i hi => by
          rw [hmv_Aq₀]; unfold matVec A'
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp [hi]; ring)
        (by
          rw [hmv_Aq₀]; unfold matVec
          calc ∑ j : Fin m₀, q₀ * A' u j * w_star j
              = ∑ j : Fin m₀, (q₀ * (A_star u j * w_star j) + if j = v then q₀ * (δ * w_star v) else 0) :=
                Finset.sum_congr rfl fun j _ => by
                  by_cases hj : j = v
                  · subst hj; simp only [A', and_self, ↓reduceIte]; ring
                  · simp only [A', hj, and_false, ↓reduceIte, add_zero]; ring
            _ = q₀ * (∑ j : Fin m₀, A_star u j * w_star j) + q₀ * (δ * w_star v) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp)
      rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one] at hdiff
      have hge0 : 0 ≤ mSubMatFormR A' q₀ w_star - mSubMatFormR A_star q₀ w_star :=
        sub_nonneg.mpr (hmin_all A' hA' w_star hw_simp)
      have hfrac_le1 : ((m₀ : ℝ) - 2) / ((m₀ : ℝ) - 1) ≤ 1 := by rw [div_le_one hm1_pos]; linarith
      have hterm2 : ((1 : ℕ) : ℝ) ^ 2 * (q₀ * (δ * w_star v)) ^ 2 * (((m₀ : ℝ) - 2) / ((m₀ : ℝ) - 1)) ≤
          (δ * (q₀ * w_star v)) ^ 2 := by
        have hsq : ((1 : ℕ) : ℝ) ^ 2 * (q₀ * (δ * w_star v)) ^ 2 = (δ * (q₀ * w_star v)) ^ 2 := by
          rw [Nat.cast_one]; ring
        rw [hsq]; nlinarith only [hfrac_le1, sq_nonneg (δ * (q₀ * w_star v))]
      rw [Nat.cast_one, mul_one] at hdiff
      have hpos_step : 0 < δ * (q₀ * w_star v) := mul_pos hδ_pos (mul_pos hq₀_pos (hw_star_pos v))
      nlinarith only [hdiff, hge0, hterm2, hδ_le2, hpos_step]
    · have h0 : adjMat adj u v = 0 := by simp [adjMat, huv]
      rw [h0]; exact le_antisymm (by linarith [(hA_star u v).2]) (hA_star u v).1
  dsimp only [r_star, t_star] at hKKT_star hr_sum_star ht_star_pos hr_pos
  rw [hA_eq] at hzero_star hKKT_star hPSD_star hr_sum_star ht_star_pos hr_pos
  exact ⟨hw_star_pos, ht_star_pos, hr_pos, hr_sum_star, hKKT_star, hPSD_star, hzero_star⟩

/-- **MASTER DIRECT CAPSTONE THEOREM (Maximal Pure-PSD Critical Reduction of Literal `CH`):**
    Refuting `PurePSDCriticalObstruction q m` for all `q, m` proves literal
    `CH.CaccettaHaggkvistConjecture` for ALL `q ≥ 2` and ALL `r ≥ 1`!
    This eliminates SPN / non-PSD matrices `N`, non-maximal supports, and the negative defect `μ`. -/
theorem literal_CH_of_no_purePSDCriticalObstruction
    (hNoPure : ∀ q m : ℕ, ¬ Nonempty (PurePSDCriticalObstruction q m)) :
    CH.CaccettaHaggkvistConjecture := by
  refine full_ch_of_mSubFracCopos (fun q m hq3 hm2 => ?_)
  by_contra hnot
  classical
  -- Step 1: minimum failing order `m₀` (`q < m₀`) with full hereditary induction `hIH`.
  have hfail_ord : ∃ k : ℕ, 2 ≤ k ∧ ¬ MSubFracCopos q k := ⟨m, hm2, hnot⟩
  let m₀ := Nat.find hfail_ord
  have hm_spec : 2 ≤ m₀ ∧ ¬ MSubFracCopos q m₀ := Nat.find_spec hfail_ord
  have hIH : ∀ k : ℕ, 2 ≤ k → k < m₀ → MSubFracCopos q k := fun k hk2 hkm => by
    by_contra hnot'; exact Nat.find_min hfail_ord hkm ⟨hk2, hnot'⟩
  have hmq : q < m₀ := by
    by_contra hle; push Not at hle
    exact hm_spec.2 (mSubFracCopos_base_le_q hm_spec.1 hle)
  have hm3 : 3 ≤ m₀ := by omega
  have hm2₀ : 2 ≤ m₀ := by omega
  have hm1_pos : (0 : ℝ) < (m₀ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm3
    linarith
  have hm1_ne : (m₀ : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  -- Step 2: among all `q`-free edge sets `E` on `Fin m₀` failing `MSubFracCopos q m₀`, pick max `E.card`.
  let failEdgeSet : Finset (Finset (Fin m₀ × Fin m₀)) :=
    Finset.univ.filter fun E =>
      IsQFree (fun u v => (u, v) ∈ E) q ∧
      ∃ A ∈ matBox (fun u v => (u, v) ∈ E), ∃ x ∈ simplex m₀, mSubMatForm A q x < 0
  have hfail_ne : failEdgeSet.Nonempty := by
    have h := hm_spec.2; dsimp [MSubFracCopos] at h; push Not at h
    obtain ⟨adj₀, _, hfree₀, A₀, hA₀, x₀, hx₀, hneg₀⟩ := h
    let E₀ : Finset (Fin m₀ × Fin m₀) := Finset.univ.filter fun p => adj₀ p.1 p.2
    have hiff : ∀ u v : Fin m₀, ((u, v) ∈ E₀) ↔ adj₀ u v := fun u v => by simp [E₀]
    have hfreeE : IsQFree (fun u v => (u, v) ∈ E₀) q := by
      have heq : (fun u v => (u, v) ∈ E₀) = adj₀ := funext fun u => funext fun v => propext (hiff u v)
      rwa [heq]
    have hA₀' : A₀ ∈ matBox (fun u v => (u, v) ∈ E₀) := fun u v => by
      have heq : adjMat (fun a b => (a, b) ∈ E₀) u v = adjMat adj₀ u v := by
        unfold adjMat; simp [hiff u v]
      rw [heq]; exact hA₀ u v
    exact ⟨E₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfreeE, A₀, hA₀', x₀, hx₀, hneg₀⟩⟩
  obtain ⟨E, hE_mem, hE_max⟩ := Finset.exists_max_image failEdgeSet Finset.card hfail_ne
  let adj : Fin m₀ → Fin m₀ → Prop := fun u v => (u, v) ∈ E
  have hfree : IsQFree adj q := (Finset.mem_filter.mp hE_mem).2.1
  have hfail_adj : ∃ A ∈ matBox adj, ∃ x ∈ simplex m₀, mSubMatForm A q x < 0 :=
    (Finset.mem_filter.mp hE_mem).2.2
  have hmax : ∀ u v : Fin m₀, u ≠ v → ¬ adj u v →
      ¬ IsQFree (fun a b => adj a b ∨ (a = u ∧ b = v)) q := by
    intro u v _ hnuv hfree_add
    let E' : Finset (Fin m₀ × Fin m₀) := insert (u, v) E
    have hiff' : ∀ a b : Fin m₀, ((a, b) ∈ E') ↔ (adj a b ∨ (a = u ∧ b = v)) := fun a b => by
      simp [E', adj, Prod.mk.injEq, or_comm]
    have hfreeE' : IsQFree (fun a b => (a, b) ∈ E') q := by
      have heq : (fun a b => (a, b) ∈ E') = (fun a b => adj a b ∨ (a = u ∧ b = v)) :=
        funext fun a => funext fun b => propext (hiff' a b)
      rwa [heq]
    obtain ⟨A₀, hA₀, x₀, hx₀, hneg₀⟩ := hfail_adj
    have hA₀' : A₀ ∈ matBox (fun a b => (a, b) ∈ E') := fun a b => by
      refine ⟨(hA₀ a b).1, (hA₀ a b).2.trans ?_⟩
      unfold adjMat
      by_cases hab : adj a b
      · have hmem' : (a, b) ∈ E' := (hiff' a b).mpr (Or.inl hab)
        simp [hab, hmem']
      · simp only [hab, ↓reduceIte]; split_ifs <;> norm_num
    have hE'_mem : E' ∈ failEdgeSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfreeE', A₀, hA₀', x₀, hx₀, hneg₀⟩
    have hle := hE_max E' hE'_mem
    have hcard_lt : E.card < E'.card := by
      dsimp only [E']; rw [Finset.card_insert_of_notMem hnuv]; omega
    omega
  -- Step 3: every vertex has `d⁻(v) ≤ m₀ - 2` (from `DirectCHObstruction.exists_short_walk` on `adj`/`revAdj`).
  have hno_full_in : ∀ v : Fin m₀, (inN adj v).card ≤ m₀ - 2 := by
    obtain ⟨x₁, hx₁, hx₁_pos, hmin₁, hneg₁, hg₁_pos, hKKT₁, hPSD₁⟩ :=
      extract_fractional_minimizer hq3 hmq hIH adj hfree hfail_adj
    have hhas_out : ∀ v : Fin m₀, ∃ w : Fin m₀, adj v w := fun v => by
      by_contra hno; push Not at hno
      have h0 : matVec (adjMat adj) x₁ v = 0 := by
        rw [matVec_adjMat_eq_outN]; exact Finset.sum_eq_zero fun w hw => (hno w (mem_outN.mp hw)).elim
      have hnn := mSubMatForm_nonneg_of_zero_row (adjMat adj) q (by rw [Fintype.card_fin]; exact hm2₀) v
        (fun w => by simp [adjMat, hno w]) hx₁.1
      linarith
    intro v
    obtain ⟨w, hvw⟩ := hhas_out v
    have hvw_ne : v ≠ w := fun h => hfree 1 (by omega) (by omega) v ⟨v, h ▸ hvw, rfl⟩
    have hnot_vv : ¬ adj v v := fun h => hfree 1 (by omega) (by omega) v ⟨v, h, rfl⟩
    have hnot_wv : ¬ adj w v := fun h => hfree 2 (by omega) (by omega) v ⟨w, hvw, v, h, rfl⟩
    have hsub : inN adj v ⊆ (Finset.univ.erase v).erase w := fun z hz => by
      have hzv : adj z v := mem_inN.mp hz
      refine Finset.mem_erase.mpr ⟨fun hzw => hnot_wv (hzw ▸ hzv),
        Finset.mem_erase.mpr ⟨fun hzv' => hnot_vv (hzv' ▸ hzv), Finset.mem_univ z⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_univ w⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
    omega
  -- Step 4: critical real threshold `q₀ = sSup S ∈ [2, q)` on `matBox adj × simplex m₀`.
  let S : Set ℝ :=
    {lam : ℝ | (2 : ℝ) ≤ lam ∧ lam ≤ (q : ℝ) ∧
      ∀ A ∈ matBox adj, ∀ x ∈ simplex m₀, 0 ≤ mSubMatFormR A lam x}
  have h2_mem : (2 : ℝ) ∈ S := by
    refine ⟨le_rfl, by exact_mod_cast (by omega : 2 ≤ q), fun A hA x hx => ?_⟩
    have hfree2 : IsQFree adj 2 := fun k hk1 hk2 => hfree k hk1 (by omega)
    have hne : Nonempty (Fin m₀) := ⟨⟨0, by omega⟩⟩
    let t0 : ℝ := 2 * (∑ u : Fin m₀, matVec A x u) / ((m₀ : ℝ) - 1)
    have hnn := normUsqShiftMat_q2_nonneg_of_matBox adj hfree2 A hA x hx.1 t0
    rw [normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2₀)] at hnn
    have hzero_sq : (t0 - 2 * (∑ u : Fin m₀, matVec A x u) / ((Fintype.card (Fin m₀) : ℝ) - 1)) ^ 2 = 0 := by
      dsimp only [t0]; rw [Fintype.card_fin, sub_self, zero_pow (by decide)]
    rw [hzero_sq, mul_zero, add_zero] at hnn
    exact hnn
  have hS_ne : S.Nonempty := ⟨2, h2_mem⟩
  have hS_bdd : BddAbove S := ⟨(q : ℝ), fun lam hlam => hlam.2.1⟩
  let q₀ : ℝ := sSup S
  have hq₀_ge : (2 : ℝ) ≤ q₀ := le_csSup hS_bdd h2_mem
  have hq₀_le : q₀ ≤ (q : ℝ) := csSup_le hS_ne (fun lam hlam => hlam.2.1)
  have hq₀_pos : 0 < q₀ := by linarith
  -- Strict inequality `q₀ < q`
  have hq₀_lt : q₀ < (q : ℝ) := by
    obtain ⟨Af, hAf, xf, hxf, hnegf⟩ := hfail_adj
    set C1 : ℝ := (∑ u : Fin m₀, (matVec Af xf u) ^ 2) - (∑ u : Fin m₀, matVec Af xf u) ^ 2 / ((m₀ : ℝ) - 1)
    set C2 : ℝ := (∑ u : Fin m₀, xf u) ^ 2 - ∑ u : Fin m₀, (xf u) ^ 2
    have hC2_nn : 0 ≤ C2 := by
      dsimp only [C2]; linarith [sum_sq_le_sq_sum_of_nonneg xf hxf.1]
    have hneg_eq : (q : ℝ) ^ 2 * C1 + C2 < 0 := by
      dsimp only [C1, C2]; unfold mSubMatForm at hnegf; rw [Fintype.card_fin] at hnegf; exact hnegf
    have hC1_neg : C1 < 0 := by
      by_contra hge; push Not at hge
      nlinarith [sq_nonneg (q : ℝ)]
    let q₁ : ℝ := Real.sqrt (C2 / (-C1))
    have hq₁_sq : q₁ ^ 2 = C2 / (-C1) := Real.sq_sqrt (div_nonneg hC2_nn (by linarith))
    have hq₁_lt : q₁ < (q : ℝ) := by
      have hsq_lt : q₁ ^ 2 < (q : ℝ) ^ 2 := by
        rw [hq₁_sq, div_lt_iff₀ (by linarith : 0 < -C1)]; linarith
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
      nlinarith [Real.sqrt_nonneg (C2 / (-C1))]
    have hle_q₁ : q₀ ≤ q₁ := by
      refine csSup_le hS_ne fun lam hlam => ?_
      have hnn := hlam.2.2 Af hAf xf hxf
      unfold mSubMatFormR at hnn; rw [Fintype.card_fin] at hnn
      have hlam_sq : lam ^ 2 ≤ q₁ ^ 2 := by
        rw [hq₁_sq, le_div_iff₀ (by linarith : 0 < -C1)]; linarith
      have hq₁_nn : 0 ≤ q₁ := Real.sqrt_nonneg _
      nlinarith [hlam.1]
    linarith
  -- Closure `q₀ ∈ S` (pure algebra from `C1, C2`)
  have hq₀_mem : ∀ A ∈ matBox adj, ∀ x ∈ simplex m₀, 0 ≤ mSubMatFormR A q₀ x := by
    intro A hA x hx
    set C1 : ℝ := (∑ u : Fin m₀, (matVec A x u) ^ 2) - (∑ u : Fin m₀, matVec A x u) ^ 2 / ((m₀ : ℝ) - 1)
    set C2 : ℝ := (∑ u : Fin m₀, x u) ^ 2 - ∑ u : Fin m₀, (x u) ^ 2
    have hC2_nn : 0 ≤ C2 := by
      dsimp only [C2]; linarith [sum_sq_le_sq_sum_of_nonneg x hx.1]
    unfold mSubMatFormR; rw [Fintype.card_fin]
    change 0 ≤ q₀ ^ 2 * C1 + C2
    by_cases hC1_nn : 0 ≤ C1
    · nlinarith [sq_nonneg q₀]
    · push Not at hC1_nn
      by_contra hneg; push Not at hneg
      let q₁ : ℝ := Real.sqrt (C2 / (-C1))
      have hq₁_sq : q₁ ^ 2 = C2 / (-C1) := Real.sq_sqrt (div_nonneg hC2_nn (by linarith))
      have hq₁_lt : q₁ < q₀ := by
        have hsq_lt : q₁ ^ 2 < q₀ ^ 2 := by
          rw [hq₁_sq, div_lt_iff₀ (by linarith : 0 < -C1)]; linarith
        nlinarith [Real.sqrt_nonneg (C2 / (-C1)), hq₀_pos]
      have hle_q₁ : q₀ ≤ q₁ := by
        refine csSup_le hS_ne fun lam hlam => ?_
        have hnn := hlam.2.2 A hA x hx
        unfold mSubMatFormR at hnn; rw [Fintype.card_fin] at hnn
        have hlam_sq : lam ^ 2 ≤ q₁ ^ 2 := by
          rw [hq₁_sq, le_div_iff₀ (by linarith : 0 < -C1)]; linarith
        have hq₁_nn : 0 ≤ q₁ := Real.sqrt_nonneg _
        nlinarith [hlam.1, hlam_sq, hq₁_nn]
      linarith
  -- Step 5: attain `0` on the compact truncated simplex `Δ_tr` (bounded away from every corner!).
  let c_tr : ℝ := 1 - 1 / ((q : ℝ) ^ 2 + 1)
  let simTr : Set (Fin m₀ → ℝ) := {x | x ∈ simplex m₀ ∧ ∀ v : Fin m₀, x v ≤ c_tr}
  have hsimTr_compact : IsCompact simTr := by
    have hclosed : IsClosed {x : Fin m₀ → ℝ | ∀ v : Fin m₀, x v ≤ c_tr} := by
      have : {x : Fin m₀ → ℝ | ∀ v : Fin m₀, x v ≤ c_tr} = ⋂ v : Fin m₀, {x | x v ≤ c_tr} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun v => isClosed_le (continuous_apply v) continuous_const
    exact (isCompact_simplex m₀).inter_right hclosed
  have hsimTr_unif : (fun _ : Fin m₀ => (1 : ℝ) / (m₀ : ℝ)) ∈ simTr := by
    have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    refine ⟨⟨fun _ => div_nonneg zero_le_one hm_pos.le, by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt hm_pos]⟩, fun _ => ?_⟩
    have hm_ge4 : (4 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ m₀)
    have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
    dsimp only [c_tr]
    have h1 : (1 : ℝ) / (m₀ : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm_ge4
    have h2 : (1 : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hcont_q₀ : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => mSubMatFormR p.1 q₀ p.2) := by
    have hmv : ∀ u : Fin m₀, Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => matVec p.1 p.2 u) :=
      fun u => continuous_finsetSum _ fun v _ =>
        ((continuous_apply v).comp ((continuous_apply u).comp continuous_fst)).mul
          ((continuous_apply v).comp continuous_snd)
    have h1 : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => ∑ u : Fin m₀, (matVec p.1 p.2 u) ^ 2) :=
      continuous_finsetSum _ fun u _ => (hmv u).pow 2
    have h2 : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => ∑ u : Fin m₀, matVec p.1 p.2 u) :=
      continuous_finsetSum _ fun u _ => hmv u
    have h3 : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => ∑ u : Fin m₀, p.2 u) :=
      continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_snd
    have h4 : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => ∑ u : Fin m₀, (p.2 u) ^ 2) :=
      continuous_finsetSum _ fun u _ => ((continuous_apply u).comp continuous_snd).pow 2
    dsimp [mSubMatFormR]
    exact (continuous_const.mul (h1.sub ((h2.pow 2).div_const _))).add ((h3.pow 2).sub h4)
  obtain ⟨A_star, hA_star, w_star, hw_star_tr, hmin_tr⟩ :=
    exists_isMinOn_prod (matBox_compact adj) hsimTr_compact (adjMat_mem_matBox adj) hsimTr_unif hcont_q₀
  have hzero_star : mSubMatFormR A_star q₀ w_star = 0 := by
    have hnn := hq₀_mem A_star hA_star w_star hw_star_tr.1
    by_contra hne
    set δ : ℝ := mSubMatFormR A_star q₀ w_star
    have hδ_pos : 0 < δ := lt_of_le_of_ne hnn (Ne.symm hne)
    let lam₁ : ℝ := min (q : ℝ) (Real.sqrt (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)))
    have hlam₁_gt : q₀ < lam₁ := by
      refine lt_min hq₀_lt ?_
      have hsq_lt : q₀ ^ 2 < Real.sqrt (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have : 0 < δ / ((m₀ : ℝ) ^ 2 + 1) := div_pos hδ_pos (by positivity)
        linarith
      nlinarith [Real.sqrt_nonneg (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)), hq₀_pos]
    have hlam₁_mem : lam₁ ∈ S := by
      refine ⟨by linarith, min_le_left _ _, fun A hA x hx => ?_⟩
      by_cases hx_tr : x ∈ simTr
      · have hge_δ : δ ≤ mSubMatFormR A q₀ x := hmin_tr A hA x hx_tr
        have hmv_le1 : ∀ u : Fin m₀, matVec A x u ≤ 1 := fun u => by
          unfold matVec
          calc ∑ v : Fin m₀, A u v * x v ≤ ∑ v : Fin m₀, 1 * x v :=
                Finset.sum_le_sum fun v _ => by
                  have h1 : adjMat adj u v ≤ 1 := by unfold adjMat; split_ifs <;> norm_num
                  nlinarith [(hA u v).2, hx.1 v]
            _ = 1 := by simp [hx.2]
        have hY_le : ∑ u : Fin m₀, matVec A x u ≤ (m₀ : ℝ) := by
          calc ∑ u : Fin m₀, matVec A x u ≤ ∑ _u : Fin m₀, (1 : ℝ) := Finset.sum_le_sum fun u _ => hmv_le1 u
            _ = (m₀ : ℝ) := by simp
        have hY_nn : 0 ≤ ∑ u : Fin m₀, matVec A x u :=
          Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hA u v).1 (hx.1 v)
        have hC1_lb : -((m₀ : ℝ) ^ 2) ≤ (∑ u : Fin m₀, (matVec A x u) ^ 2) -
            (∑ u : Fin m₀, matVec A x u) ^ 2 / ((m₀ : ℝ) - 1) := by
          have h1 : (∑ u : Fin m₀, matVec A x u) ^ 2 / ((m₀ : ℝ) - 1) ≤ (m₀ : ℝ) ^ 2 := by
            rw [div_le_iff₀ hm1_pos]
            have hm_ge2 : (1 : ℝ) ≤ (m₀ : ℝ) - 1 := by
              have : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm3
              linarith
            nlinarith
          have h2 : 0 ≤ ∑ u : Fin m₀, (matVec A x u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
        have hlam_sq_le : lam₁ ^ 2 - q₀ ^ 2 ≤ δ / ((m₀ : ℝ) ^ 2 + 1) := by
          have hle_sqrt : lam₁ ≤ Real.sqrt (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)) := min_le_right _ _
          have hsq : lam₁ ^ 2 ≤ q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1) := by
            have h1 : lam₁ ^ 2 ≤ Real.sqrt (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)) ^ 2 := by
              nlinarith [hq₀_pos, hlam₁_gt]
            rw [Real.sq_sqrt (by positivity)] at h1; exact h1
          linarith
        have hdiff_eq : mSubMatFormR A lam₁ x - mSubMatFormR A q₀ x =
            (lam₁ ^ 2 - q₀ ^ 2) * ((∑ u : Fin m₀, (matVec A x u) ^ 2) -
              (∑ u : Fin m₀, matVec A x u) ^ 2 / ((m₀ : ℝ) - 1)) := by
          unfold mSubMatFormR; rw [Fintype.card_fin]; ring
        have hdiff_lb : -((lam₁ ^ 2 - q₀ ^ 2) * (m₀ : ℝ) ^ 2) ≤ mSubMatFormR A lam₁ x - mSubMatFormR A q₀ x := by
          rw [hdiff_eq]
          have hpos_d : 0 ≤ lam₁ ^ 2 - q₀ ^ 2 := by nlinarith [hq₀_pos, hlam₁_gt]
          nlinarith [mul_le_mul_of_nonneg_left hC1_lb hpos_d]
        have hprod_le : (lam₁ ^ 2 - q₀ ^ 2) * (m₀ : ℝ) ^ 2 ≤ δ := by
          calc (lam₁ ^ 2 - q₀ ^ 2) * (m₀ : ℝ) ^ 2
              ≤ (δ / ((m₀ : ℝ) ^ 2 + 1)) * (m₀ : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hlam_sq_le (sq_nonneg _)
            _ ≤ δ := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (m₀ : ℝ) ^ 2 + 1)]
                nlinarith
        linarith
      · have hnot_tr : ¬ (∀ v : Fin m₀, x v ≤ c_tr) := fun h => hx_tr ⟨hx, h⟩
        push Not at hnot_tr
        obtain ⟨v, hv_gt⟩ := hnot_tr
        have hlb := mSubMatFormR_corner_lower_bound hm3 adj hno_full_in A hA lam₁ (by linarith) x hx v
        have hη_nn : 0 ≤ 1 - x v := by
          have : x v ≤ 1 := by rw [← hx.2]; exact Finset.single_le_sum (fun u _ => hx.1 u) (Finset.mem_univ v)
          linarith
        have hη_lt : 1 - x v < 1 / ((q : ℝ) ^ 2 + 1) := by dsimp only [c_tr] at hv_gt; linarith
        have hlam_le_q : lam₁ ≤ (q : ℝ) := min_le_left _ _
        have hfac_nn : 0 ≤ 1 - (lam₁ ^ 2 + 1) * (1 - x v) := by
          have h1 : lam₁ ^ 2 + 1 ≤ (q : ℝ) ^ 2 + 1 := by nlinarith [hq₀_pos, hlam₁_gt]
          have h2 : (1 - x v) * ((q : ℝ) ^ 2 + 1) ≤ 1 :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2 + 1)).mp hη_lt.le
          nlinarith
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη_nn) hfac_nn]
    exact (not_lt_of_ge (le_csSup hS_bdd hlam₁_mem)) hlam₁_gt
  -- Step 6: extract strictly positive primal/dual pair & pure PSD via `purePSD_critical_extract`!
  have hmin_all : ∀ A ∈ matBox adj, ∀ x ∈ simplex m₀,
      mSubMatFormR A_star q₀ w_star ≤ mSubMatFormR A q₀ x := fun A hA x hx => by
    rw [hzero_star]; exact hq₀_mem A hA x hx
  have hc_lt1 : c_tr < 1 := by
    dsimp only [c_tr]; have : 0 < 1 / ((q : ℝ) ^ 2 + 1) := div_pos one_pos (by positivity); linarith
  have hw_lt1 : ∀ u : Fin m₀, w_star u < 1 := fun u => lt_of_le_of_lt (hw_star_tr.2 u) hc_lt1
  have hw_star_1mS2_pos : 0 < 1 - ∑ u : Fin m₀, (w_star u) ^ 2 := by
    have hsq : ∑ u : Fin m₀, (w_star u) ^ 2 ≤ c_tr * ∑ u : Fin m₀, w_star u := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => by
        have := hw_star_tr.2 u; nlinarith [hw_star_tr.1.1 u]
    rw [hw_star_tr.1.2, mul_one] at hsq
    linarith
  obtain ⟨hw_star_pos, ht_star_pos, hr_pos, hr_sum_star, hKKT_star, hPSD_star, hzero_adj⟩ :=
    purePSD_critical_extract hq3 hmq adj hfree hIH q₀ hq₀_ge hq₀_lt A_star hA_star w_star
      hw_star_tr.1 hw_lt1 hw_star_1mS2_pos hzero_star hmin_all
  let t_star : ℝ := q₀ / ((m₀ : ℝ) - 1) * ∑ u : Fin m₀, matVec (adjMat adj) w_star u
  let r_star : Fin m₀ → ℝ := fun u => t_star - q₀ * matVec (adjMat adj) w_star u
  have hr_def' : ∀ u : Fin m₀, r_star u = t_star - q₀ * matVec (adjMat adj) w_star u := fun _ => rfl
  have hPSD_all : ∀ (z : Fin m₀ → ℝ) (s : ℝ), 0 ≤ normUsqShiftR q₀ adj z s := fun z s => by
    rw [normUsqShiftR_eq_normUsqShiftMat]
    exact (hPSD_star z).trans (mSubMatFormR_le_normUsqShiftMat (by rw [Fintype.card_fin]; exact hm2₀) q₀ _ z s)
  have hPSD_rev_all : ∀ (z : Fin m₀ → ℝ) (s : ℝ), 0 ≤ normUsqShiftR q₀ (revAdj adj) z s :=
    (normUsqShiftR_psd_iff_revAdj q₀ adj).mp hPSD_all
  have hzero_primal : normUsqShiftR q₀ adj w_star t_star = 0 := by
    rw [normUsqShiftR_eq_normUsqShiftMat,
      normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2₀),
      hzero_adj, zero_add]
    have hts : t_star = q₀ * (∑ u : Fin m₀, matVec (adjMat adj) w_star u) / ((Fintype.card (Fin m₀) : ℝ) - 1) := by
      dsimp only [t_star]; rw [Fintype.card_fin]; ring
    rw [hts, sub_self, zero_pow (by decide), mul_zero]
  have hzero_dual : normUsqShiftR q₀ (revAdj adj) r_star 1 = 0 := by
    have hr_pos_eq : ∀ u : Fin m₀, max (t_star - q₀ * ∑ v ∈ outN adj u, w_star v) 0 = r_star u := fun u => by
      rw [← matVec_adjMat_eq_outN, ← hr_def' u, max_eq_left (hr_pos u).le]
    have hpos_val : normUsqShiftPos q₀ adj w_star t_star = -0 := by
      rw [neg_zero, ← hzero_primal]
      unfold normUsqShiftPos normUsqShiftR
      congr 3
      exact Finset.sum_congr rfl fun u _ => by rw [hr_pos_eq u, hr_def' u, matVec_adjMat_eq_outN]
    have hrev_pos := normUsqShiftPos_reverse_duality q₀ adj w_star (fun v => (hw_star_pos v).le)
      hw_star_tr.1.2 t_star 0
      (by simp_rw [hr_pos_eq]; exact hr_sum_star)
      (fun v => by
        simp_rw [hr_pos_eq]
        rw [add_zero, ← hKKT_star v]
        congr 2
        rw [sum_outN_eq (revAdj adj) v r_star]
        exact Finset.sum_congr rfl fun u _ => by
          by_cases huv : adj u v <;> simp [adjMat, revAdj, huv]; rfl)
      hpos_val
    have hrev_eq : normUsqShiftPos q₀ (revAdj adj) r_star 1 = normUsqShiftR q₀ (revAdj adj) r_star 1 := by
      unfold normUsqShiftPos normUsqShiftR
      congr 3
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv : 1 - q₀ * ∑ u ∈ outN (revAdj adj) v, r_star u = w_star v := by
        have h1 : (∑ u ∈ outN (revAdj adj) v, r_star u) = ∑ u : Fin m₀, adjMat adj u v * r_star u := by
          rw [sum_outN_eq (revAdj adj) v r_star]
          exact Finset.sum_congr rfl fun u _ => by
            by_cases huv : adj u v <;> simp [adjMat, revAdj, huv]
        rw [h1]; linarith [hKKT_star v]
      rw [hv, max_eq_left (hw_star_pos v).le]
    rw [← hrev_eq]
    simpa only [hr_pos_eq, add_zero, neg_zero, zero_mul] using hrev_pos
  exact hNoPure q m₀ ⟨{
    hq := hq3
    hm := hmq
    adj := adj
    decAdj := inferInstance
    hfree := hfree
    hmax := hmax
    hIH_frac := hIH
    q₀ := q₀
    hq₀_ge := hq₀_ge
    hq₀_lt := hq₀_lt
    w := w_star
    hw_pos := hw_star_pos
    hw_sum := hw_star_tr.1.2
    t := t_star
    ht_pos := ht_star_pos
    r := r_star
    hr_def := hr_def'
    hr_pos := hr_pos
    hr_sum := hr_sum_star
    hKKT := hKKT_star
    hPSD := hPSD_all
    hPSD_rev := hPSD_rev_all
    hzero := hzero_primal
    hzero_rev := hzero_dual
  }⟩

end

end

end LeanCH.DirectCapstone

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_directCHObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_directCHObstruction

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_weighted_Tq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.literal_CH_of_weighted_Tq

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.exists_short_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.exists_short_walk

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.arc_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.arc_return

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.outBall_eq_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.outBall_eq_erase

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.no_proper_module' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.no_proper_module

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.paired_residual_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.paired_residual_identity

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.false_of_paired_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.false_of_paired_bounds

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_paired_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.literal_CH_of_paired_bounds

/--
info: 'LeanCH.DirectCapstone.paired_bounds_of_mSubMatForm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.paired_bounds_of_mSubMatForm_nonneg

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.smaller_paired_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.smaller_paired_bounds

/--
info: 'LeanCH.DirectCapstone.cycle_product_paired_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cycle_product_paired_weights

/--
info: 'LeanCH.DirectCapstone.shortReturnTrim_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shortReturnTrim_isQFree

/--
info: 'LeanCH.DirectCapstone.shortReturnTrim_paired_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shortReturnTrim_paired_iff

/--
info: 'LeanCH.DirectCapstone.shortReturnTrim_paired_of_order_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shortReturnTrim_paired_of_order_le

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_shortReturnTrim_paired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_shortReturnTrim_paired

/--
info: 'LeanCH.DirectCapstone.shortReturnTrim_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shortReturnTrim_lipschitz

/--
info: 'LeanCH.DirectCapstone.short_cycle_of_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.short_cycle_of_oneSided

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_oneSidedBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_oneSidedBounds

/--
info: 'LeanCH.DirectCapstone.cyclicBlockOut_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cyclicBlockOut_card

/--
info: 'LeanCH.DirectCapstone.cyclicBlock_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cyclicBlock_isQFree

/--
info: 'LeanCH.DirectCapstone.not_literal_CH_of_oneSided_integer_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.not_literal_CH_of_oneSided_integer_dual

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_oneSided_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_oneSided_integer

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_exitCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_exitCuts

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_weighted_separators' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_weighted_separators

/--
info: 'LeanCH.DirectCapstone.cyclicBlock_line_le_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cyclicBlock_line_le_singleton

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_diameter_oneSidedBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_diameter_oneSidedBounds

/--
info: 'LeanCH.DirectCapstone.oneSided_or_not_literal_CH_of_deletions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oneSided_or_not_literal_CH_of_deletions

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_diameter_integer_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_diameter_integer_roots

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_degreeWindowNeighborhoodSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_degreeWindowNeighborhoodSum

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_shortReturnComplete_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_shortReturnComplete_neighborhood

/--
info: 'LeanCH.DirectCapstone.weighted_layer_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_layer_of_transport

/--
info: 'LeanCH.DirectCapstone.vertex_sum_of_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vertex_sum_of_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_markedWindowBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_markedWindowBounds

/--
info: 'LeanCH.DirectCapstone.oneSided_integer_of_not_indepTriple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oneSided_integer_of_not_indepTriple

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_strong_indepTriple_completed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_strong_indepTriple_completed

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_leastCounterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_leastCounterexample

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.proper_deficiency_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.proper_deficiency_bound

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.order_pinched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.order_pinched

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.strongly_connected_trim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.strongly_connected_trim

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.complete_exterior_all_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.complete_exterior_all_q

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.exists_localized_anchor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.exists_localized_anchor

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.three_bank_outdeg_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.three_bank_outdeg_cut

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.shared_parent_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.shared_parent_disjoint

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.high_pivot_outN_deficit_at_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.high_pivot_outN_deficit_at_three

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.nonedge_vertex_connectivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.nonedge_vertex_connectivity

/--
info: 'LeanCH.DirectCapstone.weighted_kBall_doubling_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_kBall_doubling_even

/--
info: 'LeanCH.DirectCapstone.oai_weighted_snc_of_threeFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oai_weighted_snc_of_threeFree

/--
info: 'LeanCH.DirectCapstone.oai_cross_bound_of_threeFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oai_cross_bound_of_threeFree

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_eulerian_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_eulerian_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.q4_good_vertex_ball2_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.q4_good_vertex_ball2_lt

/--
info: 'LeanCH.DirectCapstone.exists_ballAdmissible_nonpos_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_ballAdmissible_nonpos_growth

/--
info: 'LeanCH.DirectCapstone.no_ballStrictGrowth_of_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.no_ballStrictGrowth_of_isQFree

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.ballAdmissible_q3_row_pinning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.ballAdmissible_q3_row_pinning

/--
info: 'LeanCH.DirectCapstone.asym_pruning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.asym_pruning

/--
info: 'LeanCH.DirectCapstone.exists_asymAdmissible_nonpos_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_asymAdmissible_nonpos_growth

/--
info: 'LeanCH.DirectCapstone.exists_asymBall_nonpos_growth_of_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_asymBall_nonpos_growth_of_isQFree

/--
info: 'LeanCH.DirectCapstone.ball_subset_deficit_cover_of_arcMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.ball_subset_deficit_cover_of_arcMinimal

/--
info: 'LeanCH.DirectCapstone.exists_strictBallSubsetGrowth_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.exists_strictBallSubsetGrowth_blowup

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_strictBallSubsetGrowth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_strictBallSubsetGrowth

/--
info: 'LeanCH.DirectCapstone.proper_neighbor_ball_hall_of_arcMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.proper_neighbor_ball_hall_of_arcMinimal

/--
info: 'LeanCH.DirectCapstone.neighbor_slots_match_iff_of_proper_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.neighbor_slots_match_iff_of_proper_hall

/--
info: 'LeanCH.DirectCapstone.BallReduction.deficit_of_blowup_strict_ball_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.BallReduction.deficit_of_blowup_strict_ball_growth

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_maximal_strictBallSubsetGrowth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_maximal_strictBallSubsetGrowth

/--
info: 'LeanCH.DirectCapstone.exists_smallBall_nonpos_growth_of_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_smallBall_nonpos_growth_of_isQFree

/--
info: 'LeanCH.DirectCapstone.StrictBallSubsetGrowth.card_lt_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StrictBallSubsetGrowth.card_lt_image

/--
info: 'LeanCH.DirectCapstone.exists_mixed_growth_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_mixed_growth_window

/--
info: 'LeanCH.DirectCapstone.weighted_mixed_ball_sheets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_mixed_ball_sheets

/--
info: 'LeanCH.DirectCapstone.weighted_asym_pruning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_asym_pruning

/--
info: 'LeanCH.DirectCapstone.asymAdmissible_shortReturnComplete_pinning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.asymAdmissible_shortReturnComplete_pinning

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sullivan_allq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sullivan_allq

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sullivan2_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sullivan2_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym_odd_allq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym_odd_allq

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym3_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym3_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym_even_allq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym_even_allq

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym4_q4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym4_q4

/--
info: 'LeanCH.DirectCapstone.regular4Free_false_of_conjectureE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.regular4Free_false_of_conjectureE

/--
info: 'LeanCH.DirectCapstone.regular4Free_false_of_Mquad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.regular4Free_false_of_Mquad

/--
info: 'LeanCH.DirectCapstone.conjectureE_of_no_transitive_triangle_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.conjectureE_of_no_transitive_triangle_eulerian

/--
info: 'LeanCH.DirectCapstone.bcw_q4_of_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.bcw_q4_of_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.Mquad_transitive_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Mquad_transitive_tournament

/--
info: 'LeanCH.DirectCapstone.Mquad_of_no_triangle_diamond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Mquad_of_no_triangle_diamond

/--
info: 'LeanCH.DirectCapstone.sullivan_and_sym_of_fisher_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sullivan_and_sym_of_fisher_tournament

/--
info: 'LeanCH.DirectCapstone.abelian_cayley_hall_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.abelian_cayley_hall_prime

/--
info: 'LeanCH.DirectCapstone.abelian_cayley_CH_allq_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.abelian_cayley_CH_allq_prime

/--
info: 'LeanCH.DirectCapstone.sullivan2_beta1_outRegular_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sullivan2_beta1_outRegular_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.sullivan2_beta2_outRegular_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sullivan2_beta2_outRegular_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.ch3_outRegular_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ch3_outRegular_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.Mquad_weak_order_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Mquad_weak_order_tournament

/--
info: 'LeanCH.DirectCapstone.Mquad_support_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Mquad_support_monotone

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sullivan2_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sullivan2_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sym3_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sym3_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sym4_q4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sym4_q4

/--
info: 'LeanCH.DirectCapstone.regular4Free_false_of_mquadShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.regular4Free_false_of_mquadShift

/--
info: 'LeanCH.DirectCapstone.mquadShift_subst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_subst_eq

/--
info: 'LeanCH.DirectCapstone.mquadShift_subst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_subst_nonneg

/--
info: 'LeanCH.DirectCapstone.mquadShift_arc2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_arc2

/--
info: 'LeanCH.DirectCapstone.mquadShift_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_empty

/--
info: 'LeanCH.DirectCapstone.mquadShift_of_conjectureE_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_of_conjectureE_nonneg

/--
info: 'LeanCH.DirectCapstone.mquadShift_of_threeCycleCovered_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_of_threeCycleCovered_tournament

/--
info: 'LeanCH.DirectCapstone.mquadShift_tournament_of_freeArc_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_tournament_of_freeArc_matching

/--
info: 'LeanCH.DirectCapstone.mquadShift_tournament_of_atMostOne_freeArc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_tournament_of_atMostOne_freeArc

/--
info: 'LeanCH.DirectCapstone.mquadShift_prime_Nposet_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_prime_Nposet_five

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_normUsqShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_normUsqShift

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_posNormUsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_posNormUsq

/--
info: 'LeanCH.DirectCapstone.normUsqShift_subst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_subst_eq

/--
info: 'LeanCH.DirectCapstone.normUsqShift_cycle_q_plus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_cycle_q_plus_one

/--
info: 'LeanCH.DirectCapstone.normUsq_q3_eq_mquad_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsq_q3_eq_mquad_decomposition

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_weighted_arc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_weighted_arc_le

/--
info: 'LeanCH.DirectCapstone.normUsqShift_q2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_q2_nonneg

/--
info: 'LeanCH.DirectCapstone.normUsqShift_q3_of_weighted_conjE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_q3_of_weighted_conjE

/--
info: 'LeanCH.DirectCapstone.normUsqShift_support_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_support_monotone

/--
info: 'LeanCH.DirectCapstone.normUsqShift_outClosed_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_outClosed_ge

/--
info: 'LeanCH.DirectCapstone.posNormUsq_extremal_diregular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.posNormUsq_extremal_diregular

/--
info: 'LeanCH.DirectCapstone.normUsqShift_extremal_diregular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_extremal_diregular

/--
info: 'LeanCH.DirectCapstone.normUsqShift_extremal_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_extremal_spectral_gap

/--
info: 'LeanCH.DirectCapstone.posNormUsq_extremal_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.posNormUsq_extremal_spectral_gap

/--
info: 'LeanCH.DirectCapstone.normUsqShift_cycle_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_cycle_ge

/--
info: 'LeanCH.DirectCapstone.normUsqShift_arc2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_arc2

/--
info: 'LeanCH.DirectCapstone.normUsqShift_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_empty

/--
info: 'LeanCH.DirectCapstone.normUsq_of_vectorNormUsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsq_of_vectorNormUsq

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_q2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_q2_nonneg

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_diregular_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_diregular_spectral_gap

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_partition_perm_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_partition_perm_cover

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_doublyStochastic_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_doublyStochastic_PA

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_doublyStochastic_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_doublyStochastic_PA

/--
info: 'LeanCH.DirectCapstone.normUsqShift_tightCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_tightCirculant

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_intervalCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_intervalCirculant

/--
info: 'LeanCH.DirectCapstone.normUsqShift_intervalCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_intervalCirculant

/--
info: 'LeanCH.DirectCapstone.mquadShift_of_balanced_tournament_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_of_balanced_tournament_signed

/--
info: 'LeanCH.DirectCapstone.normUsqShift_eq_mSubMatForm_add_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_eq_mSubMatForm_add_sq

/--
info: 'LeanCH.DirectCapstone.mSubMatForm_le_normUsqShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubMatForm_le_normUsqShift

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_normUsq_at_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_normUsq_at_W

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_vectorNormUsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_vectorNormUsq

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_contraction

/--
info: 'LeanCH.DirectCapstone.subDoublyStochastic_isContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.subDoublyStochastic_isContraction

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_sink

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_sink

/--
info: 'LeanCH.DirectCapstone.mquadShift_transitive_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_transitive_tournament

/--
info: 'LeanCH.DirectCapstone.mquadShift_weak_order_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_weak_order_tournament

/--
info: 'LeanCH.DirectCapstone.sullivan2_outRegular_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sullivan2_outRegular_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.ch3_of_minOut_minIn_snc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ch3_of_minOut_minIn_snc

/--
info: 'LeanCH.DirectCapstone.normUsqShift_q3_of_no_transitive_triangle_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_q3_of_no_transitive_triangle_eulerian

/--
info: 'LeanCH.DirectCapstone.mquadShift_of_no_transitive_triangle_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_of_no_transitive_triangle_eulerian

/--
info: 'LeanCH.DirectCapstone.posNormUsq_of_doublyStochastic_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.posNormUsq_of_doublyStochastic_PA

/--
info: 'LeanCH.DirectCapstone.posNormUsq_intervalCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.posNormUsq_intervalCirculant

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_symContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_symContraction

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_symDoublyStochastic_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_symDoublyStochastic_PA

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_gram_arc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_gram_arc_le

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_at_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_at_sum

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_eq_mSubMatForm_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_eq_mSubMatForm_sum

/--
info: 'LeanCH.DirectCapstone.substWeight_gram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.substWeight_gram_nonneg

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_subst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_subst_eq

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_outClosed_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_outClosed_ge

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_of_sink

/--
info: 'LeanCH.DirectCapstone.tightCirculant_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.tightCirculant_zero_iff

/--
info: 'LeanCH.DirectCapstone.normUsqShift_pos_of_proper_extremal_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_pos_of_proper_extremal_support

/--
info: 'LeanCH.DirectCapstone.mem_exteriorSet_iff_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mem_exteriorSet_iff_dom

/--
info: 'LeanCH.DirectCapstone.exteriorSet_inter_image_card_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exteriorSet_inter_image_card_le_one

/--
info: 'LeanCH.DirectCapstone.image_subset_image_exteriorSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.image_subset_image_exteriorSet

/--
info: 'LeanCH.DirectCapstone.exteriorSet_twoStep_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exteriorSet_twoStep_card_le_two

/--
info: 'LeanCH.DirectCapstone.StrictBallSubsetGrowth.exterior_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StrictBallSubsetGrowth.exterior_dichotomy

/--
info: 'LeanCH.DirectCapstone.StrictBallSubsetGrowth.exists_dominator_of_small_outdeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StrictBallSubsetGrowth.exists_dominator_of_small_outdeg

/--
info: 'LeanCH.DirectCapstone.exists_contraction_leftInv_of_normUsq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_contraction_leftInv_of_normUsq_nonneg

/--
info: 'LeanCH.DirectCapstone.mSubMatForm_eq_centered_var_add_rankOneDefect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubMatForm_eq_centered_var_add_rankOneDefect

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_equalized_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_equalized_row

/--
info: 'LeanCH.DirectCapstone.smallRow_of_posNormUsqShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.smallRow_of_posNormUsqShift

/--
info: 'LeanCH.DirectCapstone.outdeg_bound_of_posNormUsqShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.outdeg_bound_of_posNormUsqShift

/--
info: 'LeanCH.DirectCapstone.four_mul_adj_sq_eq_nonedge_add_skew_add_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.four_mul_adj_sq_eq_nonedge_add_skew_add_comm

/--
info: 'LeanCH.DirectCapstone.four_mul_adj_sq_normal_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.four_mul_adj_sq_normal_eulerian

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_normal_diregular_nonedge_skew_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_normal_diregular_nonedge_skew_gap

/--
info: 'LeanCH.DirectCapstone.normUsqShift_eq_liftMat_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_eq_liftMat_sq_sub

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_eq_liftMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_eq_liftMat

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_of_liftSymContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_of_liftSymContraction

/--
info: 'LeanCH.DirectCapstone.exists_liftContraction_leftInv_of_normUsqShift_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_liftContraction_leftInv_of_normUsqShift_nonneg

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_le_normUsqShiftR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_le_normUsqShiftR

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_antitone_arcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_antitone_arcs

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_le_matBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_le_matBox

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_eq_matBox_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_eq_matBox_attained

/--
info: 'LeanCH.DirectCapstone.normUsqShiftMat_q2_nonneg_of_matBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftMat_q2_nonneg_of_matBox

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_q2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_q2_nonneg

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_support_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_support_monotone

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_subst_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_subst_ge

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_reverse_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_reverse_duality

/--
info: 'LeanCH.DirectCapstone.liftMatR_transpose_eq_revAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.liftMatR_transpose_eq_revAdj

/--
info: 'LeanCH.DirectCapstone.normUsqShiftR_eq_liftMatR_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftR_eq_liftMatR_sq_sub

/--
info: 'LeanCH.DirectCapstone.normUsqShiftR_psd_iff_revAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftR_psd_iff_revAdj

/--
info: 'LeanCH.DirectCapstone.normUsqShift_psd_iff_revAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_psd_iff_revAdj

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_liftContraction_leftInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_liftContraction_leftInv

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.nonedge_mutual_dist2_at_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.nonedge_mutual_dist2_at_q3

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_purePSDCriticalObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_purePSDCriticalObstruction
