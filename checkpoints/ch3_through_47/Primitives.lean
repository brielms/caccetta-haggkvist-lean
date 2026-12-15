import Mathlib.Tactic
import LeanCH.BR.CH.Conjecture

/-! # Minimal Digraph Primitives and Bridge from `CH.Digraph`

Self-contained finite digraph primitives (`outN`, `inN`, `hasWalk`, `IsQFree`),
out-regular trimming (`exists_outReg_sub`), and the exact bridge from
`CH.Digraph` / `CH.HasDirectedCycleAtMost`.
-/

set_option autoImplicit false

namespace LeanCH.CH3Through47

open scoped BigOperators
open Finset

noncomputable section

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

lemma isQFree_irrefl {V : Type*} {D : V → V → Prop} {q : ℕ} (hq : 1 ≤ q)
    (hf : IsQFree D q) (u : V) : ¬ D u u :=
  fun h => hf 1 le_rfl hq u ⟨u, h, rfl⟩

lemma isQFree_asym {V : Type*} {D : V → V → Prop} {q : ℕ} (hq : 2 ≤ q)
    (hf : IsQFree D q) {u v : V} (huv : D u v) : ¬ D v u :=
  fun hvu => hf 2 (by omega) hq u ⟨v, huv, u, hvu, rfl⟩

lemma isQFree_no_tri {V : Type*} {D : V → V → Prop} {q : ℕ} (hq : 3 ≤ q)
    (hf : IsQFree D q) {u v w : V} (huv : D u v) (hvw : D v w) : ¬ D w u :=
  fun hwu => hf 3 (by omega) hq u ⟨v, huv, w, hvw, u, hwu, rfl⟩

/-- Reduction to an `r`-out-regular 3-free spanning subgraph. -/
lemma exists_outReg_sub {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) {r : ℕ}
    (ho : ∀ v, r ≤ (outN D v).card) :
    ∃ D' : V → V → Prop, ∃ _ : DecidableRel D', IsQFree D' 3 ∧ ∀ v, (outN D' v).card = r := by
  classical
  have hch : ∀ v : V, ∃ S : Finset V, S ⊆ outN D v ∧ S.card = r :=
    fun v => Finset.exists_subset_card_eq (ho v)
  choose S hSsub hScard using hch
  let D' : V → V → Prop := fun u v => v ∈ S u
  refine ⟨D', inferInstance, isQFree_mono (fun u v huv => mem_outN.mp (hSsub u huv)) hf, ?_⟩
  intro v
  have heq : outN D' v = S v := by ext u; simp [outN, D']
  rw [heq, hScard v]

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

/-- Elementary closure of `q ≤ 2` (`n ≤ 2 r`) for literal `CH`. -/
lemma ch_q_le_two {n r : ℕ} {G : CH.Digraph} (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r) (hle : n ≤ 2 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_contra hno
  have hq : CH.ceilDiv n r ≤ 2 := by
    dsimp [CH.ceilDiv]; exact (Nat.div_le_iff_le_mul_add_pred hr).mpr (by omega)
  have hq2 : 2 ≤ CH.ceilDiv n r := by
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

end
end LeanCH.CH3Through47
