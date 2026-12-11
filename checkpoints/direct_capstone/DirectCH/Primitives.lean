import Mathlib.Tactic
import LeanCH.BR.CH.Conjecture

/-! # Direct Capstone §1–§2.1: Digraph Primitives, Fractional Matrix Form, & Substitution Utilities

Minimal finite digraph primitives (`IsQFree`, `outN`, `inN`, `revAdj`, `adjMat`),
exact bridge from literal `CH.Digraph`, the fractional quadratic form `mSubMatForm` /
`MSubFracCopos`, real-matrix structural lemmas, modular substitution (`substAdj`,
`substWeight`), and shared finite-sum / Cauchy–Schwarz utilities.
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

theorem exists_sink_of_isQFree {m q : ℕ} (hm : 0 < m) (hmq : m ≤ q)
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


lemma sum_outN_eq {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (u : V) (f : V → ℝ) :
    (∑ v ∈ outN D u, f v) = ∑ v : V, if D u v then f v else 0 := by
  rw [outN, Finset.sum_filter]

lemma sum_inN_eq {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (v : V) (f : V → ℝ) :
    (∑ u ∈ inN D v, f u) = ∑ u : V, if D u v then f u else 0 := by
  rw [inN, Finset.sum_filter]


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

lemma sum_ne_add_at {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (x₀ : V₀) (f : V₀ → ℝ) :
    (∑ u : {u : V₀ // u ≠ x₀}, f u.1) + f x₀ = ∑ v : V₀, f v := by
  have h1 : (∑ u : {u : V₀ // u ≠ x₀}, f u.1) = ∑ v ∈ Finset.univ.erase x₀, f v := by
    rw [← Finset.sum_subtype (Finset.univ.erase x₀) (fun v => by simp)]
  rw [h1, Finset.sum_erase_add Finset.univ f (Finset.mem_univ x₀)]


/-- Universal skew-symmetry identity: `∑_v w_v ((A w)_v - (Aᵀ w)_v) = 0` for EVERY digraph. -/
lemma sum_weight_mul_score_eq_zero {V : Type*} [Fintype V]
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


/-- Helper: Cauchy–Schwarz `(\sum a_u b_u)^2 ≤ (\sum a_u^2) (\sum b_u^2)` over a finite type. -/
lemma sq_sum_mul_le_sum_sq_mul_sum_sq {V : Type*} [Fintype V] (a b : V → ℝ) :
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
lemma sum_sq_le_sq_sum_of_nonneg {V : Type*} [Fintype V]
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


end

end LeanCH.DirectCapstone
