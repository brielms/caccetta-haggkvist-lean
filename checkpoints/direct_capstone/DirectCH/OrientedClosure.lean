import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions
import checkpoints.direct_capstone.DirectCH.StructuredClasses
import checkpoints.direct_capstone.DirectCH.PsiFunctional

/-! # Direct Capstone §7.2: Non-Tournament Oriented Closures (`FLOW-P`, Weighted BCCT, Arc-Peeling, & Bipartite/Cycle Bounds)

Completely independent of `PhiFunctional` / `PhiVectorSPN` / `SpectralEngine` / `SpectralRefutations`.
Formalizes the three unconditional Section 7 theorems pushing Gate 4 beyond tournaments:

1. **Theorem 7.1 (`FLOW-P`, Monotone-Shift Linial–Shoshani for All Posets):**
   `unweighted_flow_P` and `weighted_flow_P` — elementary TU-free induction on cover-chains
   plus antichain blowup and rational approximation.
2. **Theorem 7.5 (Weighted BCCT Contraction & Weighted Saturated Balanced Conjecture E):**
   `weighted_hall_sum_le`, `weighted_bcct_tournament`, `weighted_bcct_contraction`,
   `balanced_residual_expW_ge`, `weighted_conjE_of_saturated_balanced`,
   `mquadShift_of_saturated_balanced`, and `tightCirculant_q3_saturated`.
3. **Theorem 7.6 (Arc-Peeling Monotonicity, Regular-Tournament Embedding, Bipartite Arc-to-`N₂` Structure, & Cycle Subgraph Expansion):**
   `arcPeel_mono`, `exists_min_phiAbs_no_pos_to_neg_arc`,
   `exists_regular_tournament_embedding_of_eulerian_odd`,
   `exists_regular_tournament_embedding_of_eulerian`,
   `bipartite_arc_deg_eq`, `bipartite_n2_deg_eq`,
   `eulerian_outStar_bipartite_hall`, and `cycle_subgraph_expansion`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

namespace OrientedClosure

/-! ### Part A: Theorem 7.1 (`FLOW-P`) — Monotone-Shift Linial–Shoshani for All Posets -/

/-- A strict partial order (irreflexive, transitive binary relation). -/
def IsStrictPoset {V : Type*} (P : V → V → Prop) : Prop :=
  (∀ v, ¬ P v v) ∧ (∀ a b c, P a b → P b c → P a c)

lemma isStrictPoset_asym {V : Type*} {P : V → V → Prop} (hP : IsStrictPoset P)
    {u v : V} (huv : P u v) : ¬ P v u :=
  fun hvu => hP.1 u (hP.2 u v u huv hvu)

/-- Poset score `h_P(v) = ∑_{v ≻ u} w_u - ∑_{u ≻ v} w_u`. -/
def posetScore {V : Type*} [Fintype V] (P : V → V → Prop) [DecidableRel P]
    (w : V → ℝ) (v : V) : ℝ :=
  (∑ u ∈ outN P v, w u) - ∑ u ∈ inN P v, w u

/-- Poset edge weight `e_P(w) = ∑_{u ≻ v} w_u w_v`. -/
def posetEdgeWeight {V : Type*} [Fintype V] (P : V → V → Prop) [DecidableRel P]
    (w : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v ∈ outN P u, w u * w v

/-- Cover relation in a strict poset: `P u v` with no strictly intermediate element. -/
def IsCover {V : Type*} (P : V → V → Prop) (u v : V) : Prop :=
  P u v ∧ ∀ x : V, ¬ (P u x ∧ P x v)

/-- Total number of comparable pairs `|E(P)|`. -/
def posetEdgeCard {V : Type*} [Fintype V] (P : V → V → Prop) [DecidableRel P] : ℕ :=
  ∑ u : V, (outN P u).card

/-- Deleting a cover `(u, v)` preserves `IsStrictPoset`. -/
private lemma isStrictPoset_eraseCover {V : Type*} {P : V → V → Prop} (hP : IsStrictPoset P)
    {u v : V} (hcov : IsCover P u v) :
    IsStrictPoset (fun a b => P a b ∧ ¬ (a = u ∧ b = v)) := by
  refine ⟨fun x hx => hP.1 x hx.1, fun a b c hab hbc => ?_⟩
  refine ⟨hP.2 a b c hab.1 hbc.1, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact hcov.2 b ⟨hab.1, hbc.1⟩

/-- Deleting two consecutive covers `(a, b)` and `(b, c)` preserves `IsStrictPoset`. -/
private lemma isStrictPoset_eraseTwoCovers {V : Type*} {P : V → V → Prop} (hP : IsStrictPoset P)
    {a b c : V} (h1 : IsCover P a b) (h2 : IsCover P b c) :
    IsStrictPoset (fun x y => P x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = c)) := by
  refine ⟨fun x hx => hP.1 x hx.1, fun x y z hxy hyz => ?_⟩
  refine ⟨hP.2 x y z hxy.1 hyz.1, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact h1.2 y ⟨hxy.1, hyz.1⟩
  · rintro ⟨rfl, rfl⟩
    exact h2.2 y ⟨hxy.1, hyz.1⟩

/-- Unweighted score gap across any arc `P u v` is at least `2`. -/
private lemma unweighted_posetScore_diff_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → Prop} [DecidableRel P] (hP : IsStrictPoset P)
    {u v : V} (huv : P u v) :
    2 ≤ posetScore P (fun _ => 1) u - posetScore P (fun _ => 1) v := by
  have hout_sub : outN P v ⊆ (outN P u).erase v := by
    intro x hx
    have hvx : P v x := mem_outN.mp hx
    refine Finset.mem_erase.mpr ⟨?_, mem_outN.mpr (hP.2 u v x huv hvx)⟩
    intro hxv; exact hP.1 v (hxv ▸ hvx)
  have hv_in_u : v ∈ outN P u := mem_outN.mpr huv
  have hcard_out : (outN P v).card + 1 ≤ (outN P u).card := by
    have h1 := Finset.card_le_card hout_sub
    rw [Finset.card_erase_of_mem hv_in_u] at h1
    have hpos : 0 < (outN P u).card := Finset.card_pos.mpr ⟨v, hv_in_u⟩
    omega
  have hin_sub : inN P u ⊆ (inN P v).erase u := by
    intro x hx
    have hxu : P x u := mem_inN.mp hx
    refine Finset.mem_erase.mpr ⟨?_, mem_inN.mpr (hP.2 x u v hxu huv)⟩
    intro hxu_eq; exact hP.1 u (hxu_eq ▸ hxu)
  have hu_in_v : u ∈ inN P v := mem_inN.mpr huv
  have hcard_in : (inN P u).card + 1 ≤ (inN P v).card := by
    have h1 := Finset.card_le_card hin_sub
    rw [Finset.card_erase_of_mem hu_in_v] at h1
    have hpos : 0 < (inN P v).card := Finset.card_pos.mpr ⟨u, hu_in_v⟩
    omega
  unfold posetScore
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : ((outN P v).card : ℝ) + 1 ≤ ((outN P u).card : ℝ) := by exact_mod_cast hcard_out
  have h2 : ((inN P u).card : ℝ) + 1 ≤ ((inN P v).card : ℝ) := by exact_mod_cast hcard_in
  linarith

/-- Every non-minimal element has a cover below it. -/
private lemma exists_cover_below {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → Prop} [DecidableRel P] (hP : IsStrictPoset P)
    {u : V} (hne : (outN P u).Nonempty) :
    ∃ v : V, IsCover P u v := by
  obtain ⟨v, hv_mem, hv_max⟩ :=
    Finset.exists_max_image (outN P u) (fun x => (outN P x).card) hne
  refine ⟨v, mem_outN.mp hv_mem, ?_⟩
  rintro x ⟨hux, hxv⟩
  have hx_mem : x ∈ outN P u := mem_outN.mpr hux
  have hsub : outN P v ⊆ (outN P x).erase v := by
    intro y hy
    have hvy : P v y := mem_outN.mp hy
    refine Finset.mem_erase.mpr ⟨?_, mem_outN.mpr (hP.2 x v y hxv hvy)⟩
    intro hyv; exact hP.1 v (hyv ▸ hvy)
  have hv_in_x : v ∈ outN P x := mem_outN.mpr hxv
  have hlt : (outN P v).card < (outN P x).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_in_x] at h1
    have hpos : 0 < (outN P x).card := Finset.card_pos.mpr ⟨v, hv_in_x⟩
    omega
  have hle := hv_max x hx_mem
  omega

/-- Every element has a maximal element above (or equal to) it. -/
private lemma exists_maximal_above {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → Prop} [DecidableRel P] (hP : IsStrictPoset P) (v : V) :
    ∃ u : V, (u = v ∨ P u v) ∧ inN P u = ∅ := by
  let S : Finset V := insert v (inN P v)
  have hne : S.Nonempty := ⟨v, Finset.mem_insert_self v _⟩
  obtain ⟨u, huS, hu_min⟩ := Finset.exists_min_image S (fun x => (inN P x).card) hne
  have huv : u = v ∨ P u v := by
    rcases Finset.mem_insert.mp huS with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (mem_inN.mp hmem)
  refine ⟨u, huv, ?_⟩
  by_contra hnonempty
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hnonempty
  have hwu : P w u := mem_inN.mp hw
  have hwS : w ∈ S := by
    rcases huv with rfl | huv'
    · exact Finset.mem_insert_of_mem (mem_inN.mpr hwu)
    · exact Finset.mem_insert_of_mem (mem_inN.mpr (hP.2 w u v hwu huv'))
  have hsub : inN P w ⊆ (inN P u).erase w := by
    intro x hx
    have hxw : P x w := mem_inN.mp hx
    refine Finset.mem_erase.mpr ⟨?_, mem_inN.mpr (hP.2 x w u hxw hwu)⟩
    intro hxw_eq; exact hP.1 w (hxw_eq ▸ hxw)
  have hlt : (inN P w).card < (inN P u).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw] at h1
    have hpos : 0 < (inN P u).card := Finset.card_pos.mpr ⟨w, hw⟩
    omega
  have hle := hu_min w hwS
  omega

/-- From any vertex `u`, build a cover-chain `L` starting at `u` and ending at a minimal element. -/
private lemma exists_cover_chain_from {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → Prop} [DecidableRel P] (hP : IsStrictPoset P) :
    ∀ n : ℕ, ∀ u : V, (outN P u).card = n →
      ∃ L : List V, L.head? = some u ∧
        (∃ w, L.getLast? = some w ∧ outN P w = ∅) ∧
        L.IsChain (IsCover P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hcard
    by_cases hempty : outN P u = ∅
    · exact ⟨[u], rfl, ⟨u, rfl, hempty⟩, by simp⟩
    · have hne : (outN P u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨v, hcov⟩ := exists_cover_below hP hne
      have hsub : outN P v ⊆ (outN P u).erase v := by
        intro x hx
        have hvx : P v x := mem_outN.mp hx
        refine Finset.mem_erase.mpr ⟨?_, mem_outN.mpr (hP.2 u v x hcov.1 hvx)⟩
        intro hxv; exact hP.1 v (hxv ▸ hvx)
      have hv_in_u : v ∈ outN P u := mem_outN.mpr hcov.1
      have hlt : (outN P v).card < n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv_in_u] at h1
        have hpos : 0 < (outN P u).card := Finset.card_pos.mpr ⟨v, hv_in_u⟩
        omega
      obtain ⟨L', hhead', ⟨w, hlast', hw_min⟩, hchain'⟩ := ih (outN P v).card hlt v rfl
      cases L' with
      | nil => simp at hhead'
      | cons a tail =>
        simp only [List.head?_cons, Option.some.injEq] at hhead'
        subst a
        refine ⟨u :: v :: tail, rfl, ⟨w, ?_, hw_min⟩, ?_⟩
        · simpa using hlast'
        · exact List.isChain_cons_cons.mpr ⟨hcov, hchain'⟩

/-- Score update when erasing one non-loop arc `(u, v)` from any relation `R`. -/
private lemma unweighted_score_eraseOne {V : Type*} [Fintype V] [DecidableEq V]
    {R : V → V → Prop} [DecidableRel R] {u v : V} (huv : R u v) (hne : u ≠ v) :
    let R' : V → V → Prop := fun a b => R a b ∧ ¬ (a = u ∧ b = v)
    (∀ x : V,
      posetScore R' (fun _ => 1) x =
        posetScore R (fun _ => 1) x - (if x = u then 1 else 0) + (if x = v then 1 else 0)) ∧
    posetEdgeCard R' + 1 = posetEdgeCard R := by
  classical
  intro R'
  have hout_eq : ∀ x : V, outN R' x = if x = u then (outN R u).erase v else outN R x := by
    intro x
    split_ifs with hxu
    · subst hxu; ext y; simp [R', mem_outN, and_comm]
    · ext y; simp [R', mem_outN, hxu]
  have hin_eq : ∀ x : V, inN R' x = if x = v then (inN R v).erase u else inN R x := by
    intro x
    split_ifs with hxv
    · subst hxv; ext y; simp [R', mem_inN, and_comm]
    · ext y; simp [R', mem_inN, hxv]
  have hv_in_u : v ∈ outN R u := mem_outN.mpr huv
  have hu_in_v : u ∈ inN R v := mem_inN.mpr huv
  constructor
  · intro x
    unfold posetScore
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hout_eq, hin_eq]
    by_cases hxu : x = u
    · subst hxu
      simp only [ite_true, hne, ite_false]
      rw [Finset.card_erase_of_mem hv_in_u, Nat.cast_sub (Finset.one_le_card.mpr ⟨v, hv_in_u⟩)]
      push_cast; ring
    · by_cases hxv : x = v
      · subst hxv
        simp only [hxu, ite_false, ite_true]
        rw [Finset.card_erase_of_mem hu_in_v, Nat.cast_sub (Finset.one_le_card.mpr ⟨u, hu_in_v⟩)]
        push_cast; ring
      · simp [hxu, hxv]
  · unfold posetEdgeCard
    have h1 : (∑ x : V, (outN R' x).card) =
        ((outN R u).erase v).card + ∑ x ∈ Finset.univ.erase u, (outN R x).card := by
      rw [← Finset.add_sum_erase Finset.univ (fun x => (outN R' x).card) (Finset.mem_univ u)]
      rw [hout_eq u, ite_eq_left rfl]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hout_eq x, ite_eq_right (Finset.mem_erase.mp hx).1]
    have h2 : (∑ x : V, (outN R x).card) =
        (outN R u).card + ∑ x ∈ Finset.univ.erase u, (outN R x).card :=
      (Finset.add_sum_erase Finset.univ (fun x => (outN R x).card) (Finset.mem_univ u)).symm
    rw [h1, h2, Finset.card_erase_of_mem hv_in_u]
    have hpos : 0 < (outN R u).card := Finset.card_pos.mpr ⟨v, hv_in_u⟩
    omega

/-- Score update when erasing two consecutive arcs `(a, b)` and `(b, c)` from a strict poset `P`. -/
private lemma unweighted_posetScore_eraseTwo {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → Prop} [DecidableRel P] (hP : IsStrictPoset P)
    {a b c : V} (hab : P a b) (hbc : P b c) :
    let P'' : V → V → Prop := fun x y => P x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = c)
    (∀ x : V,
      posetScore P'' (fun _ => 1) x =
        posetScore P (fun _ => 1) x - (if x = a then 1 else 0) + (if x = c then 1 else 0)) ∧
    posetEdgeCard P'' + 2 = posetEdgeCard P := by
  classical
  intro P''
  let P' : V → V → Prop := fun x y => P x y ∧ ¬ (x = a ∧ y = b)
  have hne_ab : a ≠ b := fun h => hP.1 a (h ▸ hab)
  have hne_bc : b ≠ c := fun h => hP.1 b (h ▸ hbc)
  have hbc' : P' b c := ⟨hbc, fun h => hne_ab h.1.symm⟩
  have h1 := unweighted_score_eraseOne hab hne_ab
  have h2 := unweighted_score_eraseOne (R := P') hbc' hne_bc
  have hP''_eq : P'' = fun x y => P' x y ∧ ¬ (x = b ∧ y = c) := by
    funext x y
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  constructor
  · intro x
    have hs1 := h1.1 x
    have hs2 := h2.1 x
    have heq : posetScore P'' (fun _ => 1) x =
        posetScore (fun x y => P' x y ∧ ¬ (x = b ∧ y = c)) (fun _ => 1) x := by
      unfold posetScore; simp only [hP''_eq]
    rw [heq, hs2, hs1]
    ring
  · have hc : posetEdgeCard P'' = posetEdgeCard (fun x y => P' x y ∧ ¬ (x = b ∧ y = c)) := by
      unfold posetEdgeCard; simp only [hP''_eq]
    rw [hc]; linarith [h1.2, h2.2]

/-- Helper for finite chain scan: given a sequence `f : Fin (k + 1) → ℝ` (`k ≥ 1`) with
    `0 ≤ f 0`, `f k ≤ 0`, and consecutive drop `2 ≤ f i - f (i + 1)`, one of the four
    cover-deletion patterns occurs along the chain. -/
private lemma chain_four_cases {k : ℕ} (hk : 1 ≤ k) (f : Fin (k + 1) → ℝ)
    (h0 : 0 ≤ f ⟨0, by omega⟩) (hlast : f ⟨k, by omega⟩ ≤ 0)
    (hdrop : ∀ i : Fin k, 2 ≤ f ⟨i.val, by omega⟩ - f ⟨i.val + 1, by omega⟩) :
    (∃ i : Fin k, 1 ≤ f ⟨i.val, by omega⟩ ∧ f ⟨i.val + 1, by omega⟩ ≤ -1) ∨
    (0 ≤ f ⟨0, by omega⟩ ∧ f ⟨0, by omega⟩ < 1 ∧ f ⟨1, by omega⟩ ≤ -1) ∨
    (-1 < f ⟨k, by omega⟩ ∧ f ⟨k, by omega⟩ ≤ 0 ∧ 1 ≤ f ⟨k - 1, by omega⟩) ∨
    (∃ i : ℕ, ∃ hi1 : 1 ≤ i, ∃ hik : i + 1 ≤ k,
      1 ≤ f ⟨i - 1, by omega⟩ ∧ -1 < f ⟨i, by omega⟩ ∧ f ⟨i, by omega⟩ < 1 ∧
      f ⟨i + 1, by omega⟩ ≤ -1) := by
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun j => 0 ≤ f j
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  let j := S.max' hSne
  have hj_mem : j ∈ S := Finset.max'_mem S hSne
  have hj_nn : 0 ≤ f j := (Finset.mem_filter.mp hj_mem).2
  have hj_le : j.val ≤ k := by have := j.isLt; omega
  by_cases hj_ge1 : 1 ≤ f j
  · -- Then `j.val < k` (since `f k ≤ 0 < 1 ≤ f j`)
    have hj_lt : j.val < k := by
      by_contra hge
      have hjk : j = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
      rw [hjk] at hj_ge1; linarith
    have hnext_neg : f ⟨j.val + 1, by omega⟩ < 0 := by
      by_contra hnn
      push Not at hnn
      have hmem : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnn⟩
      have hle := Finset.le_max' S _ hmem
      have : j.val + 1 ≤ j.val := hle
      omega
    by_cases hnext_le : f ⟨j.val + 1, by omega⟩ ≤ -1
    · exact Or.inl ⟨⟨j.val, hj_lt⟩, hj_ge1, hnext_le⟩
    · push Not at hnext_le
      by_cases hnext_last : j.val + 1 = k
      · right; right; left
        have h1 : (⟨k, by omega⟩ : Fin (k + 1)) = ⟨j.val + 1, by omega⟩ := Fin.ext hnext_last.symm
        have h2 : (⟨k - 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
        rw [h1, h2]
        exact ⟨hnext_le, hnext_neg.le, hj_ge1⟩
      · right; right; right
        have hlt2 : j.val + 2 ≤ k := by omega
        have hd2 := hdrop ⟨j.val + 1, by omega⟩
        refine ⟨j.val + 1, by omega, hlt2, ?_, hnext_le, by linarith, by linarith⟩
        simpa [Nat.add_sub_cancel] using hj_ge1
  · push Not at hj_ge1
    by_cases hj0 : j.val = 0
    · right; left
      have hj_eq0 : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq0] at hj_nn hj_ge1
      have hd0 := hdrop ⟨0, by omega⟩
      exact ⟨hj_nn, hj_ge1, by linarith⟩
    · have hj_ge : 1 ≤ j.val := by omega
      have hd_prev := hdrop ⟨j.val - 1, by omega⟩
      have hprev_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
      rw [hprev_eq] at hd_prev
      have hprev_ge1 : 1 ≤ f ⟨j.val - 1, by omega⟩ := by linarith
      by_cases hjk : j.val = k
      · right; right; left
        have hj_eqk : j = ⟨k, by omega⟩ := Fin.ext hjk
        rw [hj_eqk] at hj_nn hj_ge1
        have hprev_eqk : (⟨k - 1, by omega⟩ : Fin (k + 1)) = ⟨j.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hprev_eqk]
        exact ⟨by linarith, hlast, hprev_ge1⟩
      · right; right; right
        have hlt : j.val + 1 ≤ k := by omega
        have hd_next := hdrop ⟨j.val, by omega⟩
        refine ⟨j.val, hj_ge, hlt, hprev_ge1, by linarith, hj_ge1, by linarith⟩

/-- **Theorem 7.1 (Unweighted `FLOW-P` for All Posets & Arbitrary Real Monotone Shifts):**
    For every finite strict poset `(P, ≻)` and every `P`-monotone `z : V → ℝ`
    (`P u v → z v ≤ z u`), `|E(P)| ≤ ∑_v |h_P(v) + z_v|`.
    Proved by elementary TU-free induction on `|E(P)|`. -/
theorem unweighted_flow_P {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → Prop) [DecidableRel P] (hP : IsStrictPoset P)
    (z : V → ℝ) (hz : ∀ u v, P u v → z v ≤ z u) :
    (posetEdgeCard P : ℝ) ≤ ∑ v : V, |posetScore P (fun _ => 1) v + z v| := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ (P : V → V → Prop) [DecidableRel P],
      IsStrictPoset P → posetEdgeCard P = m →
      ∀ z : V → ℝ, (∀ u v, P u v → z v ≤ z u) →
        (m : ℝ) ≤ ∑ v : V, |posetScore P (fun _ => 1) v + z v| by
    exact hmain (posetEdgeCard P) P hP rfl z hz
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P _ hP hm z hz
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.cast_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · -- Step 1: Clamp maximal elements up to `y ≥ 0` and minimal elements down to `y ≤ 0`
      let h0 : V → ℝ := posetScore P (fun _ => 1)
      let z1 : V → ℝ := fun v => if inN P v = ∅ then max (z v) (-h0 v) else z v
      have hz1_mono : ∀ u v, P u v → z1 v ≤ z1 u := by
        intro u v huv
        have hv_nmax : inN P v ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨u, mem_inN.mpr huv⟩
        dsimp only [z1]
        rw [ite_eq_right hv_nmax]
        split_ifs
        · exact (hz u v huv).trans (le_max_left _ _)
        · exact hz u v huv
      have hz1_le : ∀ v, |h0 v + z1 v| ≤ |h0 v + z v| := by
        intro v
        dsimp only [z1]
        split_ifs
        · by_cases hneg : z v ≤ -h0 v
          · rw [max_eq_right hneg, add_neg_cancel, abs_zero]; exact abs_nonneg _
          · rw [max_eq_left (le_of_not_ge hneg)]
        · exact le_rfl
      let z2 : V → ℝ := fun v => if outN P v = ∅ then min (z1 v) (-h0 v) else z1 v
      have hz2_mono : ∀ u v, P u v → z2 v ≤ z2 u := by
        intro u v huv
        have hu_nmin : outN P u ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨v, mem_outN.mpr huv⟩
        dsimp only [z2]
        rw [ite_eq_right hu_nmin]
        split_ifs
        · exact (min_le_left _ _).trans (hz1_mono u v huv)
        · exact hz1_mono u v huv
      have hz2_le : ∀ v, |h0 v + z2 v| ≤ |h0 v + z1 v| := by
        intro v
        dsimp only [z2]
        split_ifs
        · by_cases hpos : -h0 v ≤ z1 v
          · rw [min_eq_right hpos, add_neg_cancel, abs_zero]; exact abs_nonneg _
          · rw [min_eq_left (le_of_not_ge hpos)]
        · exact le_rfl
      have hclamp_sum : (∑ v : V, |h0 v + z2 v|) ≤ ∑ v : V, |h0 v + z v| :=
        Finset.sum_le_sum fun v _ => (hz2_le v).trans (hz1_le v)
      suffices hgoal : (m : ℝ) ≤ ∑ v : V, |h0 v + z2 v| from hgoal.trans hclamp_sum
      -- Step 2: Find a nonempty cover-chain from a maximal element to a minimal element
      have hex_arc : ∃ a b : V, P a b := by
        have hpos : 0 < posetEdgeCard P := by omega
        unfold posetEdgeCard at hpos
        obtain ⟨a, _, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha_pos)
        exact ⟨a, b, mem_outN.mp hb⟩
      obtain ⟨a0, b0, hab0⟩ := hex_arc
      obtain ⟨u0, hu0_rel, hu0_max⟩ := exists_maximal_above hP a0
      have hu0_nmin : (outN P u0).Nonempty := by
        rcases hu0_rel with rfl | hu0a
        · exact ⟨b0, mem_outN.mpr hab0⟩
        · exact ⟨b0, mem_outN.mpr (hP.2 u0 a0 b0 hu0a hab0)⟩
      obtain ⟨L, hhead, ⟨w0, hlast, hw0_min⟩, hchain⟩ :=
        exists_cover_chain_from hP (outN P u0).card u0 rfl
      have hlen_ge2 : 2 ≤ L.length := by
        cases L with
        | nil => simp at hhead
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst x
          cases xs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst w0
            exact absurd hw0_min (Finset.nonempty_iff_ne_empty.mp hu0_nmin)
          | cons _ _ => simp
      let k : ℕ := L.length - 1
      have hk1 : 1 ≤ k := by omega
      have hLk : k + 1 = L.length := by omega
      let c : Fin (k + 1) → V := fun i => L[i.val]'(by omega)
      have hc0 : c ⟨0, by omega⟩ = u0 := by
        cases L with
        | nil => simp at hhead
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          exact hhead
      have hck : c ⟨k, by omega⟩ = w0 := by
        have hl : L.getLast? = L[L.length - 1]? := List.getLast?_eq_getElem?
        rw [hlast] at hl
        have hidx : L[k]'(by omega) = w0 := by
          have : L[k]? = some (L[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
          rw [this] at hl
          exact Option.some.inj hl.symm
        exact hidx
      have hcov_step : ∀ i : Fin k, IsCover P (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩) := by
        intro i
        have hpw := List.isChain_iff_getElem.mp hchain
        exact hpw i.val (by omega)
      let y : V → ℝ := fun v => h0 v + z2 v
      have hy_u0 : 0 ≤ y u0 := by
        have hu0_ne_empty : outN P u0 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hu0_nmin
        dsimp only [y, z2, z1]
        rw [ite_eq_right hu0_ne_empty, ite_eq_left hu0_max]
        linarith [le_max_right (z u0) (-h0 u0)]
      have hy_w0 : y w0 ≤ 0 := by
        dsimp only [y, z2]
        rw [ite_eq_left hw0_min]
        linarith [min_le_right (z1 w0) (-h0 w0)]
      have hdrop : ∀ i : Fin k,
          2 ≤ y (c ⟨i.val, by omega⟩) - y (c ⟨i.val + 1, by omega⟩) := by
        intro i
        have huv : P (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩) := (hcov_step i).1
        have hs := unweighted_posetScore_diff_ge_two hP huv
        have hz_le := hz2_mono _ _ huv
        dsimp only [y, h0]
        linarith
      -- Apply the four exhaustive cases to `y ∘ c`
      have h0_c : 0 ≤ (y ∘ c) ⟨0, by omega⟩ := by change 0 ≤ y (c ⟨0, by omega⟩); rw [hc0]; exact hy_u0
      have hk_c : (y ∘ c) ⟨k, by omega⟩ ≤ 0 := by change y (c ⟨k, by omega⟩) ≤ 0; rw [hck]; exact hy_w0
      rcases chain_four_cases hk1 (y ∘ c) h0_c hk_c hdrop with
        ⟨i, hy1, hy2⟩ | ⟨_, _, hy1⟩ | ⟨_, _, hy_prev⟩ | ⟨i, hi1, hik, hy_prev, hy_gt, hy_lt, hy_next⟩
      · -- Case (iv): adjacent `y(u) ≥ 1`, `y(v) ≤ -1` → delete cover `(u, v)`, keep `z2`
        let u := c ⟨i.val, by omega⟩
        let v := c ⟨i.val + 1, by omega⟩
        have hcov : IsCover P u v := hcov_step i
        have huv_ne : u ≠ v := fun h => hP.1 u (by rw [← h] at hcov; exact hcov.1)
        let P' : V → V → Prop := fun a b => P a b ∧ ¬ (a = u ∧ b = v)
        have hP' := isStrictPoset_eraseCover hP hcov
        have hupd := unweighted_score_eraseOne hcov.1 huv_ne
        have hcard_upd : posetEdgeCard P' + 1 = posetEdgeCard P := hupd.2
        have hm' : posetEdgeCard P' < m := by omega
        have hIH := ih (posetEdgeCard P') hm' P' hP' rfl z2 (fun a b hab => hz2_mono a b hab.1)
        have hdiff : (∑ x : V, |posetScore P' (fun _ => 1) x + z2 x|) + 2 =
            ∑ x : V, |y x| := by
          have hpt : ∀ x : V,
              |posetScore P' (fun _ => 1) x + z2 x| + (if x = u then 1 else 0) + (if x = v then 1 else 0) =
              |y x| := by
            intro x
            have hsx : posetScore P' (fun _ => 1) x =
                posetScore P (fun _ => 1) x - (if x = u then 1 else 0) + (if x = v then 1 else 0) :=
              hupd.1 x
            rw [hsx]
            by_cases hxu : x = u
            · rw [hxu]
              simp only [ite_true, huv_ne, ite_false, add_zero]
              have hyu : (1 : ℝ) ≤ y u := hy1
              have heq_y : posetScore P (fun _ => 1) u - 1 + z2 u = y u - 1 := by
                dsimp only [y, h0]; ring
              rw [heq_y, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
            · by_cases hxv : x = v
              · rw [hxv]
                simp only [huv_ne.symm, ite_false, ite_true, sub_zero, add_zero]
                have hyv : y v ≤ -1 := hy2
                have heq_y : posetScore P (fun _ => 1) v + 1 + z2 v = y v + 1 := by
                  dsimp only [y, h0]; ring
                rw [heq_y, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
              · simp [hxu, hxv, y, h0]
          have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt x
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
          linarith
        have hcast : ((posetEdgeCard P' : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast (by omega : posetEdgeCard P' + 1 = m)
        linarith
      · -- Case (i): `0 ≤ y(u0) < 1`, `y(u1) ≤ -1` → delete cover `(u0, u1)`, shift `z2(u0) += 1`
        let u := c ⟨0, by omega⟩
        let v := c ⟨1, by omega⟩
        have hcov : IsCover P u v := hcov_step ⟨0, by omega⟩
        have huv_ne : u ≠ v := fun h => hP.1 u (by rw [← h] at hcov; exact hcov.1)
        let P' : V → V → Prop := fun a b => P a b ∧ ¬ (a = u ∧ b = v)
        have hP' := isStrictPoset_eraseCover hP hcov
        have hupd := unweighted_score_eraseOne hcov.1 huv_ne
        have hcard_upd : posetEdgeCard P' + 1 = posetEdgeCard P := hupd.2
        let z' : V → ℝ := fun x => if x = u then z2 u + 1 else z2 x
        have hz'_mono : ∀ a b, P' a b → z' b ≤ z' a := by
          intro a b hab
          have hb_ne : b ≠ u := by
            intro hbu
            have hpau : P a u := hbu ▸ hab.1
            have : a ∈ inN P u0 := by rw [← hc0]; exact mem_inN.mpr hpau
            rw [hu0_max] at this; exact Finset.notMem_empty _ this
          dsimp only [z']
          rw [ite_eq_right hb_ne]
          split_ifs with hau
          · rw [hau] at hab; linarith [hz2_mono u b hab.1]
          · exact hz2_mono a b hab.1
        have hm' : posetEdgeCard P' < m := by omega
        have hIH := ih (posetEdgeCard P') hm' P' hP' rfl z' hz'_mono
        have hdiff : (∑ x : V, |posetScore P' (fun _ => 1) x + z' x|) + 1 =
            ∑ x : V, |y x| := by
          have hpt : ∀ x : V,
              |posetScore P' (fun _ => 1) x + z' x| + (if x = v then 1 else 0) = |y x| := by
            intro x
            have hsx : posetScore P' (fun _ => 1) x =
                posetScore P (fun _ => 1) x - (if x = u then 1 else 0) + (if x = v then 1 else 0) :=
              hupd.1 x
            rw [hsx]
            dsimp only [z']
            by_cases hxu : x = u
            · rw [hxu]
              simp only [ite_true, huv_ne, ite_false, add_zero]
              congr 1; dsimp only [y, h0]; ring
            · by_cases hxv : x = v
              · rw [hxv]
                simp only [huv_ne.symm, ite_false, ite_true, sub_zero]
                have hyv : y v ≤ -1 := hy1
                have heq_y : posetScore P (fun _ => 1) v + 1 + z2 v = y v + 1 := by
                  dsimp only [y, h0]; ring
                rw [heq_y, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
              · simp [hxu, hxv, y, h0]
          have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt x
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
          exact hsum
        have hcast : ((posetEdgeCard P' : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast (by omega : posetEdgeCard P' + 1 = m)
        linarith
      · -- Case (ii): `1 ≤ y(u_{k-1})`, `-1 < y(w0) ≤ 0` → delete cover `(u_{k-1}, w0)`, shift `z2(w0) -= 1`
        let u := c ⟨k - 1, by omega⟩
        let v := c ⟨k, by omega⟩
        have hcov : IsCover P u v := by
          have hc' := hcov_step ⟨k - 1, by omega⟩
          have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
          simpa only [hidx] using hc'
        have huv_ne : u ≠ v := fun h => hP.1 u (by rw [← h] at hcov; exact hcov.1)
        let P' : V → V → Prop := fun a b => P a b ∧ ¬ (a = u ∧ b = v)
        have hP' := isStrictPoset_eraseCover hP hcov
        have hupd := unweighted_score_eraseOne hcov.1 huv_ne
        have hcard_upd : posetEdgeCard P' + 1 = posetEdgeCard P := hupd.2
        let z' : V → ℝ := fun x => if x = v then z2 v - 1 else z2 x
        have hz'_mono : ∀ a b, P' a b → z' b ≤ z' a := by
          intro a b hab
          have ha_ne : a ≠ v := by
            intro hav
            have hpvb : P v b := hav ▸ hab.1
            have : b ∈ outN P w0 := by rw [← hck]; exact mem_outN.mpr hpvb
            rw [hw0_min] at this; exact Finset.notMem_empty _ this
          dsimp only [z']
          rw [ite_eq_right ha_ne]
          split_ifs with hbv
          · rw [hbv] at hab; linarith [hz2_mono a v hab.1]
          · exact hz2_mono a b hab.1
        have hm' : posetEdgeCard P' < m := by omega
        have hIH := ih (posetEdgeCard P') hm' P' hP' rfl z' hz'_mono
        have hdiff : (∑ x : V, |posetScore P' (fun _ => 1) x + z' x|) + 1 =
            ∑ x : V, |y x| := by
          have hpt : ∀ x : V,
              |posetScore P' (fun _ => 1) x + z' x| + (if x = u then 1 else 0) = |y x| := by
            intro x
            have hsx : posetScore P' (fun _ => 1) x =
                posetScore P (fun _ => 1) x - (if x = u then 1 else 0) + (if x = v then 1 else 0) :=
              hupd.1 x
            rw [hsx]
            dsimp only [z']
            by_cases hxu : x = u
            · rw [hxu]
              simp only [ite_true, huv_ne, ite_false, add_zero]
              have hyu : (1 : ℝ) ≤ y u := hy_prev
              have heq_y : posetScore P (fun _ => 1) u - 1 + z2 u = y u - 1 := by
                dsimp only [y, h0]; ring
              rw [heq_y, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
            · by_cases hxv : x = v
              · rw [hxv]
                simp only [huv_ne.symm, ite_false, ite_true, sub_zero, add_zero]
                congr 1; dsimp only [y, h0]; ring
              · simp [hxu, hxv, y, h0]
          have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt x
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
          exact hsum
        have hcast : ((posetEdgeCard P' : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast (by omega : posetEdgeCard P' + 1 = m)
        linarith
      · -- Case (iii): interior `i`, `1 ≤ y(a)`, `y(c) ≤ -1` → delete both covers `(a,b)` & `(b,c)`, keep `z2`
        let a := c ⟨i - 1, by omega⟩
        let b := c ⟨i, by omega⟩
        let d := c ⟨i + 1, by omega⟩
        have hcov1 : IsCover P a b := by
          have hc' := hcov_step ⟨i - 1, by omega⟩
          have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
          simpa only [hidx] using hc'
        have hcov2 : IsCover P b d := hcov_step ⟨i, by omega⟩
        have had_ne : a ≠ d := fun h => hP.1 a (by rw [← h] at hcov2; exact hP.2 a b a hcov1.1 hcov2.1)
        let P'' : V → V → Prop := fun x y => P x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = d)
        have hP'' := isStrictPoset_eraseTwoCovers hP hcov1 hcov2
        have hupd := unweighted_posetScore_eraseTwo hP hcov1.1 hcov2.1
        have hcard_upd : posetEdgeCard P'' + 2 = posetEdgeCard P := hupd.2
        have hm'' : posetEdgeCard P'' < m := by omega
        have hIH := ih (posetEdgeCard P'') hm'' P'' hP'' rfl z2 (fun x y hxy => hz2_mono x y hxy.1)
        have hdiff : (∑ x : V, |posetScore P'' (fun _ => 1) x + z2 x|) + 2 =
            ∑ x : V, |y x| := by
          have hpt : ∀ x : V,
              |posetScore P'' (fun _ => 1) x + z2 x| + (if x = a then 1 else 0) + (if x = d then 1 else 0) =
              |y x| := by
            intro x
            have hsx : posetScore P'' (fun _ => 1) x =
                posetScore P (fun _ => 1) x - (if x = a then 1 else 0) + (if x = d then 1 else 0) :=
              hupd.1 x
            rw [hsx]
            by_cases hxa : x = a
            · rw [hxa]
              simp only [ite_true, had_ne, ite_false, add_zero]
              have hya : (1 : ℝ) ≤ y a := hy_prev
              have heq_y : posetScore P (fun _ => 1) a - 1 + z2 a = y a - 1 := by
                dsimp only [y, h0]; ring
              rw [heq_y, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
            · by_cases hxd : x = d
              · rw [hxd]
                simp only [had_ne.symm, ite_false, ite_true, sub_zero, add_zero]
                have hyd : y d ≤ -1 := hy_next
                have heq_y : posetScore P (fun _ => 1) d + 1 + z2 d = y d + 1 := by
                  dsimp only [y, h0]; ring
                rw [heq_y, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
              · simp [hxa, hxd, y, h0]
          have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt x
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
          linarith
        have hcast : ((posetEdgeCard P'' : ℕ) : ℝ) + 2 = (m : ℝ) := by
          exact_mod_cast (by omega : posetEdgeCard P'' + 2 = m)
        linarith

/-- Integer-weight lift of `unweighted_flow_P` via antichain blowup. -/
private lemma nat_weighted_flow_P {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → Prop) [DecidableRel P] (hP : IsStrictPoset P)
    (N : V → ℕ) (z : V → ℝ) (hz : ∀ u v, P u v → z v ≤ z u) :
    posetEdgeWeight P (fun v => (N v : ℝ)) ≤
      ∑ v : V, (N v : ℝ) * |posetScore P (fun u => (N u : ℝ)) v + z v| := by
  classical
  let W := Σ v : V, Fin (N v)
  let Q : W → W → Prop := fun a b => P a.1 b.1
  have hQ : IsStrictPoset Q := ⟨fun a => hP.1 a.1, fun a b c hab hbc => hP.2 a.1 b.1 c.1 hab hbc⟩
  let zQ : W → ℝ := fun a => z a.1
  have hzQ : ∀ a b, Q a b → zQ b ≤ zQ a := fun a b hab => hz a.1 b.1 hab
  have hbase := unweighted_flow_P Q hQ zQ hzQ
  -- Compute `posetEdgeCard Q` and `posetScore Q 1` in terms of `N`
  have houtQ : ∀ a : W, ((outN Q a).card : ℝ) = ∑ u ∈ outN P a.1, (N u : ℝ) := by
    intro a
    have hbij : (outN Q a).card = ∑ u ∈ outN P a.1, N u := by
      have heq : outN Q a = (outN P a.1).sigma (fun u => (Finset.univ : Finset (Fin (N u)))) := by
        ext ⟨u, j⟩
        rw [mem_outN, Finset.mem_sigma]
        simp [Q, mem_outN]
      rw [heq, Finset.card_sigma]
      simp
    exact_mod_cast hbij
  have hinQ : ∀ a : W, ((inN Q a).card : ℝ) = ∑ u ∈ inN P a.1, (N u : ℝ) := by
    intro a
    have hbij : (inN Q a).card = ∑ u ∈ inN P a.1, N u := by
      have heq : inN Q a = (inN P a.1).sigma (fun u => (Finset.univ : Finset (Fin (N u)))) := by
        ext ⟨u, j⟩
        rw [mem_inN, Finset.mem_sigma]
        simp [Q, mem_inN]
      rw [heq, Finset.card_sigma]
      simp
    exact_mod_cast hbij
  have hscoreQ : ∀ a : W, posetScore Q (fun _ => 1) a = posetScore P (fun u => (N u : ℝ)) a.1 := by
    intro a
    unfold posetScore
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, houtQ, hinQ]
  have hedgeQ : (posetEdgeCard Q : ℝ) = posetEdgeWeight P (fun v => (N v : ℝ)) := by
    unfold posetEdgeCard posetEdgeWeight
    push_cast
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [houtQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
  have hrhsQ : (∑ a : W, |posetScore Q (fun _ => 1) a + zQ a|) =
      ∑ v : V, (N v : ℝ) * |posetScore P (fun u => (N u : ℝ)) v + z v| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [hscoreQ, zQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- **Theorem 7.1 (`FLOW-P`, Weighted Monotone-Shift Linial–Shoshani for All Posets):**
    For EVERY finite strict poset `(P, ≻)`, EVERY nonnegative weight `w : V → ℝ`,
    and EVERY `P`-monotone function `z : V → ℝ` (`P u v → z v ≤ z u`),
    `e_P(w) ≤ ∑_{v ∈ V} w_v |h_P(v) + z_v|`. -/
theorem weighted_flow_P {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → Prop) [DecidableRel P] (hP : IsStrictPoset P)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (z : V → ℝ) (hz : ∀ u v, P u v → z v ≤ z u) :
    posetEdgeWeight P w ≤ ∑ v : V, w v * |posetScore P w v + z v| := by
  -- Approximate `w` by `w_M(v) = ⌊M * w v⌋ / M` and pass to `M → ∞`.
  let n : ℕ := Fintype.card V
  let Wsum : ℝ := ∑ v : V, w v
  let Zmax : ℝ := ∑ v : V, |z v|
  let C : ℝ := 2 * (n : ℝ) * Wsum + (n : ℝ) * (n : ℝ) + (n : ℝ) * Zmax + (n : ℝ) * (n : ℝ) * Wsum + 1
  have hC_pos : 0 < C := by
    have hW : 0 ≤ Wsum := Finset.sum_nonneg fun v _ => hw v
    have hZ : 0 ≤ Zmax := Finset.sum_nonneg fun v _ => abs_nonneg _
    positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos hC_pos hε) hM.le
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos_r
  let N : V → ℕ := fun v => Nat.floor ((M : ℝ) * w v)
  let w' : V → ℝ := fun v => (N v : ℝ) / (M : ℝ)
  have hw'_le : ∀ v, w' v ≤ w v := by
    intro v
    rw [div_le_iff₀ hM_pos_r, mul_comm]
    exact Nat.floor_le (mul_nonneg hM_pos_r.le (hw v))
  have hw'_ge : ∀ v, w v - 1 / (M : ℝ) ≤ w' v := by
    intro v
    have hlt := Nat.lt_floor_add_one ((M : ℝ) * w v)
    have : (M : ℝ) * w v - 1 ≤ (N v : ℝ) := by linarith
    calc w v - 1 / (M : ℝ) = ((M : ℝ) * w v - 1) / (M : ℝ) := by field_simp
      _ ≤ (N v : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right this hM_pos_r.le
  have hw'_nn : ∀ v, 0 ≤ w' v := fun v => div_nonneg (Nat.cast_nonneg _) hM_pos_r.le
  -- Apply `nat_weighted_flow_P` with `z_scaled = M * z` and divide by `M^2`
  have hnat := nat_weighted_flow_P P hP N (fun v => (M : ℝ) * z v)
    (fun u v huv => mul_le_mul_of_nonneg_left (hz u v huv) hM_pos_r.le)
  have hscaled : posetEdgeWeight P w' ≤ ∑ v : V, w' v * |posetScore P w' v + z v| := by
    have hlhs : posetEdgeWeight P (fun v => (N v : ℝ)) = (M : ℝ) ^ 2 * posetEdgeWeight P w' := by
      unfold posetEdgeWeight
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [w']; field_simp
    have hrhs : (∑ v : V, (N v : ℝ) * |posetScore P (fun u => (N u : ℝ)) v + (M : ℝ) * z v|) =
        (M : ℝ) ^ 2 * ∑ v : V, w' v * |posetScore P w' v + z v| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsc : posetScore P (fun u => (N u : ℝ)) v = (M : ℝ) * posetScore P w' v := by
        unfold posetScore
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_ <;> (dsimp only [w']; field_simp)
      rw [hsc, ← mul_add, abs_mul, abs_of_pos hM_pos_r]
      dsimp only [w']; field_simp
    rw [hlhs, hrhs] at hnat
    exact le_of_mul_le_mul_left hnat (sq_pos_of_pos hM_pos_r)
  -- Bound `posetEdgeWeight P w - posetEdgeWeight P w'`
  have hdiff_e : posetEdgeWeight P w - posetEdgeWeight P w' ≤ (2 * (n : ℝ) * Wsum) / (M : ℝ) := by
    unfold posetEdgeWeight
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ u : V, (∑ v ∈ outN P u, w u * w v) - (∑ v ∈ outN P u, w' u * w' v) ≤
        ((n : ℝ) * w u + Wsum) / (M : ℝ) := by
      intro u
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ v ∈ outN P u, w u * w v - w' u * w' v ≤ (w u + w v) / (M : ℝ) := by
        intro v _
        have h1 : w u * w v - w' u * w' v = (w u - w' u) * w v + w' u * (w v - w' v) := by ring
        have hdu : w u - w' u ≤ 1 / (M : ℝ) := by linarith [hw'_ge u]
        have hdv : w v - w' v ≤ 1 / (M : ℝ) := by linarith [hw'_ge v]
        rw [h1]
        have ha : (w u - w' u) * w v ≤ (1 / (M : ℝ)) * w v :=
          mul_le_mul_of_nonneg_right hdu (hw v)
        have hb : w' u * (w v - w' v) ≤ w u * (1 / (M : ℝ)) := by
          calc w' u * (w v - w' v) ≤ w' u * (1 / (M : ℝ)) :=
                mul_le_mul_of_nonneg_left hdv (hw'_nn u)
            _ ≤ w u * (1 / (M : ℝ)) :=
                mul_le_mul_of_nonneg_right (hw'_le u) (div_nonneg zero_le_one hM_pos_r.le)
        linarith [show (1 / (M : ℝ)) * w v + w u * (1 / (M : ℝ)) = (w u + w v) / (M : ℝ) by ring]
      calc ∑ v ∈ outN P u, (w u * w v - w' u * w' v)
          ≤ ∑ v ∈ outN P u, (w u + w v) / (M : ℝ) := Finset.sum_le_sum hterm
        _ ≤ ∑ v : V, (w u + w v) / (M : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun v =>
              div_nonneg (add_nonneg (hw u) (hw v)) hM_pos_r.le
        _ = ((n : ℝ) * w u + Wsum) / (M : ℝ) := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, Wsum]
    calc ∑ u : V, ((∑ v ∈ outN P u, w u * w v) - ∑ v ∈ outN P u, w' u * w' v)
        ≤ ∑ u : V, ((n : ℝ) * w u + Wsum) / (M : ℝ) := Finset.sum_le_sum fun u _ => hpt u
      _ = (2 * (n : ℝ) * Wsum) / (M : ℝ) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, Wsum]
          ring
  -- Bound `∑ w' |h' + z| - ∑ w |h + z|`
  have hdiff_s : (∑ v : V, w' v * |posetScore P w' v + z v|) -
      (∑ v : V, w v * |posetScore P w v + z v|) ≤ ((n : ℝ) * Wsum) / (M : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ v : V, w' v * |posetScore P w' v + z v| - w v * |posetScore P w v + z v| ≤
        w v * ((n : ℝ) / (M : ℝ)) := by
      intro v
      have hsc_diff : |posetScore P w' v - posetScore P w v| ≤ (n : ℝ) / (M : ℝ) := by
        have h1 : posetScore P w' v - posetScore P w v =
            (∑ u ∈ outN P v, (w' u - w u)) - ∑ u ∈ inN P v, (w' u - w u) := by
          unfold posetScore; simp only [Finset.sum_sub_distrib]; ring
        have htri : |posetScore P w' v - posetScore P w v| ≤
            ∑ u ∈ outN P v, |w' u - w u| + ∑ u ∈ inN P v, |w' u - w u| := by
          rw [h1]
          calc |(∑ u ∈ outN P v, (w' u - w u)) - ∑ u ∈ inN P v, (w' u - w u)|
              ≤ |∑ u ∈ outN P v, (w' u - w u)| + |∑ u ∈ inN P v, (w' u - w u)| :=
                abs_sub _ _
            _ ≤ (∑ u ∈ outN P v, |w' u - w u|) + ∑ u ∈ inN P v, |w' u - w u| :=
                add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        have hdisj : Disjoint (outN P v) (inN P v) := by
          rw [Finset.disjoint_left]
          intro u hu hi
          exact isStrictPoset_asym hP (mem_outN.mp hu) (mem_inN.mp hi)
        have hcomb : (∑ u ∈ outN P v, |w' u - w u|) + ∑ u ∈ inN P v, |w' u - w u| =
            ∑ u ∈ outN P v ∪ inN P v, |w' u - w u| :=
          (Finset.sum_union hdisj).symm
        have habs : ∀ u : V, |w' u - w u| ≤ 1 / (M : ℝ) := by
          intro u
          rw [abs_le]
          constructor <;> linarith [hw'_le u, hw'_ge u]
        calc |posetScore P w' v - posetScore P w v|
            ≤ ∑ u ∈ outN P v ∪ inN P v, |w' u - w u| := htri.trans_eq hcomb
          _ ≤ ∑ u : V, (1 / (M : ℝ)) := by
              calc ∑ u ∈ outN P v ∪ inN P v, |w' u - w u|
                  ≤ ∑ u ∈ outN P v ∪ inN P v, (1 / (M : ℝ)) := Finset.sum_le_sum fun u _ => habs u
                _ ≤ ∑ u : V, (1 / (M : ℝ)) :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ => div_nonneg zero_le_one hM_pos_r.le
          _ = (n : ℝ) / (M : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]; ring
      have habs_le : |posetScore P w' v + z v| ≤ |posetScore P w v + z v| + (n : ℝ) / (M : ℝ) := by
        have htri := abs_add_le (posetScore P w v + z v) (posetScore P w' v - posetScore P w v)
        have heq : (posetScore P w v + z v) + (posetScore P w' v - posetScore P w v) =
            posetScore P w' v + z v := by ring
        rw [heq] at htri
        linarith
      calc w' v * |posetScore P w' v + z v| - w v * |posetScore P w v + z v|
          ≤ w v * |posetScore P w' v + z v| - w v * |posetScore P w v + z v| := by
            linarith [mul_le_mul_of_nonneg_right (hw'_le v) (abs_nonneg (posetScore P w' v + z v))]
        _ = w v * (|posetScore P w' v + z v| - |posetScore P w v + z v|) := by ring
        _ ≤ w v * ((n : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (hw v)
    calc ∑ v : V, (w' v * |posetScore P w' v + z v| - w v * |posetScore P w v + z v|)
        ≤ ∑ v : V, w v * ((n : ℝ) / (M : ℝ)) := Finset.sum_le_sum fun v _ => hpt v
      _ = ((n : ℝ) * Wsum) / (M : ℝ) := by
          rw [← Finset.sum_mul]; dsimp only [Wsum]; ring
  have hC_ge : (2 * (n : ℝ) * Wsum + (n : ℝ) * Wsum) / (M : ℝ) ≤ ε := by
    have hnum : 2 * (n : ℝ) * Wsum + (n : ℝ) * Wsum ≤ C := by
      have hW : 0 ≤ Wsum := Finset.sum_nonneg fun v _ => hw v
      have hZ : 0 ≤ Zmax := Finset.sum_nonneg fun v _ => abs_nonneg _
      have hn_le : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
        have : (n : ℕ) ≤ n * n := Nat.le_mul_self n
        exact_mod_cast this
      have hnw : (n : ℝ) * Wsum ≤ (n : ℝ) * (n : ℝ) * Wsum :=
        mul_le_mul_of_nonneg_right hn_le hW
      dsimp only [C]
      nlinarith
    have hCM : C / (M : ℝ) ≤ ε := by
      rw [div_le_iff₀ hM_pos_r]
      have h1 := (div_lt_iff₀ hε).mp hM
      linarith
    exact (div_le_div_of_nonneg_right hnum hM_pos_r.le).trans hCM
  have hdiv_add : (2 * (n : ℝ) * Wsum) / (M : ℝ) + ((n : ℝ) * Wsum) / (M : ℝ) =
      (2 * (n : ℝ) * Wsum + (n : ℝ) * Wsum) / (M : ℝ) := by ring
  linarith

/-! ### Part B: Theorem 7.5 — Weighted BCCT Contraction & Weighted Saturated Balanced Conjecture E -/

/-- Oriented graph predicate (irreflexive and asymmetric). -/
def IsOrientedRel {V : Type*} (D : V → V → Prop) : Prop :=
  (∀ v, ¬ D v v) ∧ (∀ u v, D u v → ¬ D v u)

/-- Oriented supergraph (extension) `H ⊇ G`. -/
def IsExtension {V : Type*} (G H : V → V → Prop) : Prop :=
  IsOrientedRel H ∧ ∀ u v, G u v → H u v

/-- Closed out-neighborhood `H_v = N^+_H[v] = {v} ∪ N^+_H(v)`. -/
def closedOutN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) : Finset V :=
  insert v (outN D v)

/-- Closed in-neighborhood `N^-_G[v] = {v} ∪ N^-_G(v)`. -/
def closedInN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) : Finset V :=
  insert v (inN D v)

/-- Closed `G`-out-expansion `X^+ = X ∪ N^+_G(X)`. -/
def plusG {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (X : Finset V) : Finset V :=
  X ∪ X.biUnion (outN G)

/-- Weighted `G`-boundary expansion `b_w(X) = w(X^+ \ X)`. -/
def expW {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ x ∈ plusG G X \ X, w x

/-- Weighted total expansion `Φ_w(H) = ∑_v w_v b_w(H_v)`. -/
def phiW {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H] (w : V → ℝ) : ℝ :=
  ∑ v : V, w v * expW G w (closedOutN H v)

/-- BCCT residual set `R_v = ⋂_{u ∈ N^-_G[v]} H_u`. -/
def residualSet {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H] (v : V) : Finset V :=
  Finset.univ.filter fun x => ∀ u : V, u ∈ closedInN G v → x ∈ closedOutN H u

/-- Weighted residual total expansion `Φ_w(R) = ∑_v w_v b_w(R_v)`. -/
def phiW_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H] (w : V → ℝ) : ℝ :=
  ∑ v : V, w v * expW G w (residualSet G H v)

/-- `w`-saturation: no oriented extension `H' ⊇ H` decreases `Φ_w`. -/
def IsWSaturated {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H] (w : V → ℝ) : Prop :=
  ∀ (H' : V → V → Prop) [DecidableRel H'], IsExtension H H' → phiW G H w ≤ phiW G H' w

private lemma mem_closedOutN {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {v x : V} :
    x ∈ closedOutN D v ↔ x = v ∨ D v x := by
  simp [closedOutN, mem_outN]

private lemma mem_closedInN {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {v u : V} :
    u ∈ closedInN D v ↔ u = v ∨ D u v := by
  simp [closedInN, mem_inN]

private lemma mem_plusG {V : Type*} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] {X : Finset V} {y : V} :
    y ∈ plusG G X ↔ y ∈ X ∨ ∃ x ∈ X, G x y := by
  simp [plusG, mem_outN]

private lemma subset_plusG {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (X : Finset V) :
    X ⊆ plusG G X :=
  Finset.subset_union_left

private lemma expW_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (w : V → ℝ) (X : Finset V) :
    expW G w X = (∑ x ∈ plusG G X, w x) - ∑ x ∈ X, w x := by
  unfold expW
  have h := Finset.sum_sdiff (f := w) (subset_plusG G X)
  linarith

private lemma plusG_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (X Y : Finset V) :
    plusG G (X ∪ Y) = plusG G X ∪ plusG G Y := by
  ext y
  simp only [mem_plusG, Finset.mem_union]
  constructor
  · rintro ((hx | hy) | ⟨x, hx | hy, hG⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hy)
    · exact Or.inl (Or.inr ⟨x, hx, hG⟩)
    · exact Or.inr (Or.inr ⟨x, hy, hG⟩)
  · rintro ((hx | ⟨x, hx, hG⟩) | (hy | ⟨x, hy, hG⟩))
    · exact Or.inl (Or.inl hx)
    · exact Or.inr ⟨x, Or.inl hx, hG⟩
    · exact Or.inl (Or.inr hy)
    · exact Or.inr ⟨x, Or.inr hy, hG⟩

/-- Submodularity of `b_w(X) = w(X^+ \ X)` for nonnegative weights `w ≥ 0`. -/
lemma expW_submodular {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (X Y : Finset V) :
    expW G w (X ∩ Y) + expW G w (X ∪ Y) ≤ expW G w X + expW G w Y := by
  rw [expW_eq_sub, expW_eq_sub, expW_eq_sub, expW_eq_sub]
  have hXY : (∑ x ∈ X ∩ Y, w x) + ∑ x ∈ X ∪ Y, w x = (∑ x ∈ X, w x) + ∑ x ∈ Y, w x := by
    rw [add_comm]; exact Finset.sum_union_inter
  have hunion : plusG G (X ∪ Y) = plusG G X ∪ plusG G Y := plusG_union G X Y
  have hinter : plusG G (X ∩ Y) ⊆ plusG G X ∩ plusG G Y := by
    intro y hy
    rw [Finset.mem_inter, mem_plusG, mem_plusG]
    rcases mem_plusG.mp hy with hxy | ⟨x, hx, hG⟩
    · exact ⟨Or.inl (Finset.mem_inter.mp hxy).1, Or.inl (Finset.mem_inter.mp hxy).2⟩
    · exact ⟨Or.inr ⟨x, (Finset.mem_inter.mp hx).1, hG⟩, Or.inr ⟨x, (Finset.mem_inter.mp hx).2, hG⟩⟩
  have hle : (∑ x ∈ plusG G (X ∩ Y), w x) ≤ ∑ x ∈ plusG G X ∩ plusG G Y, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg hinter fun _ _ _ => hw _
  have hp : (∑ x ∈ plusG G X ∩ plusG G Y, w x) + ∑ x ∈ plusG G X ∪ plusG G Y, w x =
      (∑ x ∈ plusG G X, w x) + ∑ x ∈ plusG G Y, w x := by
    rw [add_comm]; exact Finset.sum_union_inter
  rw [hunion]
  linarith

/-- Weighted Hall transfer inequality from Mathlib's Hall marriage theorem (zero LP/compactness):
    If `∀ S ⊆ U, ∑_{u ∈ S} wU u ≤ ∑_{y ∈ N_E(S)} wY y`, and `0 ≤ dU`, `0 ≤ dY` satisfy
    `E u y → dU u ≤ dY y`, then `∑ u, wU u * dU u ≤ ∑ y, wY y * dY y`. -/
theorem weighted_hall_sum_le {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] [DecidableEq Y]
    (E : U → Y → Prop) [DecidableRel E]
    (wU : U → ℝ) (wY : Y → ℝ) (hwU : ∀ u, 0 ≤ wU u) (hwY : ∀ y, 0 ≤ wY y)
    (hHall : ∀ S : Finset U, (∑ u ∈ S, wU u) ≤
      ∑ y ∈ Finset.univ.filter (fun y => ∃ u ∈ S, E u y), wY y)
    (dU : U → ℝ) (dY : Y → ℝ) (hdU : ∀ u, 0 ≤ dU u) (hdY : ∀ y, 0 ≤ dY y)
    (hle : ∀ u y, E u y → dU u ≤ dY y) :
    (∑ u : U, wU u * dU u) ≤ ∑ y : Y, wY y * dY y := by
  classical
  let C : ℝ := (∑ u : U, dU u) + (∑ y : Y, dY y) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∑ u : U, dU u := Finset.sum_nonneg fun u _ => hdU u
    have h2 : 0 ≤ ∑ y : Y, dY y := Finset.sum_nonneg fun y _ => hdY y
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos hC_pos hε) hM.le
  let NU : U → ℕ := fun u => Nat.floor ((M : ℝ) * wU u)
  let NY : Y → ℕ := fun y => Nat.ceil ((M : ℝ) * wY y)
  let L := Σ u : U, Fin (NU u)
  let R := Σ y : Y, Fin (NY y)
  let K : L → Finset R := fun a =>
    (Finset.univ.filter fun y : Y => E a.1 y).sigma fun y => (Finset.univ : Finset (Fin (NY y)))
  have hHall_int : ∀ A : Finset L, A.card ≤ (A.biUnion K).card := by
    intro A
    let S : Finset U := A.image Sigma.fst
    have hA_sub : A ⊆ S.sigma fun u => (Finset.univ : Finset (Fin (NU u))) := by
      intro ⟨u, i⟩ hmem
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨u, i⟩, hmem, rfl⟩, Finset.mem_univ _⟩
    have hA_le : A.card ≤ ∑ u ∈ S, NU u := by
      calc A.card ≤ (S.sigma fun u => (Finset.univ : Finset (Fin (NU u)))).card :=
            Finset.card_le_card hA_sub
        _ = ∑ u ∈ S, NU u := by rw [Finset.card_sigma]; simp
    let NS : Finset Y := Finset.univ.filter fun y => ∃ u ∈ S, E u y
    have hR_sub : (NS.sigma fun y => (Finset.univ : Finset (Fin (NY y)))) ⊆ A.biUnion K := by
      intro ⟨y, j⟩ hy
      obtain ⟨hyNS, _⟩ := Finset.mem_sigma.mp hy
      obtain ⟨_, u, huS, hEuy⟩ := Finset.mem_filter.mp hyNS
      obtain ⟨⟨u', i⟩, haA, hu'⟩ := Finset.mem_image.mp huS
      dsimp at hu'
      refine Finset.mem_biUnion.mpr ⟨⟨u', i⟩, haA, ?_⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.symm ▸ hEuy⟩, Finset.mem_univ _⟩
    have hR_le : (∑ y ∈ NS, NY y) ≤ (A.biUnion K).card := by
      calc ∑ y ∈ NS, NY y = (NS.sigma fun y => (Finset.univ : Finset (Fin (NY y)))).card := by
            rw [Finset.card_sigma]; simp
        _ ≤ (A.biUnion K).card := Finset.card_le_card hR_sub
    have hsum_le : (∑ u ∈ S, NU u) ≤ ∑ y ∈ NS, NY y := by
      have hreal : ((∑ u ∈ S, NU u : ℕ) : ℝ) ≤ ((∑ y ∈ NS, NY y : ℕ) : ℝ) := by
        push_cast
        calc ∑ u ∈ S, (NU u : ℝ)
            ≤ ∑ u ∈ S, (M : ℝ) * wU u :=
              Finset.sum_le_sum fun u _ => Nat.floor_le (mul_nonneg hM_pos.le (hwU u))
          _ = (M : ℝ) * ∑ u ∈ S, wU u := (Finset.mul_sum _ _ _).symm
          _ ≤ (M : ℝ) * ∑ y ∈ NS, wY y := mul_le_mul_of_nonneg_left (hHall S) hM_pos.le
          _ = ∑ y ∈ NS, (M : ℝ) * wY y := Finset.mul_sum _ _ _
          _ ≤ ∑ y ∈ NS, (NY y : ℝ) := Finset.sum_le_sum fun y _ => Nat.le_ceil _
      exact_mod_cast hreal
    exact hA_le.trans (hsum_le.trans hR_le)
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' K).mp hHall_int
  -- Sum `dU a.1 ≤ dY (g a).1` over all `a : L`
  have hsum_g : (∑ u : U, (NU u : ℝ) * dU u) ≤ ∑ y : Y, (NY y : ℝ) * dY y := by
    have h1 : (∑ a : L, dU a.1) = ∑ u : U, (NU u : ℝ) * dU u := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u _ => by simp
    have h2 : (∑ b : R, dY b.1) = ∑ y : Y, (NY y : ℝ) * dY y := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun y _ => by simp
    rw [← h1, ← h2]
    calc ∑ a : L, dU a.1
        ≤ ∑ a : L, dY (g a).1 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hmem := hg_mem a
          have hE : E a.1 (g a).1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).1).2
          exact hle a.1 (g a).1 hE
      _ = ∑ b ∈ Finset.univ.image g, dY b.1 :=
          (Finset.sum_image (f := fun b : R => dY b.1) fun a1 _ a2 _ h => hg_inj h).symm
      _ ≤ ∑ b : R, dY b.1 :=
          Finset.sum_le_univ_sum_of_nonneg fun b => hdY b.1
  -- Divide by `M` and absorb `1 / M` errors into `ε`
  have hdiv : (∑ u : U, ((NU u : ℝ) / (M : ℝ)) * dU u) ≤
      ∑ y : Y, ((NY y : ℝ) / (M : ℝ)) * dY y := by
    have hdiv' := div_le_div_of_nonneg_right hsum_g hM_pos.le
    rw [Finset.sum_div, Finset.sum_div] at hdiv'
    refine le_trans ?_ (hdiv'.trans ?_)
    · apply le_of_eq; refine Finset.sum_congr rfl fun u _ => by ring
    · apply le_of_eq; refine Finset.sum_congr rfl fun y _ => by ring
  have hU_err : (∑ u : U, wU u * dU u) - (∑ u : U, dU u) / (M : ℝ) ≤
      ∑ u : U, ((NU u : ℝ) / (M : ℝ)) * dU u := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hfloor : wU u - 1 / (M : ℝ) ≤ (NU u : ℝ) / (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((M : ℝ) * wU u)
      have h1 : (M : ℝ) * wU u - 1 ≤ (NU u : ℝ) := by linarith
      calc wU u - 1 / (M : ℝ) = ((M : ℝ) * wU u - 1) / (M : ℝ) := by field_simp
        _ ≤ (NU u : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right h1 hM_pos.le
    have hmul := mul_le_mul_of_nonneg_right hfloor (hdU u)
    linarith [show (wU u - 1 / (M : ℝ)) * dU u = wU u * dU u - dU u / (M : ℝ) by ring]
  have hY_err : (∑ y : Y, ((NY y : ℝ) / (M : ℝ)) * dY y) ≤
      (∑ y : Y, wY y * dY y) + (∑ y : Y, dY y) / (M : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hceil : (NY y : ℝ) / (M : ℝ) ≤ wY y + 1 / (M : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (mul_nonneg hM_pos.le (hwY y))
      calc (NY y : ℝ) / (M : ℝ) ≤ ((M : ℝ) * wY y + 1) / (M : ℝ) :=
            div_le_div_of_nonneg_right hlt.le hM_pos.le
        _ = wY y + 1 / (M : ℝ) := by field_simp
    have hmul := mul_le_mul_of_nonneg_right hceil (hdY y)
    linarith [show (wY y + 1 / (M : ℝ)) * dY y = wY y * dY y + dY y / (M : ℝ) by ring]
  have hCM : C / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hε).mp hM
    linarith
  have htot : ((∑ u : U, dU u) + ∑ y : Y, dY y) / (M : ℝ) ≤ C / (M : ℝ) :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hM_pos.le
  linarith [show (∑ u : U, dU u) / (M : ℝ) + (∑ y : Y, dY y) / (M : ℝ) =
      ((∑ u : U, dU u) + ∑ y : Y, dY y) / (M : ℝ) by ring]

/-- **Theorem 7.5(a) Base Case (Weighted BCCT Lemma 2 for Tournament Extensions):**
    For any oriented graph `G`, `w ≥ 0`, and any tournament extension `H ⊇ G`,
    `Φ_w(R) ≤ Φ_w(H)`. -/
theorem weighted_bcct_tournament {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H]
    (hExt : IsExtension G H) (hTourn : ∀ u v, u ≠ v → H u v ∨ H v u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    phiW_residual G H w ≤ phiW G H w := by
  classical
  let BR : Finset (V × V) := Finset.univ.filter fun p => p.2 ∈ plusG G (residualSet G H p.1) \ residualSet G H p.1
  let BH : Finset (V × V) := Finset.univ.filter fun p => p.2 ∈ plusG G (closedOutN H p.1) \ closedOutN H p.1
  have hphiR : phiW_residual G H w = ∑ p ∈ BR, w p.1 * w p.2 := by
    unfold phiW_residual expW
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hphiH : phiW G H w = ∑ p ∈ BH, w p.1 * w p.2 := by
    unfold phiW expW
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hphiR, hphiH]
  -- Define BCCT's weight-preserving injection `ι : BR → BH`
  let ι : V × V → V × V := fun p => if H p.2 p.1 then (p.1, p.2) else (p.2, p.1)
  have hmaps : ∀ p ∈ BR, ι p ∈ BH := by
    intro ⟨v, y⟩ hp
    obtain ⟨hy_plus, hy_notR⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2
    have hv_in_R : v ∈ residualSet G H v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
      rcases mem_closedInN.mp hu with rfl | huv
      · exact mem_closedOutN.mpr (Or.inl rfl)
      · exact mem_closedOutN.mpr (Or.inr (hExt.2 u v huv))
    have hvy_ne : v ≠ y := fun h => hy_notR (h ▸ hv_in_R)
    have hR_sub_H : residualSet G H v ⊆ closedOutN H v := fun x hx =>
      (Finset.mem_filter.mp hx).2 v (mem_closedInN.mpr (Or.inl rfl))
    obtain ⟨x, hxR, hGxy⟩ : ∃ x ∈ residualSet G H v, G x y := by
      rcases mem_plusG.mp hy_plus with h | h
      · exact absurd h hy_notR
      · exact h
    dsimp only [ι]
    split_ifs with hHyv
    · -- Case 1: `H y v` → `(v, y) ∈ BH`
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact mem_plusG.mpr (Or.inr ⟨x, hR_sub_H hxR, hGxy⟩)
      · intro hyHv
        rcases mem_closedOutN.mp hyHv with heq | hHvy
        · exact hvy_ne heq.symm
        · exact hExt.1.2 y v hHyv hHvy
    · -- Case 2: `¬ H y v`, so `H v y` → `(y, v) ∈ BH`
      have hHvy : H v y := (hTourn v y hvy_ne).resolve_right hHyv
      have hy_in_Hv : y ∈ closedOutN H v := mem_closedOutN.mpr (Or.inr hHvy)
      -- Since `y ∉ R_v`, some `u ∈ N^-_G[v]` has `y ∉ H_u`
      have hex_u : ∃ u : V, u ∈ closedInN G v ∧ y ∉ closedOutN H u := by
        by_contra hall
        push Not at hall
        exact hy_notR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨u, hu_in, hy_notHu⟩ := hex_u
      have huv_ne : u ≠ v := fun h => hy_notHu (h ▸ hy_in_Hv)
      have hGuv : G u v := (mem_closedInN.mp hu_in).resolve_left huv_ne
      have huy_ne : u ≠ y := fun h => hy_notHu (h ▸ mem_closedOutN.mpr (Or.inl rfl))
      have hHyu : H y u := by
        rcases hTourn u y huy_ne with hHuy | hHyu
        · exact absurd (mem_closedOutN.mpr (Or.inr hHuy)) hy_notHu
        · exact hHyu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact mem_plusG.mpr (Or.inr ⟨u, mem_closedOutN.mpr (Or.inr hHyu), hGuv⟩)
      · intro hvHy
        rcases mem_closedOutN.mp hvHy with heq | hHyv'
        · exact hvy_ne heq
        · exact hHyv hHyv'
  -- No symmetric pair `((v, y) ∈ BR ∧ (y, v) ∈ BR)` can exist because `R^+` is oriented!
  have hno_sym : ∀ v y : V, (v, y) ∈ BR → (y, v) ∈ BR → False := by
    intro v y hvy hyv
    obtain ⟨hy_p, hy_nR⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hvy).2
    obtain ⟨hv_p, hv_nR⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hyv).2
    obtain ⟨x, hxR, hGxy⟩ : ∃ x ∈ residualSet G H v, G x y :=
      (mem_plusG.mp hy_p).resolve_left hy_nR
    obtain ⟨z, hzR, hGzv⟩ : ∃ z ∈ residualSet G H y, G z v :=
      (mem_plusG.mp hv_p).resolve_left hv_nR
    have hxHz : x ∈ closedOutN H z :=
      (Finset.mem_filter.mp hxR).2 z (mem_closedInN.mpr (Or.inr hGzv))
    have hzHx : z ∈ closedOutN H x :=
      (Finset.mem_filter.mp hzR).2 x (mem_closedInN.mpr (Or.inr hGxy))
    have hxz : x = z := by
      rcases mem_closedOutN.mp hxHz with rfl | hHzx
      · rfl
      · rcases mem_closedOutN.mp hzHx with h | hHxz
        · exact h.symm
        · exact absurd hHxz (hExt.1.2 z x hHzx)
    subst hxz
    have hxHv : x ∈ closedOutN H v :=
      (Finset.mem_filter.mp hxR).2 v (mem_closedInN.mpr (Or.inl rfl))
    have hHxv : H x v := hExt.2 x v hGzv
    rcases mem_closedOutN.mp hxHv with rfl | hHvx
    · exact hExt.1.1 x hHxv
    · exact hExt.1.2 x v hHxv hHvx
  have hinj : Set.InjOn ι (BR : Set (V × V)) := by
    intro ⟨v1, y1⟩ h1 ⟨v2, y2⟩ h2 heq
    dsimp only [ι] at heq
    split_ifs at heq with ha hb hb
    · exact heq
    · cases heq; exact absurd h2 (fun h2' => hno_sym v1 y1 h1 h2')
    · cases heq; exact absurd h1 (fun h1' => hno_sym y1 v1 h2 h1')
    · cases heq; rfl
  have hwt : ∀ p ∈ BR, w p.1 * w p.2 = w (ι p).1 * w (ι p).2 := by
    intro ⟨v, y⟩ _
    dsimp only [ι]
    split_ifs <;> ring
  calc ∑ p ∈ BR, w p.1 * w p.2
      = ∑ p ∈ BR, w (ι p).1 * w (ι p).2 := Finset.sum_congr rfl hwt
    _ = ∑ q ∈ BR.image ι, w q.1 * w q.2 := (Finset.sum_image (f := fun q : V × V => w q.1 * w q.2) hinj).symm
    _ ≤ ∑ q ∈ BH, w q.1 * w q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps)
          (fun q _ _ => mul_nonneg (hw q.1) (hw q.2))

/-- Count of unordered-equivalent ordered non-adjacent distinct pairs in `H`. -/
private def nonAdjCard {V : Type*} [Fintype V] [DecidableEq V]
    (H : V → V → Prop) [DecidableRel H] : ℕ :=
  (Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ H p.1 p.2 ∧ ¬ H p.2 p.1).card

/-- **Theorem 7.5(a) (Weighted BCCT Residual Contraction):**
    For EVERY finite oriented graph `G`, strictly positive real weights `w > 0`,
    and EVERY `w`-saturated oriented extension `H ⊇ G`,
    `Φ_w(R) ≤ Φ_w(H)`. -/
theorem weighted_bcct_contraction {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H]
    (hExt : IsExtension G H)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) (hSat : IsWSaturated G H w) :
    phiW_residual G H w ≤ phiW G H w := by
  classical
  have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
  suffices hmain : ∀ m : ℕ, ∀ (H : V → V → Prop) [DecidableRel H],
      IsExtension G H → IsWSaturated G H w → nonAdjCard H = m →
      phiW_residual G H w ≤ phiW G H w by
    exact hmain (nonAdjCard H) H hExt hSat rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H _ hExt hSat hm
    by_cases hTourn : ∀ u v : V, u ≠ v → H u v ∨ H v u
    · exact weighted_bcct_tournament G H hExt hTourn w hw_nn
    · -- Pick a non-adjacent pair `(z, u₀)` and let `U` be all non-neighbors of `z` in `H`
      push Not at hTourn
      obtain ⟨z, u0, hzu0, hHzu0, hHu0z⟩ := hTourn
      let U : Finset V := Finset.univ.filter fun u => u ≠ z ∧ ¬ H z u ∧ ¬ H u z
      have hu0_in_U : u0 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu0.symm, hHzu0, hHu0z⟩
      -- Finite family of extensions `H' ⊇ H` with `H'_v = H_v` (`v ∉ U`) and `z ∈ H'_u` (`u ∈ U`)
      -- Represent each candidate as `H' : V → V → Bool` so `Fintype` gives a finite minimizer!
      let Pred (B : V → V → Bool) : Prop :=
        let H' : V → V → Prop := fun a b => B a b = true
        IsExtension H H' ∧
        (∀ v, v ∉ U → ∀ b, H' v b ↔ H v b) ∧
        (∀ u, u ∈ U → H' u z)
      let F : Finset (V → V → Bool) := Finset.univ.filter Pred
      have hF_ne : F.Nonempty := by
        let B0 : V → V → Bool := fun a b => decide (H a b ∨ (a ∈ U ∧ b = z))
        refine ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
        · refine ⟨⟨fun v hv => ?_, fun a b hab hba => ?_⟩, fun a b hab => by simp [B0, hab]⟩
          · simp only [B0, decide_eq_true_eq] at hv
            rcases hv with hHvv | ⟨haU, rfl⟩
            · exact hExt.1.1 v hHvv
            · exact (Finset.mem_filter.mp haU).2.1 rfl
          · simp only [B0, decide_eq_true_eq] at hab hba
            rcases hab with hHab | ⟨haU, rfl⟩
            · rcases hba with hHba | ⟨hbU, rfl⟩
              · exact hExt.1.2 a b hHab hHba
              · exact (Finset.mem_filter.mp hbU).2.2.1 hHab
            · rcases hba with hHza | ⟨hzU, _⟩
              · exact (Finset.mem_filter.mp haU).2.2.1 hHza
              · exact (Finset.mem_filter.mp hzU).2.1 rfl
        · intro v hv b
          simp only [B0, decide_eq_true_eq]
          exact ⟨fun h => h.resolve_right fun h' => hv h'.1, Or.inl⟩
        · intro u hu
          simp [B0, hu]
      obtain ⟨B', hB'_mem, hB'_min⟩ :=
        Finset.exists_min_image F (fun B => phiW G (fun a b => B a b = true) w) hF_ne
      let H' : V → V → Prop := fun a b => B' a b = true
      obtain ⟨hExtH', hFixOut, hHitZ⟩ := (Finset.mem_filter.mp hB'_mem).2
      have hExtG' : IsExtension G H' :=
        ⟨hExtH'.1, fun a b hab => hExtH'.2 a b (hExt.2 a b hab)⟩
      -- Helper: `phiW` equality for `H'` vs `H` outside `U`
      have hClosed_out : ∀ v, v ∉ U → closedOutN H' v = closedOutN H v := by
        intro v hv; ext b; simp only [mem_closedOutN]; exact or_congr_right (hFixOut v hv b)
      -- Step 1: Prove `H'` is `w`-saturated
      have hSat' : IsWSaturated G H' w := by
        intro H'' _ hExt''
        -- Split `H''` into `H1` (matching `H''` on `U` and `H'` outside `U`) and `H2` (matching `H''` outside `U` and `H` on `U`)
        let B1 : V → V → Bool := fun a b => decide (if a ∈ U then H'' a b else H' a b)
        have hB1_mem : B1 ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
          · intro v hv; simp only [B1, decide_eq_true_eq] at hv
            split_ifs at hv
            · exact hExt''.1.1 v hv
            · exact hExtH'.1.1 v hv
          · intro a b hab hba; simp only [B1, decide_eq_true_eq] at hab hba
            have h1 : H'' a b := by split_ifs at hab; exact hab; exact hExt''.2 a b hab
            have h2 : H'' b a := by split_ifs at hba; exact hba; exact hExt''.2 b a hba
            exact hExt''.1.2 a b h1 h2
          · intro a b hab; simp only [B1, decide_eq_true_eq]
            split_ifs
            · exact hExt''.2 a b (hExtH'.2 a b hab)
            · exact hExtH'.2 a b hab
          · intro v hv b; simp only [B1, decide_eq_true_eq, ite_eq_right hv]; exact hFixOut v hv b
          · intro u hu; simp only [B1, decide_eq_true_eq, ite_eq_left hu]; exact hExt''.2 u z (hHitZ u hu)
        have hmin1 : phiW G H' w ≤ phiW G (fun a b => B1 a b = true) w := hB1_mem |> hB'_min B1
        let H2 : V → V → Prop := fun a b => if a ∈ U then H a b else H'' a b
        have hExtH2 : IsExtension H H2 := by
          refine ⟨⟨fun v hv => ?_, fun a b hab hba => ?_⟩, fun a b hab => ?_⟩
          · dsimp only [H2] at hv; split_ifs at hv
            · exact hExt.1.1 v hv
            · exact hExt''.1.1 v hv
          · dsimp only [H2] at hab hba
            have h1 : H'' a b := by split_ifs at hab; exact hExt''.2 a b (hExtH'.2 a b hab); exact hab
            have h2 : H'' b a := by split_ifs at hba; exact hExt''.2 b a (hExtH'.2 b a hba); exact hba
            exact hExt''.1.2 a b h1 h2
          · dsimp only [H2]; split_ifs
            · exact hab
            · exact hExt''.2 a b (hExtH'.2 a b hab)
        have hsat2 : phiW G H w ≤ phiW G H2 w := hSat H2 hExtH2
        -- Rewrite `phiW` sums by splitting `univ` into `U` and `Uᶜ`
        have hsplit : ∀ (K : V → V → Prop) [DecidableRel K],
            phiW G K w = (∑ u ∈ U, w u * expW G w (closedOutN K u)) +
              ∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN K v) := by
          intro K _
          unfold phiW
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
        have hB1_eq_U : ∀ u ∈ U, closedOutN (fun a b => B1 a b = true) u = closedOutN H'' u := by
          intro u hu; ext b; simp [mem_closedOutN, B1, hu]
        have hB1_eq_notU : ∀ v ∈ Finset.univ \ U, closedOutN (fun a b => B1 a b = true) v = closedOutN H' v := by
          intro v hv; have hvn : v ∉ U := (Finset.mem_sdiff.mp hv).2
          ext b; simp [mem_closedOutN, B1, hvn]
        have hH2_eq_U : ∀ u ∈ U, closedOutN H2 u = closedOutN H u := by
          intro u hu; ext b; simp [mem_closedOutN, H2, hu]
        have hH2_eq_notU : ∀ v ∈ Finset.univ \ U, closedOutN H2 v = closedOutN H'' v := by
          intro v hv; have hvn : v ∉ U := (Finset.mem_sdiff.mp hv).2
          ext b; simp [mem_closedOutN, H2, hvn]
        have hU_le : (∑ u ∈ U, w u * expW G w (closedOutN H' u)) ≤
            ∑ u ∈ U, w u * expW G w (closedOutN H'' u) := by
          rw [hsplit H', hsplit (fun a b => B1 a b = true)] at hmin1
          have h1 : (∑ u ∈ U, w u * expW G w (closedOutN (fun a b => B1 a b = true) u)) =
              ∑ u ∈ U, w u * expW G w (closedOutN H'' u) :=
            Finset.sum_congr rfl fun u hu => by rw [hB1_eq_U u hu]
          have h2 : (∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN (fun a b => B1 a b = true) v)) =
              ∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN H' v) :=
            Finset.sum_congr rfl fun v hv => by rw [hB1_eq_notU v hv]
          linarith
        have hnotU_le : (∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN H' v)) ≤
            ∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN H'' v) := by
          rw [hsplit H, hsplit H2] at hsat2
          have h1 : (∑ u ∈ U, w u * expW G w (closedOutN H2 u)) =
              ∑ u ∈ U, w u * expW G w (closedOutN H u) :=
            Finset.sum_congr rfl fun u hu => by rw [hH2_eq_U u hu]
          have h2 : (∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN H2 v)) =
              ∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN H'' v) :=
            Finset.sum_congr rfl fun v hv => by rw [hH2_eq_notU v hv]
          have h3 : (∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN H' v)) =
              ∑ v ∈ Finset.univ \ U, w v * expW G w (closedOutN H v) :=
            Finset.sum_congr rfl fun v hv => by rw [hClosed_out v (Finset.mem_sdiff.mp hv).2]
          linarith
        rw [hsplit H', hsplit H'']
        linarith
      -- Step 2: `nonAdjCard H' < nonAdjCard H` → apply IH to get `Φ_w(R') ≤ Φ_w(H')`
      have hlt_nonAdj : nonAdjCard H' < m := by
        rw [← hm]
        unfold nonAdjCard
        refine Finset.card_lt_card ⟨fun p hp => ?_, ?_⟩
        · obtain ⟨_, hne, h1, h2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, fun h => h1 (hExtH'.2 _ _ h), fun h => h2 (hExtH'.2 _ _ h)⟩
        · intro hsub
          have hmem : (u0, z) ∈ Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ H p.1 p.2 ∧ ¬ H p.2 p.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu0.symm, hHu0z, hHzu0⟩
          have hmem' := hsub hmem
          exact (Finset.mem_filter.mp hmem').2.2.1 (hHitZ u0 hu0_in_U)
      have hIH : phiW_residual G H' w ≤ phiW G H' w :=
        ih (nonAdjCard H') hlt_nonAdj H' hExtG' hSat' rfl
      -- Step 3: Interval-minimality claim: `R_x ⊆ T ⊆ R'_x → b_w(R_x) ≤ b_w(T)`
      have hR_sub_R' : ∀ x : V, residualSet G H x ⊆ residualSet G H' x := by
        intro x a ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
        rcases mem_closedOutN.mp ((Finset.mem_filter.mp ha).2 u hu) with rfl | hHua
        · exact mem_closedOutN.mpr (Or.inl rfl)
        · exact mem_closedOutN.mpr (Or.inr (hExtH'.2 u a hHua))
      have hInterval : ∀ x : V, ∀ T : Finset V,
          residualSet G H x ⊆ T → T ⊆ residualSet G H' x →
          expW G w (residualSet G H x) ≤ expW G w T := by
        intro x T0 hRT0 hT0R'
        let I : Finset (Finset V) :=
          Finset.univ.filter fun T => residualSet G H x ⊆ T ∧ T ⊆ residualSet G H' x
        have hIne : I.Nonempty := ⟨T0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRT0, hT0R'⟩⟩
        obtain ⟨Tmin, hTmin_mem, hTmin_val⟩ := Finset.exists_min_image I (expW G w) hIne
        let Imin : Finset (Finset V) := I.filter fun T => expW G w T = expW G w Tmin
        have hImin_ne : Imin.Nonempty := ⟨Tmin, Finset.mem_filter.mpr ⟨hTmin_mem, rfl⟩⟩
        obtain ⟨T, hT_Imin, hT_card⟩ := Finset.exists_min_image Imin Finset.card hImin_ne
        have hT_I : T ∈ I := (Finset.mem_filter.mp hT_Imin).1
        have hT_eq_val : expW G w T = expW G w Tmin := (Finset.mem_filter.mp hT_Imin).2
        obtain ⟨hRT, hTR'⟩ := (Finset.mem_filter.mp hT_I).2
        -- Show `T ⊆ H_y` for every `y ∈ N^-_G[x]`
        have hT_sub_Hy : ∀ y : V, y ∈ closedInN G x → T ⊆ closedOutN H y := by
          intro y hy
          have hT_sub_H'y : T ⊆ closedOutN H' y := fun a ha =>
            (Finset.mem_filter.mp (hTR' ha)).2 y hy
          -- Saturation of `H` at `y` gives `b_w(H_y) ≤ b_w(T ∪ H_y)`
          let Hy_ext : V → V → Prop := fun a b => H a b ∨ (a = y ∧ b ∈ T ∧ b ≠ y)
          have hHy_ext : IsExtension H Hy_ext := by
            refine ⟨⟨fun v hv => ?_, fun a b hab hba => ?_⟩, fun a b hab => Or.inl hab⟩
            · rcases hv with hH | ⟨rfl, _, hne⟩
              · exact hExt.1.1 v hH
              · exact hne rfl
            · have h1 : H' a b := by
                rcases hab with hH | ⟨rfl, hbT, hne⟩
                · exact hExtH'.2 a b hH
                · exact (mem_closedOutN.mp (hT_sub_H'y hbT)).resolve_left hne
              have h2 : H' b a := by
                rcases hba with hH | ⟨rfl, haT, hne⟩
                · exact hExtH'.2 b a hH
                · exact (mem_closedOutN.mp (hT_sub_H'y haT)).resolve_left hne
              exact hExtH'.1.2 a b h1 h2
          have hsat_y := hSat Hy_ext hHy_ext
          have hHy_out : closedOutN Hy_ext y = T ∪ closedOutN H y := by
            ext b
            simp only [mem_closedOutN, Hy_ext, Finset.mem_union]
            constructor
            · rintro (rfl | hH | ⟨_, hbT, _⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hH)
              · exact Or.inl hbT
            · rintro (hbT | rfl | hH)
              · by_cases hby : b = y
                · exact Or.inl hby
                · exact Or.inr (Or.inr ⟨trivial, hbT, hby⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hH)
          have hHy_other : ∀ v : V, v ≠ y → closedOutN Hy_ext v = closedOutN H v := by
            intro v hvy; ext b; simp [mem_closedOutN, Hy_ext, hvy]
          have hwy_le : w y * expW G w (closedOutN H y) ≤ w y * expW G w (T ∪ closedOutN H y) := by
            unfold phiW at hsat_y
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
                ← Finset.add_sum_erase _ (fun v => w v * expW G w (closedOutN Hy_ext v)) (Finset.mem_univ y)] at hsat_y
            have hrest : (∑ v ∈ Finset.univ.erase y, w v * expW G w (closedOutN Hy_ext v)) =
                ∑ v ∈ Finset.univ.erase y, w v * expW G w (closedOutN H v) :=
              Finset.sum_congr rfl fun v hv => by rw [hHy_other v (Finset.mem_erase.mp hv).1]
            rw [hrest, hHy_out] at hsat_y
            linarith
          have hby_le : expW G w (closedOutN H y) ≤ expW G w (T ∪ closedOutN H y) :=
            le_of_mul_le_mul_left hwy_le (hw y)
          have hsubm := expW_submodular G w hw_nn T (closedOutN H y)
          have hcap_le : expW G w (T ∩ closedOutN H y) ≤ expW G w T := by linarith
          have hcap_I : T ∩ closedOutN H y ∈ I := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.inter_subset_left.trans hTR'⟩
            intro a ha
            exact Finset.mem_inter.mpr ⟨hRT ha, (Finset.mem_filter.mp ha).2 y hy⟩
          have hcap_ge : expW G w Tmin ≤ expW G w (T ∩ closedOutN H y) := hTmin_val _ hcap_I
          have hcap_Imin : T ∩ closedOutN H y ∈ Imin :=
            Finset.mem_filter.mpr ⟨hcap_I, by linarith⟩
          have hcard_le : T.card ≤ (T ∩ closedOutN H y).card := hT_card _ hcap_Imin
          have hcap_eq : T ∩ closedOutN H y = T :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_le
          intro a ha
          rw [← hcap_eq] at ha
          exact (Finset.mem_inter.mp ha).2
        have hT_eq_R : T = residualSet G H x := by
          refine Finset.Subset.antisymm ?_ hRT
          intro a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => hT_sub_Hy y hy ha⟩
        have hT0_ge : expW G w Tmin ≤ expW G w T0 :=
          hTmin_val T0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRT0, hT0R'⟩)
        rw [← hT_eq_R]
        linarith
      -- Step 4: Verify `b_w(H'_u) ≥ b_w(H_u)` for every `u ∈ U`, and `b_w(R'_x) ≥ b_w(R_x)` for all `x`
      have hdR_nn : ∀ x : V, 0 ≤ expW G w (residualSet G H' x) - expW G w (residualSet G H x) :=
        fun x => sub_nonneg.mpr (hInterval x (residualSet G H' x) (hR_sub_R' x) Subset.rfl)
      have hdH_nn : ∀ u : V, 0 ≤ expW G w (closedOutN H' u) - expW G w (closedOutN H u) := by
        intro u
        let Hu_ext : V → V → Prop := fun a b => if a = u then H' a b else H a b
        have hHu_ext : IsExtension H Hu_ext := by
          refine ⟨⟨fun v hv => ?_, fun a b hab hba => ?_⟩, fun a b hab => ?_⟩
          · dsimp only [Hu_ext] at hv; split_ifs at hv
            · exact hExtH'.1.1 v hv
            · exact hExt.1.1 v hv
          · dsimp only [Hu_ext] at hab hba
            have h1 : H' a b := by split_ifs at hab; exact hab; exact hExtH'.2 a b hab
            have h2 : H' b a := by split_ifs at hba; exact hba; exact hExtH'.2 b a hba
            exact hExtH'.1.2 a b h1 h2
          · dsimp only [Hu_ext]; split_ifs; exact hExtH'.2 a b hab; exact hab
        have hsat_u := hSat Hu_ext hHu_ext
        have hcu : closedOutN Hu_ext u = closedOutN H' u := by ext b; simp [mem_closedOutN, Hu_ext]
        have hco : ∀ v : V, v ≠ u → closedOutN Hu_ext v = closedOutN H v := by
          intro v hvu; ext b; simp [mem_closedOutN, Hu_ext, hvu]
        unfold phiW at hsat_u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ (fun v => w v * expW G w (closedOutN Hu_ext v)) (Finset.mem_univ u)] at hsat_u
        have hrest : (∑ v ∈ Finset.univ.erase u, w v * expW G w (closedOutN Hu_ext v)) =
            ∑ v ∈ Finset.univ.erase u, w v * expW G w (closedOutN H v) :=
          Finset.sum_congr rfl fun v hv => by rw [hco v (Finset.mem_erase.mp hv).1]
        rw [hrest, hcu] at hsat_u
        exact sub_nonneg.mpr (le_of_mul_le_mul_left (by linarith) (hw u))
      -- Step 5: Apply `weighted_hall_sum_le` from `U` to `V` with `E u x ↔ x ∈ N^+_G[u] \ (H_z)^+`
      let E : {u : V // u ∈ U} → V → Prop := fun u x => x ∈ closedOutN G u.1 ∧ x ∉ plusG G (closedOutN H z)
      have hHall_U : ∀ S : Finset {u : V // u ∈ U},
          (∑ u ∈ S, w u.1) ≤
            ∑ x ∈ Finset.univ.filter (fun x : V => ∃ u ∈ S, E u x), w x := by
        intro S
        let S0 : Finset V := S.image Subtype.val
        have hS0_sub : S0 ⊆ U := by
          intro a ha
          obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp ha
          exact hu
        have hS0_disj : Disjoint S0 (closedOutN H z) := by
          rw [Finset.disjoint_left]
          intro a ha hHz
          have haU := hS0_sub ha
          obtain ⟨_, hne, hHz_n, _⟩ := Finset.mem_filter.mp haU
          rcases mem_closedOutN.mp hHz with rfl | hHza
          · exact hne rfl
          · exact hHz_n hHza
        -- Saturation of `H` at `z` by adding `z → s` for `s ∈ S0`
        let HzS : V → V → Prop := fun a b => H a b ∨ (a = z ∧ b ∈ S0)
        have hHzS_ext : IsExtension H HzS := by
          refine ⟨⟨fun v hv => ?_, fun a b hab hba => ?_⟩, fun a b hab => Or.inl hab⟩
          · rcases hv with hH | ⟨rfl, hvS0⟩
            · exact hExt.1.1 v hH
            · exact (Finset.mem_filter.mp (hS0_sub hvS0)).2.1 rfl
          · rcases hab with hHab | ⟨rfl, hbS0⟩
            · rcases hba with hHba | ⟨rfl, haS0⟩
              · exact hExt.1.2 a b hHab hHba
              · exact (Finset.mem_filter.mp (hS0_sub haS0)).2.2.2 hHab
            · rcases hba with hHba | ⟨hza, haS0⟩
              · exact (Finset.mem_filter.mp (hS0_sub hbS0)).2.2.2 hHba
              · exact (Finset.mem_filter.mp (hS0_sub hbS0)).2.1 hza
        have hsat_z := hSat HzS hHzS_ext
        have hcz : closedOutN HzS z = closedOutN H z ∪ S0 := by
          ext b; simp only [mem_closedOutN, HzS, Finset.mem_union]; tauto
        have hco : ∀ v : V, v ≠ z → closedOutN HzS v = closedOutN H v := by
          intro v hvz; ext b; simp [mem_closedOutN, HzS, hvz]
        have hbz_le : expW G w (closedOutN H z) ≤ expW G w (closedOutN H z ∪ S0) := by
          unfold phiW at hsat_z
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
              ← Finset.add_sum_erase _ (fun v => w v * expW G w (closedOutN HzS v)) (Finset.mem_univ z)] at hsat_z
          have hrest : (∑ v ∈ Finset.univ.erase z, w v * expW G w (closedOutN HzS v)) =
              ∑ v ∈ Finset.univ.erase z, w v * expW G w (closedOutN H v) :=
            Finset.sum_congr rfl fun v hv => by rw [hco v (Finset.mem_erase.mp hv).1]
          rw [hrest, hcz] at hsat_z
          exact le_of_mul_le_mul_left (by linarith) (hw z)
        rw [expW_eq_sub, expW_eq_sub] at hbz_le
        have hplus_union : plusG G (closedOutN H z ∪ S0) = plusG G (closedOutN H z) ∪ plusG G S0 :=
          plusG_union G (closedOutN H z) S0
        have hsum_union : (∑ x ∈ closedOutN H z ∪ S0, w x) =
            (∑ x ∈ closedOutN H z, w x) + ∑ x ∈ S0, w x :=
          Finset.sum_union hS0_disj.symm
        have hsum_plus : (∑ x ∈ plusG G (closedOutN H z) ∪ plusG G S0, w x) =
            (∑ x ∈ plusG G (closedOutN H z), w x) + ∑ x ∈ plusG G S0 \ plusG G (closedOutN H z), w x := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
        have hS0_eq_S : (∑ u ∈ S, w u.1) = ∑ x ∈ S0, w x :=
          (Finset.sum_image (f := w) fun a _ b _ h => Subtype.ext h).symm
        have hNS_eq : plusG G S0 \ plusG G (closedOutN H z) =
            Finset.univ.filter (fun x : V => ∃ u ∈ S, E u x) := by
          ext x
          simp only [Finset.mem_sdiff, mem_plusG, Finset.mem_filter, Finset.mem_univ, true_and,
            E, mem_closedOutN, S0, Finset.mem_image]
          constructor
          · rintro ⟨(⟨u, huS, rfl⟩ | ⟨a, ⟨u, huS, rfl⟩, hGax⟩), hxnot⟩
            · exact ⟨u, huS, Or.inl rfl, hxnot⟩
            · exact ⟨u, huS, Or.inr hGax, hxnot⟩
          · rintro ⟨u, huS, (rfl | hGux), hxnot⟩
            · exact ⟨Or.inl ⟨u, huS, rfl⟩, hxnot⟩
            · exact ⟨Or.inr ⟨u.1, ⟨u, huS, rfl⟩, hGux⟩, hxnot⟩
        rw [hplus_union, hsum_union, hsum_plus] at hbz_le
        rw [hS0_eq_S, ← hNS_eq]
        linarith
      -- Pointwise inequality `b_w(H'_u) - b_w(H_u) ≤ b_w(R'_x) - b_w(R_x)` whenever `E u x`
      have hpt_E : ∀ (u : {u : V // u ∈ U}) (x : V), E u x →
          expW G w (closedOutN H' u.1) - expW G w (closedOutN H u.1) ≤
            expW G w (residualSet G H' x) - expW G w (residualSet G H x) := by
        intro ⟨u, huU⟩ x ⟨hx_outG, hx_notPlus⟩
        have hu_in_x : u ∈ closedInN G x := by
          rcases mem_closedOutN.mp hx_outG with rfl | hGux
          · exact mem_closedInN.mpr (Or.inl rfl)
          · exact mem_closedInN.mpr (Or.inr hGux)
        -- First show `z ∈ R'_x`
        have hz_in_R'x : z ∈ residualSet G H' x := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
          have hy_notHz : y ∉ closedOutN H z := by
            intro hyHz
            apply hx_notPlus
            rcases mem_closedInN.mp hy with rfl | hGyx
            · exact mem_plusG.mpr (Or.inl hyHz)
            · exact mem_plusG.mpr (Or.inr ⟨y, hyHz, hGyx⟩)
          have hy_ne_z : y ≠ z := fun h => hy_notHz (h ▸ mem_closedOutN.mpr (Or.inl rfl))
          have hnotHz : ¬ H z y := fun h => hy_notHz (mem_closedOutN.mpr (Or.inr h))
          by_cases hHyz : H y z
          · exact mem_closedOutN.mpr (Or.inr (hExtH'.2 y z hHyz))
          · have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne_z, hnotHz, hHyz⟩
            exact mem_closedOutN.mpr (Or.inr (hHitZ y hyU))
        have hRx_sub_Hu : residualSet G H x ⊆ closedOutN H u := fun a ha =>
          (Finset.mem_filter.mp ha).2 u hu_in_x
        have hR'x_sub_H'u : residualSet G H' x ⊆ closedOutN H' u := fun a ha =>
          (Finset.mem_filter.mp ha).2 u hu_in_x
        have hcap_ge : expW G w (residualSet G H x) ≤ expW G w (residualSet G H' x ∩ closedOutN H u) :=
          hInterval x (residualSet G H' x ∩ closedOutN H u)
            (Finset.subset_inter (hR_sub_R' x) hRx_sub_Hu) Finset.inter_subset_left
        -- Minimality of `H'` gives `b_w(H'_u) ≤ b_w(R'_x ∪ H_u)`
        let B_hat : V → V → Bool := fun a b =>
          decide (if a = u then (H u b ∨ (b ∈ residualSet G H' x ∧ b ≠ u)) else H' a b)
        have hBhat_mem : B_hat ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
          · intro v hv; simp only [B_hat, decide_eq_true_eq] at hv
            split_ifs at hv with hvu
            · rcases hv with hH | ⟨_, hne⟩
              · exact hExt.1.1 u (hvu ▸ hH)
              · exact hne hvu
            · exact hExtH'.1.1 v hv
          · intro a b hab hba; simp only [B_hat, decide_eq_true_eq] at hab hba
            have h1 : H' a b := by
              split_ifs at hab with hau
              · subst hau
                rcases hab with hH | ⟨hbR', hne⟩
                · exact hExtH'.2 a b hH
                · exact (mem_closedOutN.mp (hR'x_sub_H'u hbR')).resolve_left hne
              · exact hab
            have h2 : H' b a := by
              split_ifs at hba with hbu
              · subst hbu
                rcases hba with hH | ⟨haR', hne⟩
                · exact hExtH'.2 b a hH
                · exact (mem_closedOutN.mp (hR'x_sub_H'u haR')).resolve_left hne
              · exact hba
            exact hExtH'.1.2 a b h1 h2
          · intro a b hab; simp only [B_hat, decide_eq_true_eq]
            split_ifs with hau
            · subst hau; exact Or.inl hab
            · exact hExtH'.2 a b hab
          · intro v hv b
            have hvu : v ≠ u := fun h => hv (h ▸ huU)
            simp only [B_hat, decide_eq_true_eq, ite_eq_right hvu]
            exact hFixOut v hv b
          · intro v hv
            simp only [B_hat, decide_eq_true_eq]
            split_ifs with hvu
            · subst hvu
              exact Or.inr ⟨hz_in_R'x, (Finset.mem_filter.mp huU).2.1.symm⟩
            · exact hHitZ v hv
        have hmin_hat : phiW G H' w ≤ phiW G (fun a b => B_hat a b = true) w := hB'_min B_hat hBhat_mem
        have hcu_hat : closedOutN (fun a b => B_hat a b = true) u = residualSet G H' x ∪ closedOutN H u := by
          ext b
          simp only [mem_closedOutN, B_hat, decide_eq_true_eq, ite_true, Finset.mem_union]
          constructor
          · rintro (rfl | hH | ⟨hbR', _⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hH)
            · exact Or.inl hbR'
          · rintro (hbR' | rfl | hH)
            · by_cases hbu : b = u
              · exact Or.inl hbu
              · exact Or.inr (Or.inr ⟨hbR', hbu⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hH)
        have hco_hat : ∀ v : V, v ≠ u → closedOutN (fun a b => B_hat a b = true) v = closedOutN H' v := by
          intro v hvu; ext b; simp [mem_closedOutN, B_hat, hvu]
        have hunion_ge : expW G w (closedOutN H' u) ≤ expW G w (residualSet G H' x ∪ closedOutN H u) := by
          unfold phiW at hmin_hat
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase _ (fun v => w v * expW G w (closedOutN (fun a b => B_hat a b = true) v)) (Finset.mem_univ u)] at hmin_hat
          have hrest : (∑ v ∈ Finset.univ.erase u, w v * expW G w (closedOutN (fun a b => B_hat a b = true) v)) =
              ∑ v ∈ Finset.univ.erase u, w v * expW G w (closedOutN H' v) :=
            Finset.sum_congr rfl fun v hv => by rw [hco_hat v (Finset.mem_erase.mp hv).1]
          rw [hrest, hcu_hat] at hmin_hat
          exact le_of_mul_le_mul_left (by linarith) (hw u)
        have hsubm := expW_submodular G w hw_nn (residualSet G H' x) (closedOutN H u)
        linarith
      -- Apply `weighted_hall_sum_le`!
      have htransfer := weighted_hall_sum_le E
        (fun u => w u.1) w (fun u => hw_nn u.1) hw_nn hHall_U
        (fun u => expW G w (closedOutN H' u.1) - expW G w (closedOutN H u.1))
        (fun x => expW G w (residualSet G H' x) - expW G w (residualSet G H x))
        (fun u => hdH_nn u.1) hdR_nn hpt_E
      -- Rewrite LHS of `htransfer` as `Φ_w(H') - Φ_w(H)` and RHS as `Φ_w(R') - Φ_w(R)`
      have hlhs_eq : (∑ u : {u : V // u ∈ U}, w u.1 * (expW G w (closedOutN H' u.1) - expW G w (closedOutN H u.1))) =
          phiW G H' w - phiW G H w := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (s := U)
            (f := fun u => w u * (expW G w (closedOutN H' u) - expW G w (closedOutN H u)))]
        unfold phiW
        rw [← Finset.sum_sub_distrib]
        have hzero : ∀ v ∈ Finset.univ \ U,
            w v * expW G w (closedOutN H' v) - w v * expW G w (closedOutN H v) = 0 := by
          intro v hv
          rw [hClosed_out v (Finset.mem_sdiff.mp hv).2, sub_self]
        rw [← Finset.union_sdiff_of_subset (Finset.subset_univ U),
            Finset.sum_union Finset.disjoint_sdiff, Finset.sum_eq_zero hzero, add_zero]
        refine Finset.sum_congr rfl fun u _ => by ring
      have hrhs_eq : (∑ x : V, w x * (expW G w (residualSet G H' x) - expW G w (residualSet G H x))) =
          phiW_residual G H' w - phiW_residual G H w := by
        unfold phiW_residual
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith

/-- **Theorem 7.5(b) (Vertexwise Balanced Residual Lower Bound — 6-Line Proof):**
    For every balanced weighted oriented graph `(G, w)` (`w > 0`) and every vertex `v : V`,
    `∑ y ∈ outN G v, w y ≤ expW G w (residualSet G G v)`, with strict surplus `+ w v`
    whenever `residualSet G G v ≠ {v}`. Consequently `e_G(w) ≤ Φ_w(R_G)`. -/
theorem balanced_residual_expW_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (hG : IsOrientedRel G)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hbal : ∀ v : V, (∑ y ∈ outN G v, w y) = ∑ x ∈ inN G v, w x) (v : V) :
    (∑ y ∈ outN G v, w y) + (if residualSet G G v = {v} then 0 else w v) ≤
      expW G w (residualSet G G v) := by
  classical
  let R := residualSet G G v
  have hvR : v ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
    rcases mem_closedInN.mp hu with rfl | hGuv
    · exact mem_closedOutN.mpr (Or.inl rfl)
    · exact mem_closedOutN.mpr (Or.inr hGuv)
  by_cases hsing : R = {v}
  · rw [ite_eq_left hsing, add_zero]
    have hdiff : plusG G R \ R = outN G v := by
      rw [hsing]; ext y
      simp only [Finset.mem_sdiff, mem_plusG, Finset.mem_singleton, mem_outN]
      constructor
      · rintro ⟨(rfl | ⟨x, rfl, hGvy⟩), hne⟩
        · exact absurd rfl hne
        · exact hGvy
      · intro hGvy
        exact ⟨Or.inr ⟨v, rfl, hGvy⟩, fun h => hG.1 v (h ▸ hGvy)⟩
    unfold expW; rw [hdiff]
  · rw [ite_eq_right hsing]
    let R' : Finset V := R.erase v
    have hR'_ne : R'.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hsing
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have : x ∈ R' := Finset.mem_erase.mpr ⟨hne, hx⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      · rintro rfl; exact hvR
    -- Every `x ∈ R'` is beaten by `v`, and `R` is disjoint from `inN G v`
    have hv_beats : ∀ x ∈ R', G v x := by
      intro x hx
      obtain ⟨hne, hxR⟩ := Finset.mem_erase.mp hx
      have hxHv := (Finset.mem_filter.mp hxR).2 v (mem_closedInN.mpr (Or.inl rfl))
      exact (mem_closedOutN.mp hxHv).resolve_left hne
    have hR_disj_in : Disjoint R (inN G v) := by
      rw [Finset.disjoint_left]
      intro x hxR hxIn
      have hGxv : G x v := mem_inN.mp hxIn
      have hxHv := (Finset.mem_filter.mp hxR).2 v (mem_closedInN.mpr (Or.inl rfl))
      rcases mem_closedOutN.mp hxHv with rfl | hGvx
      · exact hG.1 x hGxv
      · exact hG.2 x v hGxv hGvx
    -- Induced weighted score inside `G[R]`
    let hR : V → ℝ := fun x => (∑ y ∈ outN G x ∩ R, w y) - ∑ y ∈ inN G x ∩ R, w y
    have hskew : (∑ x ∈ R, w x * hR x) = 0 := by
      have h1 : (∑ x ∈ R, w x * ∑ y ∈ outN G x ∩ R, w y) =
          ∑ x ∈ R, ∑ y ∈ R, if G x y then w x * w y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        have heq : outN G x ∩ R = R.filter (fun y => G x y) := by
          ext y; simp [mem_outN, and_comm]
        rw [heq, Finset.sum_filter]
      have h2 : (∑ x ∈ R, w x * ∑ y ∈ inN G x ∩ R, w y) =
          ∑ x ∈ R, ∑ y ∈ R, if G y x then w x * w y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        have heq : inN G x ∩ R = R.filter (fun y => G y x) := by
          ext y; simp [mem_inN, and_comm]
        rw [heq, Finset.sum_filter]
      simp_rw [hR, mul_sub, Finset.sum_sub_distrib, h1, h2]
      rw [Finset.sum_comm (s := R) (t := R) (f := fun x y => if G y x then w x * w y else 0)]
      have hcomm : (∑ y ∈ R, ∑ x ∈ R, if G y x then w x * w y else 0) =
          ∑ y ∈ R, ∑ x ∈ R, if G y x then w y * w x else 0 := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [hcomm, sub_self]
    have hhR_v : hR v = ∑ x ∈ R', w x := by
      have ho : outN G v ∩ R = R' := by
        ext x; simp only [Finset.mem_inter, mem_outN, R', Finset.mem_erase]
        exact ⟨fun ⟨hGvx, hxR⟩ => ⟨fun h => hG.1 v (h ▸ hGvx), hxR⟩,
               fun ⟨hne, hxR⟩ => ⟨hv_beats x (Finset.mem_erase.mpr ⟨hne, hxR⟩), hxR⟩⟩
      have hi : inN G v ∩ R = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hR_disj_in.symm
      dsimp only [hR]; rw [ho, hi, Finset.sum_empty, sub_zero]
    -- Find `x* ∈ R'` with `-hR x* ≥ w v`
    have hsum_R' : (∑ x ∈ R', w x * (-hR x)) = w v * ∑ x ∈ R', w x := by
      rw [← Finset.add_sum_erase R (fun x => w x * hR x) hvR] at hskew
      have : (∑ x ∈ R', w x * (-hR x)) = -(∑ x ∈ R', w x * hR x) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [this]; rw [hhR_v] at hskew; linarith
    have hex_x : ∃ x ∈ R', w v ≤ -hR x := by
      by_contra hall
      push Not at hall
      have hlt : (∑ x ∈ R', w x * (-hR x)) < ∑ x ∈ R', w x * w v :=
        Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (hall x hx).le (hw x).le)
          (by obtain ⟨x0, hx0⟩ := hR'_ne
              exact ⟨x0, hx0, mul_lt_mul_of_pos_left (hall x0 hx0) (hw x0)⟩)
      rw [← Finset.sum_mul, mul_comm] at hlt
      linarith
    obtain ⟨x, hxR', hx_score⟩ := hex_x
    have hxR : x ∈ R := Finset.mem_of_mem_erase hxR'
    -- Every `u ∈ inN G v` beats `x` (since `x ∈ R` and `R ∩ inN G v = ∅`)
    have hin_sub : inN G v ∪ (inN G x ∩ R) ⊆ inN G x := by
      intro u hu
      rcases Finset.mem_union.mp hu with huv | hux
      · have hGuv : G u v := mem_inN.mp huv
        have hxHu := (Finset.mem_filter.mp hxR).2 u (mem_closedInN.mpr (Or.inr hGuv))
        have hxu_ne : x ≠ u := fun h =>
          Finset.disjoint_left.mp hR_disj_in hxR (h ▸ huv)
        exact mem_inN.mpr ((mem_closedOutN.mp hxHu).resolve_left hxu_ne)
      · exact (Finset.mem_inter.mp hux).1
    have hdisj_in : Disjoint (inN G v) (inN G x ∩ R) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_right hR_disj_in.symm
    have hin_ge : (∑ u ∈ inN G v, w u) + (∑ u ∈ inN G x ∩ R, w u) ≤ ∑ u ∈ inN G x, w u := by
      rw [← Finset.sum_union hdisj_in]
      exact Finset.sum_le_sum_of_subset_of_nonneg hin_sub fun _ _ _ => (hw _).le
    have hout_sub : outN G x \ R ⊆ plusG G R \ R := by
      intro y hy
      obtain ⟨hy_out, hy_notR⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨mem_plusG.mpr (Or.inr ⟨x, hxR, mem_outN.mp hy_out⟩), hy_notR⟩
    have hout_split : (∑ y ∈ outN G x \ R, w y) + (∑ y ∈ outN G x ∩ R, w y) = ∑ y ∈ outN G x, w y := by
      have heq : outN G x \ (outN G x ∩ R) = outN G x \ R := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [← heq]
      exact Finset.sum_sdiff Finset.inter_subset_left
    have hexp_ge : (∑ y ∈ outN G x \ R, w y) ≤ expW G w R :=
      Finset.sum_le_sum_of_subset_of_nonneg hout_sub fun _ _ _ => (hw _).le
    have hbal_x := hbal x
    have hbal_v := hbal v
    dsimp only [hR] at hx_score
    linarith

/-- Summed form of Theorem 7.5(b): `e_G(w) ≤ Φ_w(R_G)` for every balanced `(G, w)` (`w > 0`). -/
theorem balanced_phiW_residual_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (hG : IsOrientedRel G)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hbal : ∀ v : V, (∑ y ∈ outN G v, w y) = ∑ x ∈ inN G v, w x) :
    (∑ u : V, ∑ v ∈ outN G u, w u * w v) ≤ phiW_residual G G w := by
  unfold phiW_residual
  calc ∑ u : V, ∑ v ∈ outN G u, w u * w v
      = ∑ u : V, w u * ∑ v ∈ outN G u, w v := Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ u : V, w u * expW G w (residualSet G G u) := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hw u).le
        have h := balanced_residual_expW_ge G hG w hw hbal u
        have hadd : (0 : ℝ) ≤ if residualSet G G u = {u} then 0 else w u := by
          split_ifs; exact le_rfl; exact (hw u).le
        linarith

/-- Identity `Φ_w(G) = wᵀ N₂(G) w` for every oriented graph `G`. -/
lemma phiW_self_eq_exactSecondN {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (w : V → ℝ) :
    phiW G G w = ∑ u : V, ∑ v ∈ exactSecondN G u, w u * w v := by
  unfold phiW expW
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  have hset : plusG G (closedOutN G u) \ closedOutN G u = exactSecondN G u := by
    ext v
    simp only [Finset.mem_sdiff, mem_plusG, mem_closedOutN, mem_exactSecondN]
    constructor
    · rintro ⟨(h | ⟨x, (rfl | hGux), hGxv⟩), hnot⟩
      · exact absurd h hnot
      · exact absurd (Or.inr hGxv) hnot
      · push Not at hnot
        exact ⟨hnot.1, hnot.2, ⟨x, hGux, hGxv⟩⟩
    · rintro ⟨huv, hnotG, ⟨x, hGux, hGxv⟩⟩
      exact ⟨Or.inr ⟨x, Or.inr hGux, hGxv⟩, fun h => h.elim huv hnotG⟩
  rw [hset]

/-- **Theorem 7.5(c) (Unconditional Weighted Conjecture E for All `w`-Saturated Balanced Oriented Graphs):**
    If `(G, w)` is balanced (`w > 0`) and `G` is `w`-saturated, then
    `wᵀ A_G w ≤ wᵀ N₂(G) w` unconditionally. -/
theorem weighted_conjE_of_saturated_balanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (hG : IsOrientedRel G)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hbal : ∀ v : V, (∑ y ∈ outN G v, w y) = ∑ x ∈ inN G v, w x)
    (hSat : IsWSaturated G G w) :
    (∑ u : V, ∑ v ∈ outN G u, w u * w v) ≤ ∑ u : V, ∑ v ∈ exactSecondN G u, w u * w v := by
  have h1 := balanced_phiW_residual_ge G hG w hw hbal
  have h2 := weighted_bcct_contraction G G ⟨hG, fun _ _ h => h⟩ w hw hSat
  rw [phiW_self_eq_exactSecondN G w] at h2
  exact h1.trans h2

/-- Immediate twin-functional corollary: `Ψ(G, w, c) ≥ 0` for all `w`-saturated balanced oriented graphs
    and every real shift `c ∈ ℝ`. -/
theorem mquadShift_of_saturated_balanced {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : V → V → Prop) [DecidableRel G] (hG : IsOrientedRel G)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hbal : ∀ v : V, (∑ y ∈ outN G v, w y) = ∑ x ∈ inN G v, w x)
    (hSat : IsWSaturated G G w) (c : ℝ) :
    0 ≤ mquadShift G w c :=
  mquadShift_of_conjectureE_nonneg G w (fun v => (hw v).le) c
    (weighted_conjE_of_saturated_balanced G hG w hw hbal hSat)

/-- **Explicit Family Verification in Theorem 7.5(c):** Every tight circulant
    `C_{3r+1}(1, ..., r)` (`r ≥ 1`) is `1`-saturated (`IsWSaturated`), hence satisfies
    Conjecture E and `Ψ ≥ 0` directly via Theorem 7.5(c). -/
theorem tightCirculant_q3_saturated (r : ℕ) (hr : 1 ≤ r) :
    let n := 3 * r + 1
    let G : Fin n → Fin n → Prop := fun i j =>
      let d := (j.val + n - i.val) % n
      1 ≤ d ∧ d ≤ r
    IsOrientedRel G ∧ IsWSaturated G G (fun _ => 1) := by
  classical
  intro n G
  have hn_pos : 0 < n := by omega
  have hG_ori : IsOrientedRel G := by
    refine ⟨fun v hv => ?_, fun u v huv hvu => ?_⟩
    · dsimp only [G] at hv
      have h0 : (v.val + n - v.val) % n = 0 := by
        rw [Nat.add_sub_cancel_left, Nat.mod_self]
      omega
    · dsimp only [G] at huv hvu
      have h1 : (v.val + n - u.val) % n + (u.val + n - v.val) % n = n := by
        have hsum : ((v.val + n - u.val) + (u.val + n - v.val)) = 2 * n := by omega
        by_cases hlt : u.val < v.val
        · have ha : (v.val + n - u.val) % n = v.val - u.val := by
            have : v.val + n - u.val = (v.val - u.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hb : (u.val + n - v.val) % n = u.val + n - v.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
        · have hgt : v.val < u.val := by
            by_contra heq
            have hveq : u.val = v.val := by omega
            rw [hveq, Nat.add_sub_cancel_left, Nat.mod_self] at huv
            omega
          have ha : (v.val + n - u.val) % n = v.val + n - u.val :=
            Nat.mod_eq_of_lt (by omega)
          have hb : (u.val + n - v.val) % n = u.val - v.val := by
            have : u.val + n - v.val = (u.val - v.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      omega
  refine ⟨hG_ori, ?_⟩
  intro H _ hExt
  unfold phiW
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [one_mul]
  -- Let `S = H_z \ G_z`; every `s ∈ S` has cyclic distance `d(z, s) ∈ [r + 1, 2r]`
  let S : Finset (Fin n) := closedOutN H z \ closedOutN G z
  have hGz_sub : closedOutN G z ⊆ closedOutN H z := fun x hx => by
    rcases mem_closedOutN.mp hx with rfl | hGzx
    · exact mem_closedOutN.mpr (Or.inl rfl)
    · exact mem_closedOutN.mpr (Or.inr (hExt.2 z x hGzx))
  have hHz_eq : closedOutN H z = closedOutN G z ∪ S := (Finset.union_sdiff_of_subset hGz_sub).symm
  rw [expW_eq_sub, expW_eq_sub]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hS : S = ∅
  · rw [hHz_eq, hS, Finset.union_empty]
  · -- Pick `sMax ∈ S` maximizing cyclic distance `d(z, s) = (s + n - z) % n ∈ [r + 1, 2r]`
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    let dist : Fin n → ℕ := fun x => (x.val + n - z.val) % n
    have hS_dist : ∀ s ∈ S, r + 1 ≤ dist s ∧ dist s ≤ 2 * r := by
      intro s hs
      obtain ⟨hsH, hsNotG⟩ := Finset.mem_sdiff.mp hs
      have hsz : s ≠ z := fun h => hsNotG (h ▸ mem_closedOutN.mpr (Or.inl rfl))
      have hHzs : H z s := (mem_closedOutN.mp hsH).resolve_left hsz
      have hnotGzs : ¬ G z s := fun h => hsNotG (mem_closedOutN.mpr (Or.inr h))
      have hnotGsz : ¬ G s z := fun h => hExt.1.2 z s hHzs (hExt.2 s z h)
      have hd_lt : dist s < n := Nat.mod_lt _ hn_pos
      have hd_pos : 1 ≤ dist s := by
        by_contra h0
        have hmod0 : (s.val + n - z.val) % n = 0 := by dsimp only [dist] at h0; omega
        have : s.val = z.val := by
          have hs_lt := s.isLt; have hz_lt := z.isLt
          by_cases hlt : z.val ≤ s.val
          · have : (s.val + n - z.val) = (s.val - z.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod0; omega
        exact hsz (Fin.ext this)
      have hd_gt_r : r + 1 ≤ dist s := by
        by_contra hle; exact hnotGzs ⟨hd_pos, by dsimp only [dist] at hle; omega⟩
      have hrev_sum : dist s + (z.val + n - s.val) % n = n := by
        dsimp only [dist]
        by_cases hlt : z.val < s.val
        · have ha : (s.val + n - z.val) % n = s.val - z.val := by
            have : s.val + n - z.val = (s.val - z.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hb : (z.val + n - s.val) % n = z.val + n - s.val := Nat.mod_eq_of_lt (by omega)
          omega
        · have hgt : s.val < z.val := by
            have : s.val ≠ z.val := fun h => hsz (Fin.ext h)
            omega
          have ha : (s.val + n - z.val) % n = s.val + n - z.val := Nat.mod_eq_of_lt (by omega)
          have hb : (z.val + n - s.val) % n = z.val - s.val := by
            have : z.val + n - s.val = (z.val - s.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have hd_le_2r : dist s ≤ 2 * r := by
        by_contra hgt
        exact hnotGsz ⟨by omega, by omega⟩
      exact ⟨hd_gt_r, hd_le_2r⟩
    obtain ⟨sMax, hsMax_mem, hsMax_max⟩ := Finset.exists_max_image S dist hSne
    have hsm_rng := hS_dist sMax hsMax_mem
    -- Bound `S.card ≤ dist sMax - r` via injection `dist : S → Icc (r + 1) (dist sMax)`
    have hdist_inj : Set.InjOn dist (S : Set (Fin n)) := by
      intro a _ b _ hab
      dsimp only [dist] at hab
      apply Fin.ext
      by_cases ha : z.val ≤ a.val <;> by_cases hb : z.val ≤ b.val
      · have h1 : (a.val + n - z.val) % n = a.val - z.val := by
          have : a.val + n - z.val = (a.val - z.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + n - z.val) % n = b.val - z.val := by
          have : b.val + n - z.val = (b.val - z.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (a.val + n - z.val) % n = a.val - z.val := by
          have : a.val + n - z.val = (a.val - z.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + n - z.val) % n = b.val + n - z.val := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (a.val + n - z.val) % n = a.val + n - z.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (b.val + n - z.val) % n = b.val - z.val := by
          have : b.val + n - z.val = (b.val - z.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (a.val + n - z.val) % n = a.val + n - z.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (b.val + n - z.val) % n = b.val + n - z.val := Nat.mod_eq_of_lt (by omega)
        omega
    have hS_card : S.card ≤ dist sMax - r := by
      have hsub : S.image dist ⊆ Finset.Icc (r + 1) (dist sMax) := by
        intro d hd
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_Icc.mpr ⟨(hS_dist s hs).1, hsMax_max s hs⟩
      calc S.card = (S.image dist).card := (Finset.card_image_of_injOn hdist_inj).symm
        _ ≤ (Finset.Icc (r + 1) (dist sMax)).card := Finset.card_le_card hsub
        _ = dist sMax - r := by rw [Nat.card_Icc]; omega
    -- Every `k ∈ Icc (2*r + 1) (dist sMax + r)` produces a distinct new vertex `y_k = (z + k) % n ∈ (H_z)^+ \ (G_z)^+`
    let mkV : ℕ → Fin n := fun k => ⟨(z.val + k) % n, Nat.mod_lt _ hn_pos⟩
    have hmkV_dist : ∀ k, k < n → dist (mkV k) = k := by
      intro k hk
      dsimp only [dist, mkV]
      by_cases hlt : z.val + k < n
      · rw [Nat.mod_eq_of_lt hlt]
        have : z.val + k + n - z.val = k + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hmod : (z.val + k) % n = z.val + k - n := by
          have hz_lt := z.isLt
          calc (z.val + k) % n = ((z.val + k - n) + n) % n := by
                congr 1; omega
            _ = (z.val + k - n) % n := Nat.add_mod_right _ _
            _ = z.val + k - n := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h2 : z.val + k - n + n - z.val = k := by omega
        rw [h2, Nat.mod_eq_of_lt hk]
    let I : Finset ℕ := Finset.Icc (2 * r + 1) (dist sMax + r)
    have hI_inj : Set.InjOn mkV (I : Set ℕ) := by
      intro k1 hk1 k2 hk2 heq
      have h1 := hmkV_dist k1 (by have := (Finset.mem_Icc.mp hk1).2; omega)
      have h2 := hmkV_dist k2 (by have := (Finset.mem_Icc.mp hk2).2; omega)
      rw [heq] at h1; linarith
    have hI_maps : I.image mkV ⊆ plusG G (closedOutN H z) \ plusG G (closedOutN G z) := by
      intro y hy
      obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hkI
      have hk_lt : k < n := by omega
      have hdk : dist (mkV k) = k := hmkV_dist k hk_lt
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · -- `mkV k ∈ (H_z)^+` via `sMax ∈ H_z` and `G sMax (mkV k)`
        have hstep : G sMax (mkV k) := by
          dsimp only [G]
          have hmod : ((mkV k).val + n - sMax.val) % n = k - dist sMax := by
            have h1 : (mkV k).val % n = (z.val + k) % n := by simp [mkV]
            have h2 : sMax.val % n = (z.val + dist sMax) % n := by
              have hs_lt := sMax.isLt; have hz_lt := z.isLt
              have hs_eq : mkV (dist sMax) = sMax := by
                apply Fin.ext
                dsimp only [mkV, dist]
                by_cases hle : z.val ≤ sMax.val
                · have hsub : sMax.val + n - z.val = (sMax.val - z.val) + n := by omega
                  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : sMax.val - z.val < n)]
                  have : z.val + (sMax.val - z.val) = sMax.val := by omega
                  rw [this, Nat.mod_eq_of_lt hs_lt]
                · rw [Nat.mod_eq_of_lt (by omega : sMax.val + n - z.val < n)]
                  have : z.val + (sMax.val + n - z.val) = sMax.val + n := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
              have hv := congrArg Fin.val hs_eq.symm
              dsimp only [mkV] at hv
              rw [Nat.mod_eq_of_lt hs_lt]; exact hv
            -- Compute `((mkV k).val + n - sMax.val) % n` directly using `k - dist sMax`
            have hsum_eq : (mkV k).val + n - sMax.val ≡ k - dist sMax [MOD n] := by
              have hC : (mkV k).val + n - sMax.val + sMax.val = (mkV k).val + n := by omega
              have hD : (k - dist sMax) + (z.val + dist sMax) = z.val + k := by omega
              have hLHS : ((mkV k).val + n - sMax.val + sMax.val) % n = (z.val + k) % n := by
                rw [hC, Nat.add_mod_right]; exact h1
              have hRHS : ((k - dist sMax) + sMax.val) % n = (z.val + k) % n := by
                calc ((k - dist sMax) + sMax.val) % n
                    = ((k - dist sMax) + sMax.val % n) % n := by rw [Nat.add_mod_mod]
                  _ = ((k - dist sMax) + (z.val + dist sMax) % n) % n := by rw [h2]
                  _ = ((k - dist sMax) + (z.val + dist sMax)) % n := by rw [Nat.add_mod_mod]
                  _ = (z.val + k) % n := by rw [hD]
              exact Nat.ModEq.add_right_cancel' sMax.val (hLHS.trans hRHS.symm)
            exact Eq.trans hsum_eq (Nat.mod_eq_of_lt (by omega))
          rw [hmod]; omega
        exact mem_plusG.mpr (Or.inr ⟨sMax, (Finset.mem_sdiff.mp hsMax_mem).1, hstep⟩)
      · -- `mkV k ∉ (G_z)^+` because every vertex in `(G_z)^+` has `dist ≤ 2 * r < k`
        intro hmem
        have hle_2r : dist (mkV k) ≤ 2 * r := by
          rcases mem_plusG.mp hmem with hGz | ⟨x, hxGz, hGxy⟩
          · rcases mem_closedOutN.mp hGz with heq | hGzx
            · rw [heq]; dsimp only [dist]; rw [Nat.add_sub_cancel_left, Nat.mod_self]; omega
            · exact le_trans hGzx.2 (by omega)
          · have hdx : dist x ≤ r := by
              rcases mem_closedOutN.mp hxGz with rfl | hGzx
              · dsimp only [dist]; rw [Nat.add_sub_cancel_left, Nat.mod_self]; omega
              · exact hGzx.2
            have hstep_le : ((mkV k).val + n - x.val) % n ≤ r := hGxy.2
            have hmod_add : (dist x + ((mkV k).val + n - x.val) % n) % n = dist (mkV k) := by
              dsimp only [dist]
              rw [Nat.mod_add_mod, Nat.add_mod_mod]
              have hadd : (x.val + n - z.val) + ((mkV k).val + n - x.val) = ((mkV k).val + n - z.val) + n := by
                omega
              rw [hadd, Nat.add_mod_right]
            rw [Nat.mod_eq_of_lt (by omega)] at hmod_add
            omega
        omega
    have hplus_card : (plusG G (closedOutN G z)).card + (dist sMax - r) ≤
        (plusG G (closedOutN H z)).card := by
      have hsub_plus : plusG G (closedOutN G z) ⊆ plusG G (closedOutN H z) := by
        intro y hy
        rcases mem_plusG.mp hy with h | ⟨x, hx, hGxy⟩
        · exact mem_plusG.mpr (Or.inl (hGz_sub h))
        · exact mem_plusG.mpr (Or.inr ⟨x, hGz_sub hx, hGxy⟩)
      have hcard_sdiff : (plusG G (closedOutN G z)).card +
          (plusG G (closedOutN H z) \ plusG G (closedOutN G z)).card =
          (plusG G (closedOutN H z)).card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hsub_plus
      have hI_card : (I.image mkV).card = dist sMax - r := by
        rw [Finset.card_image_of_injOn hI_inj, Nat.card_Icc]; omega
      have hle := Finset.card_le_card hI_maps
      omega
    have hHz_card : (closedOutN H z).card = (closedOutN G z).card + S.card := by
      rw [hHz_eq, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have hnat_ineq : (plusG G (closedOutN G z)).card + (closedOutN H z).card ≤
        (plusG G (closedOutN H z)).card + (closedOutN G z).card := by omega
    have hreal : ((plusG G (closedOutN G z)).card : ℝ) + ((closedOutN H z).card : ℝ) ≤
        ((plusG G (closedOutN H z)).card : ℝ) + ((closedOutN G z).card : ℝ) := by
      exact_mod_cast hnat_ineq
    linarith

/-! ### Part C: Theorem 7.6 — Arc-Peeling Monotonicity, Regular-Tournament Embedding,
    Bipartite Arc-to-`N₂` Structure, & Universal Cycle Subgraph Expansion -/

/-- Unweighted absolute-divergence functional `Φ_abs(D) = |N₂(D)| - |A(D)| + ∑_v |h_D(v)|`. -/
def unweightedPhiAbs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℝ :=
  (∑ u : V, ((exactSecondN D u).card : ℝ)) - (∑ u : V, ((outN D u).card : ℝ)) +
    ∑ v : V, |((outN D v).card : ℝ) - ((inN D v).card : ℝ)|

/-- **Theorem 7.6(a) (3-Line Arc-Peeling Monotonicity):**
    Deleting any arc `e = (u, v)` with `h_D(u) > 0` and `h_D(v) < 0` never increases `Φ_abs`. -/
theorem arcPeel_mono {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    {u v : V} (huv : D u v)
    (hu_pos : (inN D u).card < (outN D u).card)
    (hv_neg : (outN D v).card < (inN D v).card) :
    unweightedPhiAbs (fun a b => D a b ∧ ¬ (a = u ∧ b = v)) ≤ unweightedPhiAbs D := by
  classical
  let D' : V → V → Prop := fun a b => D a b ∧ ¬ (a = u ∧ b = v)
  have hne : u ≠ v := fun h => hD.1 u (h ▸ huv)
  have hupd := unweighted_score_eraseOne huv hne
  -- 1. `|A(D')| = |A(D)| - 1`
  have hA : (∑ x : V, ((outN D' x).card : ℝ)) + 1 = ∑ x : V, ((outN D x).card : ℝ) := by
    have hnat : (∑ x : V, (outN D' x).card) + 1 = ∑ x : V, (outN D x).card := hupd.2
    exact_mod_cast hnat
  -- 2. `∑ |h_{D'}| = ∑ |h_D| - 2`
  have hH : (∑ x : V, |((outN D' x).card : ℝ) - ((inN D' x).card : ℝ)|) + 2 =
      ∑ x : V, |((outN D x).card : ℝ) - ((inN D x).card : ℝ)| := by
    have hpt : ∀ x : V,
        |((outN D' x).card : ℝ) - ((inN D' x).card : ℝ)| +
          (if x = u then 1 else 0) + (if x = v then 1 else 0) =
        |((outN D x).card : ℝ) - ((inN D x).card : ℝ)| := by
      intro x
      have hs := hupd.1 x
      unfold posetScore at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
      rw [hs]
      by_cases hxu : x = u
      · rw [hxu]
        simp only [ite_true, hne, ite_false, add_zero]
        have hu1 : (1 : ℝ) ≤ ((outN D u).card : ℝ) - ((inN D u).card : ℝ) := by
          have : (inN D u).card + 1 ≤ (outN D u).card := hu_pos
          have : ((inN D u).card : ℝ) + 1 ≤ ((outN D u).card : ℝ) := by exact_mod_cast this
          linarith
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
      · by_cases hxv : x = v
        · rw [hxv]
          simp only [hne.symm, ite_false, ite_true, sub_zero, add_zero]
          have hv1 : ((outN D v).card : ℝ) - ((inN D v).card : ℝ) ≤ -1 := by
            have : (outN D v).card + 1 ≤ (inN D v).card := hv_neg
            have : ((outN D v).card : ℝ) + 1 ≤ ((inN D v).card : ℝ) := by exact_mod_cast this
            linarith
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
        · simp [hxu, hxv]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt x
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    linarith
  -- 3. `|N₂(D')| ≤ |N₂(D)| + 1` (at most the deleted pair `(u, v)` can enter `N₂(D') \ N₂(D)`)
  have hN2 : (∑ x : V, ((exactSecondN D' x).card : ℝ)) ≤
      (∑ x : V, ((exactSecondN D x).card : ℝ)) + 1 := by
    have hpt : ∀ x : V, (exactSecondN D' x).card ≤
        (exactSecondN D x).card + (if x = u then 1 else 0) := by
      intro x
      by_cases hxu : x = u
      · rw [hxu, ite_eq_left rfl]
        have hsub : exactSecondN D' u ⊆ insert v (exactSecondN D u) := by
          intro y hy
          obtain ⟨huy, hnotD', z, hD'uz, hD'zy⟩ := mem_exactSecondN.mp hy
          by_cases hyv : y = v
          · exact Finset.mem_insert.mpr (Or.inl hyv)
          · refine Finset.mem_insert.mpr (Or.inr (mem_exactSecondN.mpr ⟨huy, ?_, z, hD'uz.1, hD'zy.1⟩))
            intro hDuy
            exact hnotD' ⟨hDuy, fun h => hyv h.2⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · rw [ite_eq_right hxu, add_zero]
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨hxy, hnotD', z, hD'xz, hD'zy⟩ := mem_exactSecondN.mp hy
        refine mem_exactSecondN.mpr ⟨hxy, ?_, z, hD'xz.1, hD'zy.1⟩
        intro hDxy
        exact hnotD' ⟨hDxy, fun h => hxu h.1⟩
    have hnat : (∑ x : V, (exactSecondN D' x).card) ≤
        (∑ x : V, (exactSecondN D x).card) + 1 := by
      calc ∑ x : V, (exactSecondN D' x).card
          ≤ ∑ x : V, ((exactSecondN D x).card + if x = u then 1 else 0) :=
            Finset.sum_le_sum fun x _ => hpt x
        _ = (∑ x : V, (exactSecondN D x).card) + 1 := by
            simp [Finset.sum_add_distrib]
    exact_mod_cast hnat
  unfold unweightedPhiAbs
  linarith

/-- **Theorem 7.6(a) Reduction Corollary:**
    If some oriented graph on `V` violates `Φ_abs(D) ≥ 0`, then there exists an oriented graph `D'`
    on `V` with `Φ_abs(D') < 0` and ZERO arcs from `{h > 0}` to `{h < 0}`. -/
theorem exists_min_phiAbs_no_pos_to_neg_arc {V : Type*} [Fintype V] [DecidableEq V]
    (D0 : V → V → Prop) [DecidableRel D0] (hD0 : IsOrientedRel D0)
    (hneg0 : unweightedPhiAbs D0 < 0) :
    ∃ (D : V → V → Prop) (_ : DecidableRel D),
      IsOrientedRel D ∧ unweightedPhiAbs D < 0 ∧
      ∀ u v : V, D u v → ¬ ((inN D u).card < (outN D u).card ∧ (outN D v).card < (inN D v).card) := by
  classical
  let Bad : Finset (V → V → Bool) :=
    Finset.univ.filter fun B =>
      IsOrientedRel (fun a b => B a b = true) ∧
      unweightedPhiAbs (fun a b => B a b = true) < 0
  have hBad_ne : Bad.Nonempty := by
    let B0 : V → V → Bool := fun a b => decide (D0 a b)
    refine ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [B0] using hD0
    · simpa [B0] using hneg0
  obtain ⟨B, hB_mem, hB_min⟩ :=
    Finset.exists_min_image Bad (fun B => posetEdgeCard (fun a b => B a b = true)) hBad_ne
  let D : V → V → Prop := fun a b => B a b = true
  obtain ⟨hD_ori, hD_neg⟩ := (Finset.mem_filter.mp hB_mem).2
  refine ⟨D, inferInstance, hD_ori, hD_neg, ?_⟩
  intro u v huv ⟨hu_pos, hv_neg⟩
  let B' : V → V → Bool := fun a b => decide (D a b ∧ ¬ (a = u ∧ b = v))
  have hB'_ori : IsOrientedRel (fun a b => B' a b = true) := by
    refine ⟨fun x hx => ?_, fun a b hab hba => ?_⟩
    · exact hD_ori.1 x (of_decide_eq_true hx).1
    · exact hD_ori.2 a b (of_decide_eq_true hab).1 (of_decide_eq_true hba).1
  have hB'_neg : unweightedPhiAbs (fun a b => B' a b = true) < 0 := by
    have hle := arcPeel_mono D hD_ori huv hu_pos hv_neg
    have hphi_eq : unweightedPhiAbs (fun a b => B' a b = true) =
        unweightedPhiAbs (fun a b => D a b ∧ ¬ (a = u ∧ b = v)) := by
      unfold unweightedPhiAbs
      have h1 : ∀ x : V, exactSecondN (fun a b => B' a b = true) x =
          exactSecondN (fun a b => D a b ∧ ¬ (a = u ∧ b = v)) x := fun x => by
        ext y; simp only [mem_exactSecondN, B', decide_eq_true_eq]
      have h2 : ∀ x : V, outN (fun a b => B' a b = true) x =
          outN (fun a b => D a b ∧ ¬ (a = u ∧ b = v)) x := fun x => by
        ext y; simp only [mem_outN, B', decide_eq_true_eq]
      have h3 : ∀ x : V, inN (fun a b => B' a b = true) x =
          inN (fun a b => D a b ∧ ¬ (a = u ∧ b = v)) x := fun x => by
        ext y; simp only [mem_inN, B', decide_eq_true_eq]
      simp only [h1, h2, h3]
    rw [hphi_eq]; linarith
  have hB'_mem : B' ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'_ori, hB'_neg⟩
  have hmin := hB_min B' hB'_mem
  have hupd := unweighted_score_eraseOne huv (fun h => hD_ori.1 u (h ▸ huv))
  have hcard_upd : posetEdgeCard (fun a b => D a b ∧ ¬ (a = u ∧ b = v)) + 1 = posetEdgeCard D := hupd.2
  have heq_card : posetEdgeCard (fun a b => B' a b = true) =
      posetEdgeCard (fun a b => D a b ∧ ¬ (a = u ∧ b = v)) := by
    unfold posetEdgeCard; refine Finset.sum_congr rfl fun x _ => congrArg Finset.card ?_
    ext y; simp only [mem_outN, B', decide_eq_true_eq]
  rw [heq_card] at hmin
  change posetEdgeCard D ≤ posetEdgeCard (fun a b => D a b ∧ ¬ (a = u ∧ b = v)) at hmin
  omega

/-- Every finite simple undirected graph with all even degrees admits an Eulerian orientation. -/
private lemma exists_eulerian_orientation_of_even_deg {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ m : ℕ, ∀ (U : V → V → Prop) [DecidableRel U],
      (∀ v, ¬ U v v) → (∀ u v, U u v → U v u) →
      (∀ v, Even (outN U v).card) → (∑ v : V, (outN U v).card) = m →
      ∃ (E : V → V → Prop) (_ : DecidableRel E),
        IsOrientedRel E ∧ (∀ u v, U u v ↔ E u v ∨ E v u) ∧
        (∀ v, (outN E v).card = (inN E v).card) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U _ hirr hsym heven hm
    by_cases hm0 : m = 0
    · refine ⟨fun _ _ => False, inferInstance, ⟨fun _ h => h, fun _ _ h _ => h⟩, ?_, ?_⟩
      · intro u v
        simp only [or_self, iff_false]
        intro hUuv
        have hpos : 0 < ∑ x : V, (outN U x).card :=
          Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨u, Finset.mem_univ u, Finset.card_pos.mpr ⟨v, mem_outN.mpr hUuv⟩⟩
        omega
      · intro v; simp [outN, inN]
    · -- Since `m > 0`, pick a starting edge `U v0 v1` and walk greedily without backtracking
      have hex_edge : ∃ v0 v1 : V, U v0 v1 := by
        obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑ v : V, (outN U v).card) ≠ 0)
        obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hv0)
        exact ⟨v0, v1, mem_outN.mp hv1⟩
      obtain ⟨v0, v1, hUv01⟩ := hex_edge
      -- Every vertex with ≥ 1 neighbor has ≥ 2 neighbors (since degree is even), so we can pick a neighbor ≠ prev!
      have hnext_exists : ∀ (cur prev : V), U prev cur → ∃ nxt : V, U cur nxt ∧ nxt ≠ prev := by
        intro cur prev hpc
        have hprev_mem : prev ∈ outN U cur := mem_outN.mpr (hsym prev cur hpc)
        have hcard_ge1 : 1 ≤ (outN U cur).card := Finset.one_le_card.mpr ⟨prev, hprev_mem⟩
        obtain ⟨k, hk⟩ := heven cur
        have hcard_ge2 : 2 ≤ (outN U cur).card := by omega
        have herase_pos : 0 < ((outN U cur).erase prev).card := by
          rw [Finset.card_erase_of_mem hprev_mem]; omega
        obtain ⟨nxt, hnxt⟩ := Finset.card_pos.mp herase_pos
        exact ⟨nxt, mem_outN.mp (Finset.mem_of_mem_erase hnxt), (Finset.mem_erase.mp hnxt).1⟩
      -- Recursively build a non-backtracking walk `w : ℕ → V`
      let step : {p : V × V // U p.1 p.2} → {p : V × V // U p.1 p.2} := fun ⟨⟨prev, cur⟩, hpc⟩ =>
        let h := hnext_exists cur prev hpc
        ⟨⟨cur, Classical.choose h⟩, (Classical.choose_spec h).1⟩
      let seq : ℕ → {p : V × V // U p.1 p.2} := fun k => Nat.iterate step k ⟨⟨v0, v1⟩, hUv01⟩
      let w : ℕ → V := fun k => (seq k).1.1
      have hw_edge : ∀ k : ℕ, U (w k) (w (k + 1)) := by
        intro k
        have hsucc : (seq (k + 1)).1.1 = (seq k).1.2 := by
          simp only [seq, Function.iterate_succ_apply']
          rfl
        dsimp only [w]
        rw [hsucc]; exact (seq k).2
      have hw_noback : ∀ k : ℕ, w (k + 2) ≠ w k := by
        intro k
        have h1 : w (k + 2) = (seq (k + 1)).1.2 := by
          simp only [w, seq, Function.iterate_succ_apply']; rfl
        have h2 : (seq (k + 1)).1.2 = Classical.choose (hnext_exists (seq k).1.2 (seq k).1.1 (seq k).2) := by
          simp only [seq, Function.iterate_succ_apply']; rfl
        rw [h1, h2]
        exact (Classical.choose_spec (hnext_exists (seq k).1.2 (seq k).1.1 (seq k).2)).2
      -- By pigeonhole on `Fin (Fintype.card V + 1)`, find a repeated vertex with minimum span `L = j - i ≥ 3`
      have hrep : ∃ i j : ℕ, i < j ∧ w i = w j := by
        have hnotinj : ¬ Function.Injective (fun t : Fin (Fintype.card V + 1) => w t.val) := by
          intro hinj
          have hcard := Fintype.card_le_of_injective _ hinj
          simp at hcard
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨a, b, hab, hne⟩ := hnotinj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨a.val, b.val, hlt, hab⟩
        · exact ⟨b.val, a.val, hgt, hab.symm⟩
      -- Pick minimum span `L = j - i > 0` among all pairs with `i < j ∧ w i = w j`
      let Pspan : ℕ → Prop := fun L => 0 < L ∧ ∃ i : ℕ, w i = w (i + L)
      have hex_span : ∃ L, Pspan L := by
        obtain ⟨i, j, hij, hEq⟩ := hrep
        exact ⟨j - i, by omega, i, by rwa [Nat.add_sub_of_le hij.le]⟩
      let L := Nat.find hex_span
      obtain ⟨hL_pos, i0, hi0_eq⟩ := Nat.find_spec hex_span
      have hL_ge3 : 3 ≤ L := by
        change w i0 = w (i0 + L) at hi0_eq
        by_contra hlt3
        have h12 : L = 1 ∨ L = 2 := by omega
        rcases h12 with h1 | h2
        · rw [h1] at hi0_eq; exact hirr (w i0) (hi0_eq ▸ hw_edge i0)
        · rw [h2] at hi0_eq; exact hw_noback i0 hi0_eq.symm
      -- Vertices `c(t) = w(i0 + t)` for `t : Fin L` are pairwise distinct!
      let c : Fin L → V := fun t => w (i0 + t.val)
      have hc_inj : Function.Injective c := by
        intro a b hab
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hsmall : Pspan (b.val - a.val) :=
            ⟨by omega, i0 + a.val, by
              have : i0 + a.val + (b.val - a.val) = i0 + b.val := by omega
              rw [this]; exact hab⟩
          exact Nat.find_min hex_span (by omega : b.val - a.val < L) hsmall
        · have hsmall : Pspan (a.val - b.val) :=
            ⟨by omega, i0 + b.val, by
              have : i0 + b.val + (a.val - b.val) = i0 + a.val := by omega
              rw [this]; exact hab.symm⟩
          exact Nat.find_min hex_span (by omega : a.val - b.val < L) hsmall
      let nxtIdx : Fin L → Fin L := fun t => ⟨(t.val + 1) % L, Nat.mod_lt _ hL_pos⟩
      have hnxt_eq : ∀ t : Fin L, c (nxtIdx t) = w (i0 + t.val + 1) := by
        intro t
        dsimp only [c, nxtIdx]
        by_cases hlt : t.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt, add_assoc]
        · have hlast : t.val + 1 = L := by omega
          rw [hlast, Nat.mod_self, add_zero, add_assoc, hlast]
          exact hi0_eq
      have hc_edge : ∀ t : Fin L, U (c t) (c (nxtIdx t)) := by
        intro t; rw [hnxt_eq t]; exact hw_edge (i0 + t.val)
      -- Directed cycle `Cdir` and undirected cycle `Cund`
      let Cdir : V → V → Prop := fun a b => ∃ t : Fin L, a = c t ∧ b = c (nxtIdx t)
      have hCdir_ori : IsOrientedRel Cdir := by
        refine ⟨?_, ?_⟩
        · rintro v ⟨t, rfl, heq⟩
          have h1 := hc_inj heq
          have h2 : t.val = (t.val + 1) % L := congrArg Fin.val h1
          by_cases hlt : t.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · have : t.val + 1 = L := by omega
            rw [this, Nat.mod_self] at h2; omega
        · rintro a b ⟨t1, rfl, rfl⟩ ⟨t2, h21, h22⟩
          have heq1 : nxtIdx t1 = t2 := hc_inj h21
          have heq2 : t1 = nxtIdx t2 := hc_inj h22
          rw [← heq1] at heq2
          have hval : t1.val = ((t1.val + 1) % L + 1) % L := congrArg Fin.val heq2
          have hmod : (t1.val + 2) % L = t1.val := by
            have hstep : ((t1.val + 1) % L + 1) % L = (t1.val + 2) % L := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
            rw [← hstep, ← hval]
          by_cases hlt : t1.val + 2 < L
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have : t1.val + 2 = (t1.val + 2 - L) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      let U' : V → V → Prop := fun a b => U a b ∧ ¬ Cdir a b ∧ ¬ Cdir b a
      have hC_out : ∀ v : V, (outN Cdir v).card = if ∃ t : Fin L, v = c t then 1 else 0 := by
        intro v
        split_ifs with hv
        · obtain ⟨t, rfl⟩ := hv
          have heq : outN Cdir (c t) = {c (nxtIdx t)} := by
            ext b; simp only [mem_outN, Finset.mem_singleton, Cdir]
            exact ⟨fun ⟨t', h1, h2⟩ => by rw [(hc_inj h1).symm] at h2; exact h2,
                   fun h => ⟨t, rfl, h⟩⟩
          rw [heq, Finset.card_singleton]
        · have heq : outN Cdir v = ∅ := by
            ext b; simp only [mem_outN, Finset.notMem_empty, iff_false, Cdir]
            rintro ⟨t, rfl, _⟩; exact hv ⟨t, rfl⟩
          rw [heq, Finset.card_empty]
      have hC_in : ∀ v : V, (inN Cdir v).card = if ∃ t : Fin L, v = c t then 1 else 0 := by
        intro v
        have hnxt_bij : Function.Bijective nxtIdx := by
          refine (Fintype.bijective_iff_injective_and_card nxtIdx).mpr ⟨fun a b hab => ?_, rfl⟩
          have hv : (a.val + 1) % L = (b.val + 1) % L := congrArg Fin.val hab
          apply Fin.ext
          by_cases ha : a.val + 1 < L <;> by_cases hb : b.val + 1 < L
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
          · have : b.val + 1 = L := by omega
            rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at hv; omega
          · have : a.val + 1 = L := by omega
            rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
          · omega
        split_ifs with hv
        · obtain ⟨t, rfl⟩ := hv
          obtain ⟨t0, ht0⟩ := hnxt_bij.2 t
          have heq : inN Cdir (c t) = {c t0} := by
            ext a; simp only [mem_inN, Finset.mem_singleton, Cdir]
            constructor
            · rintro ⟨t', rfl, h2⟩
              have hnt : nxtIdx t' = t := (hc_inj h2).symm
              rw [← ht0] at hnt
              rw [hnxt_bij.1 hnt]
            · rintro rfl; exact ⟨t0, rfl, by rw [ht0]⟩
          rw [heq, Finset.card_singleton]
        · have heq : inN Cdir v = ∅ := by
            ext a; simp only [mem_inN, Finset.notMem_empty, iff_false, Cdir]
            rintro ⟨t, _, rfl⟩; exact hv ⟨nxtIdx t, rfl⟩
          rw [heq, Finset.card_empty]
      -- For every `v`, `outN U v` is the disjoint union of `outN U' v`, `outN Cdir v`, and `inN Cdir v`!
      have hU_split : ∀ v : V, (outN U' v).card + (outN Cdir v).card + (inN Cdir v).card = (outN U v).card := by
        intro v
        have hdisj1 : Disjoint (outN Cdir v) (inN Cdir v) := by
          rw [Finset.disjoint_left]
          intro b h1 h2
          exact hCdir_ori.2 v b (mem_outN.mp h1) (mem_inN.mp h2)
        have hdisj2 : Disjoint (outN U' v) (outN Cdir v ∪ inN Cdir v) := by
          rw [Finset.disjoint_left]
          intro b h1 h2
          obtain ⟨_, hnc1, hnc2⟩ := mem_outN.mp h1
          rcases Finset.mem_union.mp h2 with h | h
          · exact hnc1 (mem_outN.mp h)
          · exact hnc2 (mem_inN.mp h)
        have hunion : outN U' v ∪ (outN Cdir v ∪ inN Cdir v) = outN U v := by
          ext b
          simp only [Finset.mem_union, mem_outN, mem_inN, U']
          constructor
          · rintro (⟨hU, _, _⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩)
            · exact hU
            · exact hc_edge t
            · exact hsym _ _ (hc_edge t)
          · intro hU
            by_cases h1 : Cdir v b
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : Cdir b v
              · exact Or.inr (Or.inr h2)
              · exact Or.inl ⟨hU, h1, h2⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, add_assoc]
      have hU'_even : ∀ v : V, Even (outN U' v).card := by
        intro v
        have hs := hU_split v
        rw [hC_out v, hC_in v] at hs
        obtain ⟨k, hk⟩ := heven v
        split_ifs at hs
        · exact ⟨k - 1, by omega⟩
        · exact ⟨k, by omega⟩
      have hU'_lt : (∑ v : V, (outN U' v).card) < m := by
        rw [← hm]
        have hle : ∀ v : V, (outN U' v).card ≤ (outN U v).card := fun v => by linarith [hU_split v]
        have hlt_v0 : (outN U' (c ⟨0, hL_pos⟩)).card < (outN U (c ⟨0, hL_pos⟩)).card := by
          have hs := hU_split (c ⟨0, hL_pos⟩)
          have h1 : (outN Cdir (c ⟨0, hL_pos⟩)).card = 1 := by
            rw [hC_out]; rw [ite_eq_left ⟨⟨0, hL_pos⟩, rfl⟩]
          omega
        exact Finset.sum_lt_sum (fun v _ => hle v) ⟨c ⟨0, hL_pos⟩, Finset.mem_univ _, hlt_v0⟩
      obtain ⟨E', _, hE'_ori, hE'_cov, hE'_bal⟩ :=
        ih (∑ v : V, (outN U' v).card) hU'_lt U'
          (fun v hv => hirr v hv.1)
          (fun u v huv => ⟨hsym u v huv.1, huv.2.2, huv.2.1⟩)
          hU'_even rfl
      -- Combine `E := E' ∪ Cdir`
      let E : V → V → Prop := fun a b => E' a b ∨ Cdir a b
      have hdisj_EC : ∀ a b, E' a b → ¬ Cdir a b ∧ ¬ Cdir b a := by
        intro a b hab
        have hU'ab : U' a b := (hE'_cov a b).mpr (Or.inl hab)
        exact hU'ab.2
      refine ⟨E, inferInstance, ⟨?_, ?_⟩, ?_, ?_⟩
      · rintro v (h1 | h2)
        · exact hE'_ori.1 v h1
        · exact hCdir_ori.1 v h2
      · rintro a b (h1 | h1) (h2 | h2)
        · exact hE'_ori.2 a b h1 h2
        · exact (hdisj_EC a b h1).2 h2
        · exact (hdisj_EC b a h2).2 h1
        · exact hCdir_ori.2 a b h1 h2
      · intro u v
        simp only [E]
        constructor
        · intro hUuv
          by_cases h1 : Cdir u v
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : Cdir v u
            · exact Or.inr (Or.inr h2)
            · rcases (hE'_cov u v).mp ⟨hUuv, h1, h2⟩ with hE1 | hE2
              · exact Or.inl (Or.inl hE1)
              · exact Or.inr (Or.inl hE2)
        · rintro ((h1 | ⟨t, rfl, rfl⟩) | (h2 | ⟨t, rfl, rfl⟩))
          · exact ((hE'_cov u v).mpr (Or.inl h1)).1
          · exact hc_edge t
          · exact ((hE'_cov u v).mpr (Or.inr h2)).1
          · exact hsym _ _ (hc_edge t)
      · intro v
        have ho : outN E v = outN E' v ∪ outN Cdir v := by ext b; simp [E, mem_outN]
        have hi : inN E v = inN E' v ∪ inN Cdir v := by ext a; simp [E, mem_inN]
        have hdo : Disjoint (outN E' v) (outN Cdir v) := by
          rw [Finset.disjoint_left]; intro b h1 h2
          exact (hdisj_EC v b (mem_outN.mp h1)).1 (mem_outN.mp h2)
        have hdi : Disjoint (inN E' v) (inN Cdir v) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          exact (hdisj_EC a v (mem_inN.mp h1)).1 (mem_inN.mp h2)
        rw [ho, hi, Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdi,
            hE'_bal v, hC_out v, hC_in v]

/-- **Theorem 7.6(b) (Odd Order — Universal Regular-Tournament Embedding):**
    Every Eulerian oriented graph `D` on an odd number `n = 2k + 1` of vertices embeds as
    `T = D ⊔ E` in a `k`-regular tournament `T` whose complement `E` is also Eulerian. -/
theorem exists_regular_tournament_embedding_of_eulerian_odd {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (hodd : Odd (Fintype.card V)) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E),
      IsOrientedRel E ∧
      (∀ u v, D u v → ¬ E u v ∧ ¬ E v u) ∧
      (∀ v, (outN E v).card = (inN E v).card) ∧
      let T : V → V → Prop := fun u v => D u v ∨ E u v
      IsOrientedRel T ∧
      (∀ u v, u ≠ v → T u v ∨ T v u) ∧
      (∀ v, 2 * (outN T v).card + 1 = Fintype.card V ∧ (outN T v).card = (inN T v).card) := by
  classical
  let U : V → V → Prop := fun u v => u ≠ v ∧ ¬ D u v ∧ ¬ D v u
  have hU_even : ∀ v : V, Even (outN U v).card := by
    intro v
    have hdisj1 : Disjoint (outN D v) (inN D v) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact hD.2 v x (mem_outN.mp h1) (mem_inN.mp h2)
    have hdisj2 : Disjoint (outN U v) (outN D v ∪ inN D v) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, hnd1, hnd2⟩ := mem_outN.mp h1
      rcases Finset.mem_union.mp h2 with h | h
      · exact hnd1 (mem_outN.mp h)
      · exact hnd2 (mem_inN.mp h)
    have hunion : outN U v ∪ (outN D v ∪ inN D v) = Finset.univ.erase v := by
      ext x
      simp only [Finset.mem_union, mem_outN, mem_inN, Finset.mem_erase, Finset.mem_univ, and_true, U]
      constructor
      · rintro (⟨hne, _, _⟩ | h1 | h2)
        · exact hne.symm
        · exact fun h => hD.1 v (h ▸ h1)
        · exact fun h => hD.1 v (h ▸ h2)
      · intro hne
        by_cases h1 : D v x
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : D x v
          · exact Or.inr (Or.inr h2)
          · exact Or.inl ⟨hne.symm, h1, h2⟩
    have hcard : (outN U v).card + (outN D v).card + (inN D v).card = Fintype.card V - 1 := by
      have h1 := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, ← add_assoc] at h1
      exact h1
    obtain ⟨k, hk⟩ := hodd
    have hbal := heul v
    exact ⟨k - (outN D v).card, by omega⟩
  obtain ⟨E, _, hE_ori, hE_cov, hE_bal⟩ :=
    exists_eulerian_orientation_of_even_deg (∑ v : V, (outN U v).card) U
      (fun v hv => hv.1 rfl)
      (fun u v huv => ⟨huv.1.symm, huv.2.2, huv.2.1⟩)
      hU_even rfl
  have hdisj_DE : ∀ u v, D u v → ¬ E u v ∧ ¬ E v u := by
    intro u v huv
    constructor
    · intro hE; exact ((hE_cov u v).mpr (Or.inl hE)).2.1 huv
    · intro hE; exact ((hE_cov u v).mpr (Or.inr hE)).2.1 huv
  refine ⟨E, inferInstance, hE_ori, hdisj_DE, hE_bal, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro v (h1 | h2); exact hD.1 v h1; exact hE_ori.1 v h2
    · rintro u v (h1 | h1) (h2 | h2)
      · exact hD.2 u v h1 h2
      · exact (hdisj_DE u v h1).2 h2
      · exact (hdisj_DE v u h2).2 h1
      · exact hE_ori.2 u v h1 h2
  · intro u v hne
    by_cases h1 : D u v
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : D v u
      · exact Or.inr (Or.inl h2)
      · rcases (hE_cov u v).mp ⟨hne, h1, h2⟩ with hE1 | hE2
        · exact Or.inl (Or.inr hE1)
        · exact Or.inr (Or.inr hE2)
  · intro v
    let T : V → V → Prop := fun u v => D u v ∨ E u v
    have hT_out : outN T v = outN D v ∪ outN E v := by ext x; simp [T, mem_outN]
    have hT_in : inN T v = inN D v ∪ inN E v := by ext x; simp [T, mem_inN]
    have hdo : Disjoint (outN D v) (outN E v) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (hdisj_DE v x (mem_outN.mp h1)).1 (mem_outN.mp h2)
    have hdi : Disjoint (inN D v) (inN E v) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (hdisj_DE x v (mem_inN.mp h1)).1 (mem_inN.mp h2)
    have hbalT : (outN T v).card = (inN T v).card := by
      rw [hT_out, hT_in, Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdi,
          heul v, hE_bal v]
    have hdisjT : Disjoint (outN T v) (inN T v) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases mem_outN.mp h1 with hd | he <;> rcases mem_inN.mp h2 with hd2 | he2
      · exact hD.2 v x hd hd2
      · exact (hdisj_DE v x hd).2 he2
      · exact (hdisj_DE x v hd2).2 he
      · exact hE_ori.2 v x he he2
    have hunionT : outN T v ∪ inN T v = Finset.univ.erase v := by
      ext x; simp only [Finset.mem_union, mem_outN, mem_inN, Finset.mem_erase, Finset.mem_univ, and_true, T]
      constructor
      · rintro ((h | h) | (h | h))
        · exact fun eq => hD.1 v (eq ▸ h)
        · exact fun eq => hE_ori.1 v (eq ▸ h)
        · exact fun eq => hD.1 v (eq ▸ h)
        · exact fun eq => hE_ori.1 v (eq ▸ h)
      · intro hne
        by_cases h1 : D v x
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : D x v
          · exact Or.inr (Or.inl h2)
          · rcases (hE_cov v x).mp ⟨hne.symm, h1, h2⟩ with he1 | he2
            · exact Or.inl (Or.inr he1)
            · exact Or.inr (Or.inr he2)
    have hcardT := congrArg Finset.card hunionT
    rw [Finset.card_union_of_disjoint hdisjT, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ] at hcardT
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    obtain ⟨k, hk⟩ := hodd
    have hregT : 2 * (outN T v).card + 1 = Fintype.card V := by omega
    exact ⟨hregT, hbalT⟩

/-- Lift a digraph on `V` to `Option V` by adjoining one isolated vertex `none`. -/
def adjoinIsolated {V : Type*} (D : V → V → Prop) : Option V → Option V → Prop
  | some u, some v => D u v
  | _, _ => False

instance instDecidableRelAdjoinIsolated {V : Type*} (D : V → V → Prop) [DecidableRel D] :
    DecidableRel (adjoinIsolated D)
  | some u, some v => inferInstanceAs (Decidable (D u v))
  | none, _ => isFalse id
  | some _, none => isFalse id

/-- **Theorem 7.6(b) (Even Order — Universal Regular-Tournament Embedding via `Option V`):**
    Every Eulerian oriented graph `D` on an even number of vertices embeds (after adjoining one
    isolated vertex `none : Option V`) into a regular tournament `T = D' ⊔ E` with `E` Eulerian. -/
theorem exists_regular_tournament_embedding_of_eulerian_even {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (heven : Even (Fintype.card V)) :
    ∃ (E : Option V → Option V → Prop) (_ : DecidableRel E),
      IsOrientedRel E ∧
      (∀ u v, adjoinIsolated D u v → ¬ E u v ∧ ¬ E v u) ∧
      (∀ v, (outN E v).card = (inN E v).card) ∧
      let T : Option V → Option V → Prop := fun u v => adjoinIsolated D u v ∨ E u v
      IsOrientedRel T ∧
      (∀ u v, u ≠ v → T u v ∨ T v u) ∧
      (∀ v, 2 * (outN T v).card + 1 = Fintype.card (Option V) ∧ (outN T v).card = (inN T v).card) := by
  classical
  have hD'_ori : IsOrientedRel (adjoinIsolated D) := by
    refine ⟨?_, ?_⟩
    · rintro (rfl | v) hv; exact hv; exact hD.1 v hv
    · rintro (rfl | u) (rfl | v) h1 h2; exact h1; exact h1; exact h1; exact hD.2 u v h1 h2
  have hD'_eul : ∀ v : Option V, (outN (adjoinIsolated D) v).card = (inN (adjoinIsolated D) v).card := by
    rintro (rfl | v)
    · have ho : outN (adjoinIsolated D) none = ∅ := by ext x; cases x <;> simp [adjoinIsolated, mem_outN]
      have hi : inN (adjoinIsolated D) none = ∅ := by ext x; cases x <;> simp [adjoinIsolated, mem_inN]
      rw [ho, hi]
    · have ho : outN (adjoinIsolated D) (some v) = (outN D v).image some := by
        ext x; cases x with
        | none => simp [adjoinIsolated, mem_outN]
        | some y => simp [adjoinIsolated, mem_outN]
      have hi : inN (adjoinIsolated D) (some v) = (inN D v).image some := by
        ext x; cases x with
        | none => simp [adjoinIsolated, mem_inN]
        | some y => simp [adjoinIsolated, mem_inN]
      rw [ho, hi, Finset.card_image_of_injective _ (Option.some_injective V),
          Finset.card_image_of_injective _ (Option.some_injective V), heul v]
  have hodd : Odd (Fintype.card (Option V)) := by
    rw [Fintype.card_option]
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by omega⟩
  exact exists_regular_tournament_embedding_of_eulerian_odd (adjoinIsolated D) hD'_ori hD'_eul hodd

/-- Bipartite incidence relation between arcs `e ∈ A(D)` and exact-2-neighbor pairs `p ∈ N₂(D)`:
    `e = (u, v)` is incident to `p = (a, b)` iff `e` is the first or second arc of a `2`-path `a → x → b`. -/
def bipAdj {V : Type*} (D : V → V → Prop) (e p : V × V) : Prop :=
  (p.1 = e.1 ∧ D e.2 p.2) ∨ (p.2 = e.2 ∧ D p.1 e.1)

instance instDecidableBipAdj {V : Type*} [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (e p : V × V) : Decidable (bipAdj D e p) :=
  inferInstanceAs (Decidable ((p.1 = e.1 ∧ D e.2 p.2) ∨ (p.2 = e.2 ∧ D p.1 e.1)))

/-- Set of exact-2-neighbor pairs `N₂(D) ⊆ V × V`. -/
def n2Pairs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  Finset.univ.filter fun p => p.2 ∈ exactSecondN D p.1

/-- Set of arcs `A(D) ⊆ V × V`. -/
def arcPairs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  Finset.univ.filter fun e => D e.1 e.2

/-- Neighborhood of a single arc `(u, v)` in `B(D)`. -/
def bipArcN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (u v : V) : Finset (V × V) :=
  (n2Pairs D).filter fun p => bipAdj D (u, v) p

/-- Neighborhood of a single `N₂`-pair `(a, b)` in `B(D)`. -/
def bipN2N {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (a b : V) : Finset (V × V) :=
  (arcPairs D).filter fun e => bipAdj D e (a, b)

/-- **Theorem 7.6(c), Part 1 (Exact Pointwise Bipartite Degree Identity for `N₂`-Pairs):**
    For every pair `(a, b)` in an oriented graph `D` (in particular every `(a, b) ∈ N₂(D)`),
    `deg_{B(D)}(a, b) = 2 * |{x | a → x → b}|`. -/
theorem bipartite_n2_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D) (a b : V) :
    (bipN2N D a b).card = 2 * (Finset.univ.filter fun x : V => D a x ∧ D x b).card := by
  classical
  let M : Finset V := Finset.univ.filter fun x => D a x ∧ D x b
  let F1 : Finset (V × V) := M.image fun x => (a, x)
  let F2 : Finset (V × V) := M.image fun x => (x, b)
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp h2
    have hx1b : x1 = b := (Prod.mk.inj heq).2.symm
    exact hD.1 b (hx1b ▸ (Finset.mem_filter.mp hx1).2.2)
  have hunion : bipN2N D a b = F1 ∪ F2 := by
    ext ⟨u, v⟩
    change (u, v) ∈ (arcPairs D).filter (fun e => bipAdj D e (a, b)) ↔ (u, v) ∈ F1 ∪ F2
    rw [Finset.mem_filter, Finset.mem_union]
    simp only [arcPairs, bipAdj, Finset.mem_filter, Finset.mem_univ, true_and,
      F1, F2, Finset.mem_image, M]
    constructor
    · rintro ⟨hDuv, (⟨rfl, hDvb⟩ | ⟨rfl, hDau⟩)⟩
      · exact Or.inl ⟨v, ⟨hDuv, hDvb⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨hDau, hDuv⟩, rfl⟩
    · rintro (⟨x, ⟨hDax, hDxb⟩, heq⟩ | ⟨x, ⟨hDax, hDxb⟩, heq⟩)
      · cases heq; exact ⟨hDax, Or.inl ⟨rfl, hDxb⟩⟩
      · cases heq; exact ⟨hDxb, Or.inr ⟨rfl, hDax⟩⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun x1 x2 h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun x1 x2 h => by cases h; rfl), two_mul]

/-- **Theorem 7.6(c), Part 2 (Exact Pointwise Bipartite Degree Identity for Arcs):**
    For every arc `(u, v) ∈ A(D)` of an oriented graph `D`,
    `deg_{B(D)}(u, v) = (h_D(v) - h_D(u)) + 2 + 2 (A²)_{uv} + |{z : u→z, v≁z}| + |{z : z→v, u≁z}|`. -/
theorem bipartite_arc_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    {u v : V} (huv : D u v) :
    ((bipArcN D u v).card : ℤ) =
      (((outN D v).card : ℤ) - ((inN D v).card : ℤ)) -
      (((outN D u).card : ℤ) - ((inN D u).card : ℤ)) +
      2 +
      2 * ((Finset.univ.filter fun z : V => D u z ∧ D z v).card : ℤ) +
      ((Finset.univ.filter fun z : V => D u z ∧ z ≠ v ∧ ¬ D v z ∧ ¬ D z v).card : ℤ) +
      ((Finset.univ.filter fun z : V => D z v ∧ z ≠ u ∧ ¬ D u z ∧ ¬ D z u).card : ℤ) := by
  classical
  have huv_ne : u ≠ v := fun h => hD.1 u (h ▸ huv)
  -- Express `bipArcN D u v` as disjoint union of forward pairs `(u, z)` (`z ∈ N⁺(v) \ N⁺[u]`)
  -- and backward pairs `(z, v)` (`z ∈ N⁻(u) \ N⁻[v]`)
  let Ffwd : Finset V := Finset.univ.filter fun z => z ≠ u ∧ ¬ D u z ∧ D v z
  let Fbwd : Finset V := Finset.univ.filter fun z => z ≠ v ∧ ¬ D z v ∧ D z u
  have hdisj_FB : Disjoint (Ffwd.image fun z => (u, z)) (Fbwd.image fun z => (z, v)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨z2, hz2, heq⟩ := Finset.mem_image.mp h2
    cases heq
    exact (Finset.mem_filter.mp hz2).2.2.1 huv
  have hbip_eq : bipArcN D u v = (Ffwd.image fun z => (u, z)) ∪ (Fbwd.image fun z => (z, v)) := by
    ext ⟨a, b⟩
    change (a, b) ∈ (n2Pairs D).filter (fun p => bipAdj D (u, v) p) ↔
      (a, b) ∈ (Ffwd.image fun z => (u, z)) ∪ (Fbwd.image fun z => (z, v))
    rw [Finset.mem_filter, Finset.mem_union]
    simp only [n2Pairs, bipAdj, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Ffwd, Fbwd]
    constructor
    · rintro ⟨hb_n2, (⟨rfl, hDvb⟩ | ⟨rfl, hDau⟩)⟩
      · obtain ⟨hne, hnotD, _⟩ := mem_exactSecondN.mp hb_n2
        exact Or.inl ⟨b, ⟨hne, hnotD, hDvb⟩, rfl⟩
      · obtain ⟨hne, hnotD, _⟩ := mem_exactSecondN.mp hb_n2
        exact Or.inr ⟨a, ⟨hne.symm, hnotD, hDau⟩, rfl⟩
    · rintro (⟨z, ⟨hzu, hnot, hDvz⟩, heq⟩ | ⟨z, ⟨hzv, hnot, hDzu⟩, heq⟩)
      · cases heq
        exact ⟨mem_exactSecondN.mpr ⟨hzu, hnot, ⟨v, huv, hDvz⟩⟩, Or.inl ⟨rfl, hDvz⟩⟩
      · cases heq
        exact ⟨mem_exactSecondN.mpr ⟨hzv.symm, hnot, ⟨u, hDzu, huv⟩⟩, Or.inr ⟨rfl, hDzu⟩⟩
  have hcard_bip : (bipArcN D u v).card = Ffwd.card + Fbwd.card := by
    rw [hbip_eq, Finset.card_union_of_disjoint hdisj_FB,
        Finset.card_image_of_injective _ (fun x1 x2 h => by cases h; rfl),
        Finset.card_image_of_injective _ (fun x1 x2 h => by cases h; rfl)]
  -- Signed adjacency `S(x, y) ∈ {-1, 0, +1}`
  let S : V → V → ℤ := fun x y => (if D x y then 1 else 0) - (if D y x then 1 else 0)
  have hscore_S : ∀ x : V, ((outN D x).card : ℤ) - ((inN D x).card : ℤ) = ∑ z : V, S x z := by
    intro x
    dsimp only [S]
    rw [Finset.sum_sub_distrib]
    have ho : (∑ z : V, if D x z then (1 : ℤ) else 0) = ((outN D x).card : ℤ) := by
      simp [outN, Finset.sum_boole]
    have hi : (∑ z : V, if D z x then (1 : ℤ) else 0) = ((inN D x).card : ℤ) := by
      simp [inN, Finset.sum_boole]
    rw [ho, hi]
  -- Pointwise identity for every `z : V`!
  have hpt : ∀ z : V,
      (if z ∈ Ffwd then (1 : ℤ) else 0) + (if z ∈ Fbwd then 1 else 0) =
      (S v z - S u z) +
      (if z = u ∨ z = v then 1 else 0) +
      2 * (if D u z ∧ D z v then 1 else 0) +
      (if D u z ∧ z ≠ v ∧ ¬ D v z ∧ ¬ D z v then 1 else 0) +
      (if D z v ∧ z ≠ u ∧ ¬ D u z ∧ ¬ D z u then 1 else 0) := by
    intro z
    simp only [Ffwd, Fbwd, Finset.mem_filter, Finset.mem_univ, true_and, S]
    by_cases hzu : z = u
    · rw [hzu]
      have hnv : ¬ D u u := hD.1 u
      have hvu : ¬ D v u := hD.2 u v huv
      simp [hnv, hvu, huv, huv_ne]
    · by_cases hzv : z = v
      · rw [hzv]
        have hnv : ¬ D v v := hD.1 v
        have hvu : ¬ D v u := hD.2 u v huv
        simp [hnv, hvu, huv, huv_ne.symm]
      · -- Generic `z ∉ {u, v}`: 9-way truth table on `(D u z, D z u)` × `(D v z, D z v)`
        by_cases huz : D u z <;> by_cases hzu' : D z u <;>
        by_cases hvz : D v z <;> by_cases hzv' : D z v
        all_goals
          try exact absurd hzu' (hD.2 u z huz)
          try exact absurd hzv' (hD.2 v z hvz)
          try simp [hzu, hzv, huz, hzu', hvz, hzv']
  have hsum := Finset.sum_congr rfl fun z (_ : z ∈ Finset.univ) => hpt z
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at hsum
  have h2uv : (∑ z : V, if z = u ∨ z = v then (1 : ℤ) else 0) = 2 := by
    have heq : (Finset.univ.filter fun z : V => z = u ∨ z = v) = {u, v} := by
      ext z; simp
    rw [Finset.sum_boole, heq, Finset.card_pair huv_ne]; rfl
  have hFfwd_sum : (∑ z : V, if z ∈ Ffwd then (1 : ℤ) else 0) = (Ffwd.card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hFbwd_sum : (∑ z : V, if z ∈ Fbwd then (1 : ℤ) else 0) = (Fbwd.card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_eq : (Ffwd.card : ℤ) + (Fbwd.card : ℤ) =
      ((∑ z : V, S v z) - ∑ z : V, S u z) + 2 +
      2 * ((Finset.univ.filter fun z : V => D u z ∧ D z v).card : ℤ) +
      ((Finset.univ.filter fun z : V => D u z ∧ z ≠ v ∧ ¬ D v z ∧ ¬ D z v).card : ℤ) +
      ((Finset.univ.filter fun z : V => D z v ∧ z ≠ u ∧ ¬ D u z ∧ ¬ D z u).card : ℤ) := by
    have hsum' := Finset.sum_congr rfl fun z (_ : z ∈ Finset.univ) => hpt z
    rw [Finset.sum_add_distrib, hFfwd_sum, hFbwd_sum] at hsum'
    rw [hsum']
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2uv,
      Finset.sum_boole]
  rw [hcard_bip, Nat.cast_add, hscore_S v, hscore_S u]
  exact hsum_eq

/-- **Theorem 7.6(c), Part 3 (Eulerian Out-Star Hall Bound in `B(D)`):**
    In every Eulerian oriented graph `D`, every nonempty out-star `S = {u} × X`
    (`X ⊆ N⁺_D(u)`, `|X| = k ≥ 1`) satisfies `|N_{B(D)}(S)| ≥ |X| + 1 > |S|`. -/
theorem eulerian_outStar_bipartite_hall {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (u : V) (X : Finset V) (hXsub : X ⊆ outN D u) (hXne : X.Nonempty) :
    X.card + 1 ≤
      ((n2Pairs D).filter fun p => ∃ v ∈ X, bipAdj D (u, v) p).card := by
  classical
  let k := X.card
  let d := (outN D u).card
  have hk_pos : 1 ≤ k := Finset.one_le_card.mpr hXne
  have hk_le_d : k ≤ d := Finset.card_le_card hXsub
  -- Disjoint forward and backward subsets of `N_{B(D)}({u} × X)`
  let Y : Finset V := (X.biUnion (outN D)) \ closedOutN D u
  let Ffwd : Finset (V × V) := Y.image fun y => (u, y)
  let Fbwd : Finset (V × V) :=
    (inN D u ×ˢ X).filter fun p => ¬ D p.1 p.2
  have hdisj_FB : Disjoint Ffwd Fbwd := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
    have hu_in : u ∈ inN D u := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
    exact hD.1 u (mem_inN.mp hu_in)
  have hsub_N : Ffwd ∪ Fbwd ⊆ (n2Pairs D).filter fun p => ∃ v ∈ X, bipAdj D (u, v) p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨hy_bi, hy_notH⟩ := Finset.mem_sdiff.mp hyY
      obtain ⟨v, hvX, hvy⟩ := Finset.mem_biUnion.mp hy_bi
      have hDuv : D u v := mem_outN.mp (hXsub hvX)
      have hDvy : D v y := mem_outN.mp hvy
      have hne : y ≠ u := fun h => hy_notH (h ▸ mem_closedOutN.mpr (Or.inl rfl))
      have hnotD : ¬ D u y := fun h => hy_notH (mem_closedOutN.mpr (Or.inr h))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_exactSecondN.mpr ⟨hne, hnotD, ⟨v, hDuv, hDvy⟩⟩⟩,
         ⟨v, hvX, Or.inl ⟨rfl, hDvy⟩⟩⟩
    · obtain ⟨hprod, hnotD⟩ := Finset.mem_filter.mp h2
      obtain ⟨ha_in, hvX⟩ := Finset.mem_product.mp hprod
      have hDau : D p.1 u := mem_inN.mp ha_in
      have hDuv : D u p.2 := mem_outN.mp (hXsub hvX)
      have hne : p.2 ≠ p.1 := fun h => hD.2 p.1 u hDau (h ▸ hDuv)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_exactSecondN.mpr ⟨hne, hnotD, ⟨u, hDau, hDuv⟩⟩⟩,
         ⟨p.2, hvX, Or.inr ⟨rfl, hDau⟩⟩⟩
  have hN_ge : Y.card + Fbwd.card ≤
      ((n2Pairs D).filter fun p => ∃ v ∈ X, bipAdj D (u, v) p).card := by
    have h1 := Finset.card_le_card hsub_N
    rw [Finset.card_union_of_disjoint hdisj_FB,
        Finset.card_image_of_injective _ (fun y1 y2 h => by cases h; rfl)] at h1
    exact h1
  -- Cut identity on `X` using Eulerianness: `e(X, V \ X) = e(V \ X, X)`
  let eOut : ℕ := ∑ x ∈ X, (outN D x \ X).card
  let eIn : ℕ := ∑ x ∈ X, (inN D x \ X).card
  have hcut : eOut = eIn := by
    have h1 : eOut + ∑ x ∈ X, (outN D x ∩ X).card = ∑ x ∈ X, (outN D x).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.card_sdiff_add_card_inter _ _
    have h2 : eIn + ∑ x ∈ X, (inN D x ∩ X).card = ∑ x ∈ X, (inN D x).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.card_sdiff_add_card_inter _ _
    have hintern : (∑ x ∈ X, (outN D x ∩ X).card) = ∑ x ∈ X, (inN D x ∩ X).card := by
      have ho : (∑ x ∈ X, (outN D x ∩ X).card) = ∑ x ∈ X, ∑ y ∈ X, if D x y then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : outN D x ∩ X = X.filter fun y => D x y := by ext y; simp [mem_outN, and_comm]
        rw [this, Finset.sum_boole]; simp
      have hi : (∑ x ∈ X, (inN D x ∩ X).card) = ∑ x ∈ X, ∑ y ∈ X, if D y x then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : inN D x ∩ X = X.filter fun y => D y x := by ext y; simp [mem_inN, and_comm]
        rw [this, Finset.sum_boole]; simp
      rw [ho, hi, Finset.sum_comm]
    have htot : (∑ x ∈ X, (outN D x).card) = ∑ x ∈ X, (inN D x).card :=
      Finset.sum_congr rfl fun x _ => heul x
    omega
  -- Upper bound `eOut ≤ k * (Y.card + d - k)` (every `y ∈ outN D x \ X` lies in `Y ∪ (outN D u \ X)`)
  have heOut_le : eOut ≤ k * (Y.card + (d - k)) := by
    have hpt : ∀ x ∈ X, (outN D x \ X).card ≤ Y.card + (d - k) := by
      intro x hxX
      have hsub : outN D x \ X ⊆ Y ∪ (outN D u \ X) := by
        intro y hy
        obtain ⟨hy_out, hy_notX⟩ := Finset.mem_sdiff.mp hy
        by_cases hyH : y ∈ closedOutN D u
        · rcases mem_closedOutN.mp hyH with hyu | hDuy
          · exact absurd (hyu ▸ mem_outN.mp hy_out) (hD.2 u x (mem_outN.mp (hXsub hxX)))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_outN.mpr hDuy, hy_notX⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxX, hy_out⟩, hyH⟩))
      have hcard_uX : (outN D u \ X).card = d - k := Finset.card_sdiff_of_subset hXsub
      calc (outN D x \ X).card
          ≤ (Y ∪ (outN D u \ X)).card := Finset.card_le_card hsub
        _ ≤ Y.card + (outN D u \ X).card := Finset.card_union_le _ _
        _ = Y.card + (d - k) := by rw [hcard_uX]
    calc eOut ≤ ∑ _x ∈ X, (Y.card + (d - k)) := Finset.sum_le_sum hpt
      _ = k * (Y.card + (d - k)) := by simp [k]
  -- Lower bound `eIn ≥ k + e` where `e = |{(a, x) ∈ inN D u × X | D a x}|` and `e + Fbwd.card = d * k`
  let e : ℕ := ((inN D u ×ˢ X).filter fun p => D p.1 p.2).card
  have he_add : e + Fbwd.card = d * k := by
    have h1 := Finset.card_filter_add_card_filter_not (s := inN D u ×ˢ X) (p := fun p => D p.1 p.2)
    rw [Finset.card_product, ← heul u] at h1
    exact h1
  have hu_notX : u ∉ X := fun huX => hD.1 u (mem_outN.mp (hXsub huX))
  have hin_disj_X : Disjoint (inN D u) X := by
    rw [Finset.disjoint_left]; intro a ha haX
    exact hD.2 a u (mem_inN.mp ha) (mem_outN.mp (hXsub haX))
  have heIn_ge : k + e ≤ eIn := by
    have he_eq : e = ∑ x ∈ X, (inN D x ∩ inN D u).card := by
      have hbij : ((inN D u ×ˢ X).filter fun p => D p.1 p.2).card =
          ∑ x ∈ X, ((inN D u).filter fun a => D a x).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]
      dsimp only [e]
      rw [hbij]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; ext a; simp [mem_inN, and_comm]
    rw [he_eq]
    have hpt : ∀ x ∈ X, 1 + (inN D x ∩ inN D u).card ≤ (inN D x \ X).card := by
      intro x hxX
      have hu_mem : u ∈ inN D x \ X := Finset.mem_sdiff.mpr ⟨mem_inN.mpr (mem_outN.mp (hXsub hxX)), hu_notX⟩
      have hu_not_in : u ∉ inN D x ∩ inN D u := fun h => hD.1 u (mem_inN.mp (Finset.mem_inter.mp h).2)
      have hsub : insert u (inN D x ∩ inN D u) ⊆ inN D x \ X := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hu_mem
        · obtain ⟨hax, hau⟩ := Finset.mem_inter.mp ha'
          exact Finset.mem_sdiff.mpr ⟨hax, Finset.disjoint_left.mp hin_disj_X hau⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not_in] at hcard
      omega
    calc k + ∑ x ∈ X, (inN D x ∩ inN D u).card
        = ∑ x ∈ X, (1 + (inN D x ∩ inN D u).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ x ∈ X, (inN D x \ X).card := Finset.sum_le_sum hpt
  -- Combine `k + e ≤ k * (Y.card + d - k)` and `e + Fbwd.card = d * k` to deduce `k + 1 ≤ Y.card + Fbwd.card`!
  have hfinal_nat : k + 1 ≤ Y.card + Fbwd.card := by
    have h1 : k + e ≤ k * (Y.card + (d - k)) := by omega
    have h2 : (k : ℤ) + (e : ℤ) ≤ (k : ℤ) * ((Y.card : ℤ) + (d : ℤ) - (k : ℤ)) := by
      have hdk : ((d - k : ℕ) : ℤ) = (d : ℤ) - (k : ℤ) := Nat.cast_sub hk_le_d
      have hcast : ((k + e : ℕ) : ℤ) ≤ ((k * (Y.card + (d - k)) : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at hcast; rw [hdk] at hcast; linarith
    have h3 : (e : ℤ) + (Fbwd.card : ℤ) = (d : ℤ) * (k : ℤ) := by exact_mod_cast he_add
    have hk_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
    have hFb_z : (0 : ℤ) ≤ (Fbwd.card : ℤ) := Nat.cast_nonneg _
    have hmul : (k : ℤ) * ((Y.card : ℤ) + (Fbwd.card : ℤ)) ≥ (k : ℤ) * ((k : ℤ) + 1) := by
      nlinarith
    have hle_z : (k : ℤ) + 1 ≤ (Y.card : ℤ) + (Fbwd.card : ℤ) := by nlinarith
    exact_mod_cast hle_z
  exact hfinal_nat.trans hN_ge

/-- **Theorem 7.6(d) (Universal Cycle-Subgraph Expansion — 2-Line Telescoping Proof):**
    For EVERY oriented graph `H` (not necessarily Eulerian!) and EVERY injective directed
    `k`-cycle `c : Fin k → V` (`k ≥ 2`, `∀ i, H (c i) (c ((i + 1) % k))`),
    `k ≤ |{(a, b) ∈ V × V | ¬ H a b ∧ ∃ i, H a (c i) ∧ c ((i + 1) % k) = b}|`. -/
theorem cycle_subgraph_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (H : V → V → Prop) [DecidableRel H] (hH : IsOrientedRel H)
    {k : ℕ} (hk : 2 ≤ k) (c : Fin k → V) (hc_inj : Function.Injective c)
    (hc_arc : ∀ i : Fin k, H (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    k ≤ (Finset.univ.filter fun p : V × V =>
      ¬ H p.1 p.2 ∧ ∃ i : Fin k, H p.1 (c i) ∧ c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = p.2).card := by
  classical
  have hk_pos : 0 < k := by omega
  let nxt : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  have hnxt_bij : Function.Bijective nxt := by
    refine (Fintype.bijective_iff_injective_and_card nxt).mpr ⟨fun a b hab => ?_, rfl⟩
    have hv : (a.val + 1) % k = (b.val + 1) % k := congrArg Fin.val hab
    apply Fin.ext
    by_cases ha : a.val + 1 < k <;> by_cases hb : b.val + 1 < k
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
    · have : b.val + 1 = k := by omega
      rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at hv; omega
    · have : a.val + 1 = k := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
    · omega
  -- For each `i : Fin k`, column `c (nxt i)` contributes `(inN H (c i) \ inN H (c (nxt i)))`
  let col : Fin k → Finset (V × V) := fun i =>
    (inN H (c i) \ inN H (c (nxt i))).image fun a => (a, c (nxt i))
  have hcol_disj : ∀ i j : Fin k, i ≠ j → Disjoint (col i) (col j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨a2, _, heq⟩ := Finset.mem_image.mp h2
    have h2 : c (nxt i) = c (nxt j) := (Prod.mk.inj heq).2.symm
    exact hij (hnxt_bij.1 (hc_inj h2))
  have hcol_sub : (Finset.univ.biUnion col) ⊆
      Finset.univ.filter fun p : V × V => ¬ H p.1 p.2 ∧ ∃ i : Fin k, H p.1 (c i) ∧ c (nxt i) = p.2 := by
    intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpi
    obtain ⟨ha_in, ha_not⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ha_not (mem_inN.mpr h), ⟨i, mem_inN.mp ha_in, rfl⟩⟩
  have hcol_card : ∀ i : Fin k, (col i).card = (inN H (c i) \ inN H (c (nxt i))).card := fun i =>
    Finset.card_image_of_injective _ (fun a1 a2 h => by cases h; rfl)
  -- Pointwise lower bound `1 + d^-(c i) - d^-(c (nxt i)) ≤ |inN(c i) \ inN(c (nxt i))|`
  have hcol_lb : ∀ i : Fin k,
      1 + ((inN H (c i)).card : ℤ) - ((inN H (c (nxt i))).card : ℤ) ≤ ((col i).card : ℤ) := by
    intro i
    rw [hcol_card i]
    have hci_mem : c i ∈ inN H (c (nxt i)) := mem_inN.mpr (hc_arc i)
    have hci_not : c i ∉ inN H (c i) := fun h => hH.1 (c i) (mem_inN.mp h)
    have hinter_sub : inN H (c i) ∩ inN H (c (nxt i)) ⊆ (inN H (c (nxt i))).erase (c i) := by
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_erase.mpr ⟨fun heq => hci_not (heq ▸ h1), h2⟩
    have hinter_le : (inN H (c i) ∩ inN H (c (nxt i))).card + 1 ≤ (inN H (c (nxt i))).card := by
      have h1 := Finset.card_le_card hinter_sub
      rw [Finset.card_erase_of_mem hci_mem] at h1
      have hpos : 0 < (inN H (c (nxt i))).card := Finset.card_pos.mpr ⟨c i, hci_mem⟩
      omega
    have hsplit : (inN H (c i) \ inN H (c (nxt i))).card + (inN H (c i) ∩ inN H (c (nxt i))).card =
        (inN H (c i)).card := Finset.card_sdiff_add_card_inter _ _
    omega
  -- Sum over `i : Fin k` so `d^-(c i)` telescopes identically to `0`!
  have htele : (∑ i : Fin k, ((inN H (c (nxt i))).card : ℤ)) = ∑ i : Fin k, ((inN H (c i)).card : ℤ) :=
    Fintype.sum_bijective nxt hnxt_bij _ _ (fun _ => rfl)
  have hsum_ge : (k : ℤ) ≤ ∑ i : Fin k, ((col i).card : ℤ) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcol_lb i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, htele] at h1
    linarith
  have hsum_nat : k ≤ ∑ i : Fin k, (col i).card := by exact_mod_cast hsum_ge
  have hbi_card : (Finset.univ.biUnion col).card = ∑ i : Fin k, (col i).card :=
    Finset.card_biUnion fun i _ j _ hij => hcol_disj i j hij
  calc k ≤ ∑ i : Fin k, (col i).card := hsum_nat
    _ = (Finset.univ.biUnion col).card := hbi_card.symm
    _ ≤ (Finset.univ.filter fun p : V × V =>
          ¬ H p.1 p.2 ∧ ∃ i : Fin k, H p.1 (c i) ∧ c (nxt i) = p.2).card :=
        Finset.card_le_card hcol_sub

/-!
### Part 21E: Exact Free-Arc Reduction, Subdegree-1 Bipartite Hall, Weighted Out-Stars, and Tournament Residual Inclusion

Four clean structural theorems sharpening Gate 4 (`CONJ B-FREE`, `CONJ B-ALL`, and `CONJ E-EXT`):
1. Exact weighted free-arc identity: `wᵀ(N₂ - A)w = wᵀ(N₂^{ne} - F)w`, and every free arc
   maps inside `N₂^{ne}` under `B(D)`.
2. Subdegree-1 Hall theorem: every Eulerian subgraph `S ⊆ A(D)` with `Δ⁺(S), Δ⁻(S) ≤ 1`
   (every matching, path, cycle, or `1`-factor) satisfies `|N_{B(D)}(S)| ≥ |S|`.
3. Weighted Out-Star Hall theorem: for EVERY `w`-balanced oriented `(D, w)` (`w > 0`) and
   nonempty `X ⊆ N⁺(u)`, `∑_{p ∈ N_B({u}×X)} w_a w_b ≥ w_u w(X) + min(w_u, w(X))²`.
4. Tournament free-arc residual inclusion: for every tournament extension `T ⊇ G`,
   `F(T) ⊆ A(R_T)`, `d⁺_T(u) ≥ d⁺_T(v) + 1` on `F(T)`, and `F(T) = ∅` on regular tournaments.
-/

/-- Free arcs `F(D) ⊆ A(D)`: arcs not lying on any directed `3`-cycle. -/
def freeArcPairs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  (arcPairs D).filter fun e => ¬ ∃ z : V, D e.2 z ∧ D z e.1

/-- Non-edge exact second-neighbor pairs `N₂^{ne}(D) = {(a, b) ∈ N₂(D) | ¬ D b a}`. -/
def nonEdgeN2Pairs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  (n2Pairs D).filter fun p => ¬ D p.2 p.1

/-- **Exact Free-Arc Reduction Identity (All Oriented Graphs, Arbitrary Real Weights):**
    Every cyclic arc `(u, v) ∈ A(D) \ F(D)` pairs bijectively with its reverse
    `(v, u) ∈ N₂(D) ∩ A(D)ᵀ`, leaving `wᵀ(N₂ - A)w = wᵀ(N₂^{ne} - F)w` identically. -/
theorem weighted_n2_sub_arcs_eq_free {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D) (w : V → ℝ) :
    (∑ p ∈ n2Pairs D, w p.1 * w p.2) - (∑ e ∈ arcPairs D, w e.1 * w e.2) =
      (∑ p ∈ nonEdgeN2Pairs D, w p.1 * w p.2) - (∑ e ∈ freeArcPairs D, w e.1 * w e.2) := by
  classical
  let cycArcs : Finset (V × V) := (arcPairs D).filter fun e => ∃ z : V, D e.2 z ∧ D z e.1
  let revN2 : Finset (V × V) := (n2Pairs D).filter fun p => D p.2 p.1
  have hsplitA : (∑ e ∈ arcPairs D, w e.1 * w e.2) =
      (∑ e ∈ cycArcs, w e.1 * w e.2) + ∑ e ∈ freeArcPairs D, w e.1 * w e.2 := by
    have h := Finset.sum_filter_add_sum_filter_not (arcPairs D)
      (fun e : V × V => ∃ z : V, D e.2 z ∧ D z e.1) (fun e => w e.1 * w e.2)
    exact h.symm
  have hsplitN2 : (∑ p ∈ n2Pairs D, w p.1 * w p.2) =
      (∑ p ∈ revN2, w p.1 * w p.2) + ∑ p ∈ nonEdgeN2Pairs D, w p.1 * w p.2 := by
    have h := Finset.sum_filter_add_sum_filter_not (n2Pairs D)
      (fun p : V × V => D p.2 p.1) (fun p => w p.1 * w p.2)
    exact h.symm
  have hbij : (∑ e ∈ cycArcs, w e.1 * w e.2) = ∑ p ∈ revN2, w p.1 * w p.2 := by
    refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [cycArcs, arcPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨hDuv, z, hDvz, hDzu⟩ := he
      simp only [revN2, n2Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mem_exactSecondN.mpr ⟨?_, ?_, ⟨z, hDvz, hDzu⟩⟩, hDuv⟩
      · intro h; exact hD.1 u (h ▸ hDuv)
      · exact hD.2 u v hDuv
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      cases h; rfl
    · intro ⟨a, b⟩ hp
      simp only [revN2, n2Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hN2, hDba⟩ := hp
      obtain ⟨_, _, z, hDaz, hDzb⟩ := mem_exactSecondN.mp hN2
      refine ⟨(b, a), ?_, rfl⟩
      simp only [cycArcs, arcPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hDba, z, hDaz, hDzb⟩
    · intro ⟨u, v⟩ _
      dsimp only
      ring
  linarith

/-- Every free arc `e ∈ F(D)` automatically has all its `B(D)`-neighbors inside `N₂^{ne}(D)`. -/
theorem freeArc_bipN_subset_nonEdge {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {u v : V} (he : (u, v) ∈ freeArcPairs D) :
    bipArcN D u v ⊆ nonEdgeN2Pairs D := by
  intro ⟨a, b⟩ hp
  simp only [freeArcPairs, arcPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [bipArcN, Finset.mem_filter] at hp
  simp only [nonEdgeN2Pairs, Finset.mem_filter]
  refine ⟨hp.1, fun hDba => he.2 ?_⟩
  rcases hp.2 with ⟨rfl, hDvb⟩ | ⟨rfl, hDau⟩
  · exact ⟨b, hDvb, hDba⟩
  · exact ⟨a, hDba, hDau⟩

/-- **Subdegree-1 Bipartite Hall Theorem (3-Line Double-Counting Proof):**
    In every Eulerian oriented graph `D`, every arc subset `S ⊆ A(D)` with `Δ⁺(S) ≤ 1` and
    `Δ⁻(S) ≤ 1` (every matching, directed path, cycle, or `1`-factor) satisfies
    `|S| ≤ |N_{B(D)}(S)|`. -/
theorem eulerian_subdeg_one_bipartite_hall {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (S : Finset (V × V)) (hSsub : S ⊆ arcPairs D)
    (hS_out : ∀ a : V, (S.filter fun e => e.1 = a).card ≤ 1)
    (hS_in : ∀ b : V, (S.filter fun e => e.2 = b).card ≤ 1) :
    S.card ≤ ((n2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p).card := by
  classical
  let NS : Finset (V × V) := (n2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
  have hdegL : ∀ e ∈ S, 2 ≤ (NS.filter fun p => bipAdj D e p).card := by
    intro ⟨u, v⟩ heS
    have hDuv : D u v := (Finset.mem_filter.mp (hSsub heS)).2
    have hdeg := bipartite_arc_deg_eq D hD hDuv
    have hhu : ((outN D u).card : ℤ) - ((inN D u).card : ℤ) = 0 := by rw [heul u, sub_self]
    have hhv : ((outN D v).card : ℤ) - ((inN D v).card : ℤ) = 0 := by rw [heul v, sub_self]
    rw [hhu, hhv] at hdeg
    have h2 : (2 : ℤ) ≤ ((bipArcN D u v).card : ℤ) := by
      have hc1 : (0 : ℤ) ≤ ((Finset.univ.filter fun z : V => D u z ∧ D z v).card : ℤ) := Nat.cast_nonneg _
      have hc2 : (0 : ℤ) ≤ ((Finset.univ.filter fun z : V => D u z ∧ z ≠ v ∧ ¬ D v z ∧ ¬ D z v).card : ℤ) :=
        Nat.cast_nonneg _
      have hc3 : (0 : ℤ) ≤ ((Finset.univ.filter fun z : V => D z v ∧ z ≠ u ∧ ¬ D u z ∧ ¬ D z u).card : ℤ) :=
        Nat.cast_nonneg _
      linarith
    have h2nat : 2 ≤ (bipArcN D u v).card := by exact_mod_cast h2
    have hsub : bipArcN D u v ⊆ NS.filter fun p => bipAdj D (u, v) p := by
      intro p hp
      obtain ⟨hpN2, hadj⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpN2, ⟨(u, v), heS, hadj⟩⟩, hadj⟩
    exact h2nat.trans (Finset.card_le_card hsub)
  have hdegR : ∀ p ∈ NS, (S.filter fun e => bipAdj D e p).card ≤ 2 := by
    intro ⟨a, b⟩ _
    have hsub : (S.filter fun e => bipAdj D e (a, b)) ⊆
        (S.filter fun e => e.1 = a) ∪ (S.filter fun e => e.2 = b) := by
      intro e he
      obtain ⟨heS, hadj⟩ := Finset.mem_filter.mp he
      rw [Finset.mem_union]
      rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨heS, h1.symm⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨heS, h2.symm⟩)
    calc (S.filter fun e => bipAdj D e (a, b)).card
        ≤ ((S.filter fun e => e.1 = a) ∪ (S.filter fun e => e.2 = b)).card := Finset.card_le_card hsub
      _ ≤ (S.filter fun e => e.1 = a).card + (S.filter fun e => e.2 = b).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hS_out a) (hS_in b)
  have hdc : (∑ e ∈ S, (NS.filter fun p => bipAdj D e p).card) =
      ∑ p ∈ NS, (S.filter fun e => bipAdj D e p).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hL : 2 * S.card ≤ ∑ e ∈ S, (NS.filter fun p => bipAdj D e p).card := by
    calc 2 * S.card = ∑ _e ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ S, (NS.filter fun p => bipAdj D e p).card := Finset.sum_le_sum hdegL
  have hR : (∑ p ∈ NS, (S.filter fun e => bipAdj D e p).card) ≤ 2 * NS.card := by
    calc (∑ p ∈ NS, (S.filter fun e => bipAdj D e p).card)
        ≤ ∑ _p ∈ NS, 2 := Finset.sum_le_sum hdegR
      _ = 2 * NS.card := by simp [mul_comm]
  change S.card ≤ NS.card
  omega

/-- Immediate corollary: Conjecture E (`|A(D)| ≤ |N₂(D)|`) holds for every Eulerian oriented
    graph with maximum degree at most `1`. -/
theorem eulerian_maxDeg_one_conjE {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (hmax : ∀ v : V, (outN D v).card ≤ 1) :
    (arcPairs D).card ≤ (n2Pairs D).card := by
  have hout : ∀ a : V, ((arcPairs D).filter fun e => e.1 = a).card ≤ 1 := by
    intro a
    have heq : ((arcPairs D).filter fun e => e.1 = a) = (outN D a).image fun v => (a, v) := by
      ext ⟨x, y⟩; simp only [arcPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, mem_outN, Prod.mk.injEq]
      exact ⟨fun ⟨h, hxa⟩ => ⟨y, hxa ▸ h, hxa.symm, rfl⟩,
             fun ⟨v, hav, hax, hvy⟩ => ⟨hax ▸ hvy ▸ hav, hax.symm⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    exact hmax a
  have hin : ∀ b : V, ((arcPairs D).filter fun e => e.2 = b).card ≤ 1 := by
    intro b
    have heq : ((arcPairs D).filter fun e => e.2 = b) = (inN D b).image fun u => (u, b) := by
      ext ⟨x, y⟩; simp only [arcPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, mem_inN, Prod.mk.injEq]
      exact ⟨fun ⟨h, hyb⟩ => ⟨x, hyb ▸ h, rfl, hyb.symm⟩,
             fun ⟨u, hub, hux, hby⟩ => ⟨hux ▸ hby ▸ hub, hby.symm⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), ← heul b]
    exact hmax b
  have h := eulerian_subdeg_one_bipartite_hall D hD heul (arcPairs D) Subset.rfl hout hin
  exact h.trans (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Weighted Out-Star Bipartite Hall Theorem (All Balanced Weighted Oriented Graphs):**
    For EVERY `w`-balanced oriented graph `(D, w)` (`w > 0`), every vertex `u`, and every nonempty
    `X ⊆ N⁺_D(u)`,
    `w u * w(X) + min(w u, w(X))² ≤ ∑_{p ∈ N_{B(D)}({u} × X)} w p.1 * w p.2`. -/
theorem balanced_outStar_bipartite_hall_weighted {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hbal : ∀ v : V, (∑ y ∈ outN D v, w y) = ∑ x ∈ inN D v, w x)
    (u : V) (X : Finset V) (hXsub : X ⊆ outN D u) (hXne : X.Nonempty) :
    w u * (∑ x ∈ X, w x) + (min (w u) (∑ x ∈ X, w x)) ^ 2 ≤
      ∑ p ∈ (n2Pairs D).filter (fun p => ∃ v ∈ X, bipAdj D (u, v) p), w p.1 * w p.2 := by
  classical
  let k : ℝ := ∑ x ∈ X, w x
  let d : ℝ := ∑ y ∈ outN D u, w y
  have hk_pos : 0 < k := Finset.sum_pos (fun x _ => hw x) hXne
  have hwu_pos : 0 < w u := hw u
  let Y : Finset V := (X.biUnion (outN D)) \ closedOutN D u
  let Ffwd : Finset (V × V) := Y.image fun y => (u, y)
  let Fbwd : Finset (V × V) := (inN D u ×ˢ X).filter fun p => ¬ D p.1 p.2
  have hdisj_FB : Disjoint Ffwd Fbwd := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
    have hu_in : u ∈ inN D u := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
    exact hD.1 u (mem_inN.mp hu_in)
  have hsub_N : Ffwd ∪ Fbwd ⊆ (n2Pairs D).filter fun p => ∃ v ∈ X, bipAdj D (u, v) p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨hy_bi, hy_notH⟩ := Finset.mem_sdiff.mp hyY
      obtain ⟨v, hvX, hvy⟩ := Finset.mem_biUnion.mp hy_bi
      have hDuv : D u v := mem_outN.mp (hXsub hvX)
      have hDvy : D v y := mem_outN.mp hvy
      have hne : y ≠ u := fun h => hy_notH (h ▸ mem_closedOutN.mpr (Or.inl rfl))
      have hnotD : ¬ D u y := fun h => hy_notH (mem_closedOutN.mpr (Or.inr h))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_exactSecondN.mpr ⟨hne, hnotD, ⟨v, hDuv, hDvy⟩⟩⟩,
         ⟨v, hvX, Or.inl ⟨rfl, hDvy⟩⟩⟩
    · obtain ⟨hprod, hnotD⟩ := Finset.mem_filter.mp h2
      obtain ⟨ha_in, hvX⟩ := Finset.mem_product.mp hprod
      have hDau : D p.1 u := mem_inN.mp ha_in
      have hDuv : D u p.2 := mem_outN.mp (hXsub hvX)
      have hne : p.2 ≠ p.1 := fun h => hD.2 p.1 u hDau (h ▸ hDuv)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_exactSecondN.mpr ⟨hne, hnotD, ⟨u, hDau, hDuv⟩⟩⟩,
         ⟨p.2, hvX, Or.inr ⟨rfl, hDau⟩⟩⟩
  let yW : ℝ := ∑ y ∈ Y, w y
  let bW : ℝ := ∑ p ∈ Fbwd, w p.1 * w p.2
  have hyW_nn : 0 ≤ yW := Finset.sum_nonneg fun y _ => (hw y).le
  have hbW_nn : 0 ≤ bW := Finset.sum_nonneg fun p _ => mul_nonneg (hw p.1).le (hw p.2).le
  have hFfwd_sum : (∑ p ∈ Ffwd, w p.1 * w p.2) = w u * yW := by
    rw [Finset.sum_image (fun y1 _ y2 _ h => by cases h; rfl)]
    dsimp only
    rw [← Finset.mul_sum]
  have hN_ge : w u * yW + bW ≤
      ∑ p ∈ (n2Pairs D).filter (fun p => ∃ v ∈ X, bipAdj D (u, v) p), w p.1 * w p.2 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_N fun p _ _ => mul_nonneg (hw p.1).le (hw p.2).le
    rw [Finset.sum_union hdisj_FB, hFfwd_sum] at h1
    exact h1
  let eOut : ℝ := ∑ x ∈ X, w x * ∑ y ∈ outN D x \ X, w y
  let eIn : ℝ := ∑ x ∈ X, w x * ∑ y ∈ inN D x \ X, w y
  have hcut : eOut = eIn := by
    have h1 : eOut + ∑ x ∈ X, w x * ∑ y ∈ outN D x ∩ X, w y = ∑ x ∈ X, w x * ∑ y ∈ outN D x, w y := by
      dsimp only [eOut]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_add]
      have hdiff : outN D x \ (outN D x ∩ X) = outN D x \ X := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [← hdiff, Finset.sum_sdiff Finset.inter_subset_left]
    have h2 : eIn + ∑ x ∈ X, w x * ∑ y ∈ inN D x ∩ X, w y = ∑ x ∈ X, w x * ∑ y ∈ inN D x, w y := by
      dsimp only [eIn]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_add]
      have hdiff : inN D x \ (inN D x ∩ X) = inN D x \ X := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [← hdiff, Finset.sum_sdiff Finset.inter_subset_left]
    have hintern : (∑ x ∈ X, w x * ∑ y ∈ outN D x ∩ X, w y) = ∑ x ∈ X, w x * ∑ y ∈ inN D x ∩ X, w y := by
      have ho : (∑ x ∈ X, w x * ∑ y ∈ outN D x ∩ X, w y) =
          ∑ x ∈ X, ∑ y ∈ X, if D x y then w x * w y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        have : outN D x ∩ X = X.filter fun y => D x y := by ext y; simp [mem_outN, and_comm]
        rw [this, Finset.sum_filter]
      have hi : (∑ x ∈ X, w x * ∑ y ∈ inN D x ∩ X, w y) =
          ∑ x ∈ X, ∑ y ∈ X, if D y x then w x * w y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        have : inN D x ∩ X = X.filter fun y => D y x := by ext y; simp [mem_inN, and_comm]
        rw [this, Finset.sum_filter]
      rw [ho, hi, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have htot : (∑ x ∈ X, w x * ∑ y ∈ outN D x, w y) = ∑ x ∈ X, w x * ∑ y ∈ inN D x, w y :=
      Finset.sum_congr rfl fun x _ => by rw [hbal x]
    linarith
  have heOut_le : eOut ≤ k * (yW + d - k) := by
    have hdk_eq : (∑ y ∈ outN D u \ X, w y) = d - k := by
      have hs := Finset.sum_sdiff hXsub (f := w)
      linarith
    have hpt : ∀ x ∈ X, (∑ y ∈ outN D x \ X, w y) ≤ yW + (d - k) := by
      intro x hxX
      have hsub : outN D x \ X ⊆ Y ∪ (outN D u \ X) := by
        intro y hy
        obtain ⟨hy_out, hy_notX⟩ := Finset.mem_sdiff.mp hy
        by_cases hyH : y ∈ closedOutN D u
        · rcases mem_closedOutN.mp hyH with hyu | hDuy
          · exact absurd (hyu ▸ mem_outN.mp hy_out) (hD.2 u x (mem_outN.mp (hXsub hxX)))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_outN.mpr hDuy, hy_notX⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxX, hy_out⟩, hyH⟩))
      have hunion_le : (∑ y ∈ Y ∪ (outN D u \ X), w y) ≤ yW + ∑ y ∈ outN D u \ X, w y := by
        have hui := Finset.sum_union_inter (s₁ := Y) (s₂ := outN D u \ X) (f := w)
        have hnn : 0 ≤ ∑ y ∈ Y ∩ (outN D u \ X), w y := Finset.sum_nonneg fun _ _ => (hw _).le
        linarith
      calc (∑ y ∈ outN D x \ X, w y)
          ≤ ∑ y ∈ Y ∪ (outN D u \ X), w y := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (hw _).le
        _ ≤ yW + ∑ y ∈ outN D u \ X, w y := hunion_le
        _ = yW + (d - k) := by rw [hdk_eq]
    calc eOut ≤ ∑ x ∈ X, w x * (yW + (d - k)) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpt x hx) (hw x).le
      _ = k * (yW + d - k) := by rw [← Finset.sum_mul]; ring
  let e : ℝ := ∑ p ∈ (inN D u ×ˢ X).filter (fun p => D p.1 p.2), w p.1 * w p.2
  have he_add : e + bW = d * k := by
    have h1 := Finset.sum_filter_add_sum_filter_not (inN D u ×ˢ X)
      (fun p : V × V => D p.1 p.2) (fun p => w p.1 * w p.2)
    have hprod : (∑ p ∈ inN D u ×ˢ X, w p.1 * w p.2) = d * k := by
      rw [Finset.sum_product]
      dsimp only
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← hbal u]
    linarith
  have hu_notX : u ∉ X := fun huX => hD.1 u (mem_outN.mp (hXsub huX))
  have hin_disj_X : Disjoint (inN D u) X := by
    rw [Finset.disjoint_left]; intro a ha haX
    exact hD.2 a u (mem_inN.mp ha) (mem_outN.mp (hXsub haX))
  have heIn_ge : w u * k + e ≤ eIn := by
    have he_eq : e = ∑ x ∈ X, w x * ∑ a ∈ inN D x ∩ inN D u, w a := by
      dsimp only [e]
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      have hset : inN D x ∩ inN D u = (inN D u).filter fun a => D a x := by
        ext a; simp [mem_inN, and_comm]
      rw [hset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [he_eq]
    have hpt : ∀ x ∈ X, w u + ∑ a ∈ inN D x ∩ inN D u, w a ≤ ∑ a ∈ inN D x \ X, w a := by
      intro x hxX
      have hu_mem : u ∈ inN D x \ X := Finset.mem_sdiff.mpr ⟨mem_inN.mpr (mem_outN.mp (hXsub hxX)), hu_notX⟩
      have hu_not_in : u ∉ inN D x ∩ inN D u := fun h => hD.1 u (mem_inN.mp (Finset.mem_inter.mp h).2)
      have hsub : insert u (inN D x ∩ inN D u) ⊆ inN D x \ X := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hu_mem
        · obtain ⟨hax, hau⟩ := Finset.mem_inter.mp ha'
          exact Finset.mem_sdiff.mpr ⟨hax, Finset.disjoint_left.mp hin_disj_X hau⟩
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub fun a _ _ => (hw a).le
      rw [Finset.sum_insert hu_not_in] at hs
      exact hs
    calc w u * k + ∑ x ∈ X, w x * ∑ a ∈ inN D x ∩ inN D u, w a
        = ∑ x ∈ X, w x * (w u + ∑ a ∈ inN D x ∩ inN D u, w a) := by
          have hwk : w u * k = ∑ x ∈ X, w x * w u := by
            dsimp only [k]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hwk, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ eIn := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpt x hx) (hw x).le
  have hkey : k * (w u + k) ≤ k * yW + bW := by linarith
  have hmin_bound : w u * k + (min (w u) k) ^ 2 ≤ w u * yW + bW := by
    by_cases hle : w u ≤ k
    · rw [min_eq_left hle]
      have h1 : w u * bW ≤ k * bW := mul_le_mul_of_nonneg_right hle hbW_nn
      have h2 : w u * (k * (w u + k)) ≤ w u * (k * yW + bW) :=
        mul_le_mul_of_nonneg_left hkey hwu_pos.le
      have h3 : k * (w u * k + (w u) ^ 2) ≤ k * (w u * yW + bW) := by
        have ha : k * (w u * k + (w u) ^ 2) = w u * (k * (w u + k)) := by ring
        have hb : k * (w u * yW + bW) = w u * (k * yW) + k * bW := by ring
        have hc : w u * (k * yW + bW) = w u * (k * yW) + w u * bW := by ring
        linarith
      exact le_of_mul_le_mul_left h3 hk_pos
    · push Not at hle
      rw [min_eq_right hle.le]
      have h1 : k * yW ≤ w u * yW := mul_le_mul_of_nonneg_right hle.le hyW_nn
      have ha : k * (w u + k) = w u * k + k ^ 2 := by ring
      linarith
  exact hmin_bound.trans hN_ge

/-- **Tournament Free-Arc Residual Inclusion:**
    For every tournament `T` extending `G`, every free arc `(u, v) ∈ F(T)` automatically belongs
    to the BCCT residual (`v ∈ residualSet G T u`) and satisfies `d⁺_T(v) + 1 ≤ d⁺_T(u)`. -/
theorem tourn_freeArc_subset_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G T : V → V → Prop) [DecidableRel G] [DecidableRel T]
    (hExt : IsExtension G T) (hT : ∀ a b : V, a ≠ b → T a b ∨ T b a)
    {u v : V} (hf : (u, v) ∈ freeArcPairs T) :
    v ∈ residualSet G T u ∧ (outN T v).card + 1 ≤ (outN T u).card := by
  simp only [freeArcPairs, arcPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  obtain ⟨hTuv, hno3⟩ := hf
  constructor
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    rcases mem_closedInN.mp hx with rfl | hGxu
    · exact mem_closedOutN.mpr (Or.inr hTuv)
    · have hTxu : T x u := hExt.2 x u hGxu
      by_cases hxv : x = v
      · exact absurd (hxv ▸ hTxu) (hExt.1.2 u v hTuv)
      · rcases hT x v hxv with hTxv | hTvx
        · exact mem_closedOutN.mpr (Or.inr hTxv)
        · exact absurd ⟨x, hTvx, hTxu⟩ hno3
  · have hsub : insert v (outN T v) ⊆ outN T u := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzv
      · exact mem_outN.mpr hTuv
      · have hTvz : T v z := mem_outN.mp hzv
        by_cases huz : u = z
        · exact absurd (huz ▸ hTvz) (hExt.1.2 u v hTuv)
        · rcases hT u z huz with hTuz | hTzu
          · exact mem_outN.mpr hTuz
          · exact absurd ⟨z, hTvz, hTzu⟩ hno3
    have hv_not : v ∉ outN T v := fun h => hExt.1.1 v (mem_outN.mp h)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not] at hcard
    omega

/-- Every out-regular tournament (in particular every regular tournament) has empty free-arc poset. -/
theorem outRegular_tourn_freeArc_empty {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T] (hT_ori : IsOrientedRel T)
    (hT : ∀ a b : V, a ≠ b → T a b ∨ T b a)
    (r : ℕ) (hreg : ∀ v : V, (outN T v).card = r) :
    freeArcPairs T = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨u, v⟩ hf
  have h := (tourn_freeArc_subset_residual T T ⟨hT_ori, fun _ _ h => h⟩ hT hf).2
  rw [hreg u, hreg v] at h
  omega

/-!
### Part 21F: Theorem 7.7 — Weighted Extension Peeling, Free-Arc Matching Peeling, Non-Eulerian Sub-Degree-1 Hall, and Global Cut-Squared Bounds

Four airtight structural theorems closing the peeling & degree-1 layer of `CONJ E-EXT` and `CONJ B-FREE`:
1. `weighted_ext_arcPeel_mono`: deleting any extra arc `e = (u, v) ∈ A(H) \ A(G)` with
   `h_{H,w}(u) ≥ w v` and `h_{H,w}(v) ≤ -w u` never increases `Φ_{G,w}(H) + (1/2) ∑_x w_x |h_{H,w}(x)|`.
2. `freeArc_matching_peel_mono`: deleting any free arc `e = (u, v) ∈ F(D)` with `h_D(u) > 0 > h_D(v)`
   never increases `ν(B_free(D)) + ∑_x |h_D(x)| - |F(D)|`.
3. `oriented_subdeg_one_bipartite_hall` (+ corollary `oriented_freeMaxDeg_one_phiAbs_half`):
   general non-Eulerian sub-degree-1 Hall bound with `+(1/2) ∑ |h_D|` AND `+ ∑_S (A²)`.
4. `eulerian_global_cut_sq_bound`: exact global quadratic cut bound (forward + reverse `max`)
   for arbitrary `S ⊆ F(D)` in Eulerian `D`.
-/

/-- Weighted score `h_{H, w}(x) = ∑_{y ∈ N⁺_H(x)} w_y - ∑_{y ∈ N⁻_H(x)} w_y`. -/
def weightedScore {V : Type*} [Fintype V] [DecidableEq V]
    (H : V → V → Prop) [DecidableRel H] (w : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ outN H x, w y) - ∑ y ∈ inN H x, w y

/-- Weighted penalized extension functional `Φ̃_{G,w}(H) = Φ_w(G, H) + (1/2) ∑_x w_x |h_{H,w}(x)|`. -/
def weightedPhiTilde {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H] (w : V → ℝ) : ℝ :=
  phiW G H w + (1 / 2 : ℝ) * ∑ x : V, w x * |weightedScore H w x|

/-- **Theorem 7.7(a) (Weighted Extension Arc-Peeling Monotonicity for `CONJ E-EXT`):**
    Deleting any extra arc `e = (u, v) ∈ A(H) \ A(G)` with `h_{H,w}(u) ≥ w v` and
    `h_{H,w}(v) ≤ -w u` never increases `Φ̃_{G,w}(H)`. -/
theorem weighted_ext_arcPeel_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H]
    (hExt : IsExtension G H) (w : V → ℝ) (hw : ∀ x, 0 < w x)
    {u v : V} (hHuv : H u v)
    (hu_hi : w v ≤ weightedScore H w u) (hv_lo : weightedScore H w v ≤ -w u) :
    weightedPhiTilde G (fun a b => H a b ∧ ¬ (a = u ∧ b = v)) w ≤ weightedPhiTilde G H w := by
  classical
  let H' : V → V → Prop := fun a b => H a b ∧ ¬ (a = u ∧ b = v)
  have huv_ne : u ≠ v := fun h => hExt.1.1 u (h ▸ hHuv)
  -- 1. `Φ_w(G, H') - Φ_w(G, H) ≤ w u * w v`
  have hClosed_ne : ∀ x : V, x ≠ u → closedOutN H' x = closedOutN H x := by
    intro x hxu; ext y
    simp only [mem_closedOutN, H']
    exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr h'.1),
           fun h => h.elim Or.inl (fun h' => Or.inr ⟨h', fun hc => hxu hc.1⟩)⟩
  have hClosed_u : closedOutN H' u = (closedOutN H u).erase v := by
    ext y; simp only [mem_closedOutN, Finset.mem_erase, H']
    constructor
    · rintro (rfl | ⟨hHuy, hnot⟩)
      · exact ⟨huv_ne, Or.inl rfl⟩
      · exact ⟨fun hyv => hnot ⟨trivial, hyv⟩, Or.inr hHuy⟩
    · rintro ⟨hyv, rfl | hHuy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hHuy, fun hc => hyv hc.2⟩
  have hv_mem_Hu : v ∈ closedOutN H u := mem_closedOutN.mpr (Or.inr hHuv)
  have hplus_sub : plusG G (closedOutN H' u) ⊆ plusG G (closedOutN H u) := by
    intro y hy
    rcases mem_plusG.mp hy with h1 | ⟨a, ha, hGay⟩
    · rw [hClosed_u] at h1
      exact mem_plusG.mpr (Or.inl (Finset.mem_of_mem_erase h1))
    · rw [hClosed_u] at ha
      exact mem_plusG.mpr (Or.inr ⟨a, Finset.mem_of_mem_erase ha, hGay⟩)
  have hexp_u : expW G w (closedOutN H' u) - expW G w (closedOutN H u) ≤ w v := by
    rw [expW_eq_sub, expW_eq_sub]
    have h1 : (∑ y ∈ plusG G (closedOutN H' u), w y) ≤ ∑ y ∈ plusG G (closedOutN H u), w y :=
      Finset.sum_le_sum_of_subset_of_nonneg hplus_sub fun a _ _ => (hw a).le
    have h2 : (∑ y ∈ closedOutN H' u, w y) + w v = ∑ y ∈ closedOutN H u, w y := by
      rw [hClosed_u, add_comm, Finset.add_sum_erase _ _ hv_mem_Hu]
    linarith
  have hphi_diff : phiW G H' w - phiW G H w ≤ w u * w v := by
    unfold phiW
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ (fun x => w x * expW G w (closedOutN H x)) (Finset.mem_univ u)]
    have hrest : (∑ x ∈ Finset.univ.erase u, w x * expW G w (closedOutN H' x)) =
        ∑ x ∈ Finset.univ.erase u, w x * expW G w (closedOutN H x) :=
      Finset.sum_congr rfl fun x hx => by rw [hClosed_ne x (Finset.mem_erase.mp hx).1]
    rw [hrest]
    have hm : w u * (expW G w (closedOutN H' u) - expW G w (closedOutN H u)) ≤ w u * w v :=
      mul_le_mul_of_nonneg_left hexp_u (hw u).le
    linarith
  -- 2. Score update: `weightedScore H' w x = weightedScore H w x - (if x = u then w v else 0) + (if x = v then w u else 0)`
  have hout_eq : ∀ x : V, outN H' x = if x = u then (outN H u).erase v else outN H x := by
    intro x; by_cases hxu : x = u
    · rw [hxu, ite_eq_left rfl]; ext y; simp only [mem_outN, Finset.mem_erase, H']
      exact ⟨fun ⟨h, hn⟩ => ⟨fun hyv => hn ⟨trivial, hyv⟩, h⟩, fun ⟨hyv, h⟩ => ⟨h, fun hc => hyv hc.2⟩⟩
    · rw [ite_eq_right hxu]; ext y; simp only [mem_outN, H']
      exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hxu hc.1⟩⟩
  have hin_eq : ∀ x : V, inN H' x = if x = v then (inN H v).erase u else inN H x := by
    intro x; by_cases hxv : x = v
    · rw [hxv, ite_eq_left rfl]; ext y; simp only [mem_inN, Finset.mem_erase, H']
      exact ⟨fun ⟨h, hn⟩ => ⟨fun hyu => hn ⟨hyu, trivial⟩, h⟩, fun ⟨hyu, h⟩ => ⟨h, fun hc => hyu hc.1⟩⟩
    · rw [ite_eq_right hxv]; ext y; simp only [mem_inN, H']
      exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hxv hc.2⟩⟩
  have hscore_pt : ∀ x : V,
      w x * |weightedScore H' w x| + (if x = u then w u * w v else 0) + (if x = v then w u * w v else 0) =
      w x * |weightedScore H w x| := by
    intro x
    unfold weightedScore
    rw [hout_eq x, hin_eq x]
    by_cases hxu : x = u
    · rw [hxu, ite_eq_left rfl, ite_eq_right huv_ne, ite_eq_left rfl, ite_eq_right huv_ne, add_zero]
      have her : (∑ y ∈ (outN H u).erase v, w y) = (∑ y ∈ outN H u, w y) - w v := by
        have := Finset.add_sum_erase (outN H u) w (mem_outN.mpr hHuv); linarith
      rw [her]
      unfold weightedScore at hu_hi
      have h1 : 0 ≤ (∑ y ∈ outN H u, w y) - w v - ∑ y ∈ inN H u, w y := by linarith
      have h2 : 0 ≤ (∑ y ∈ outN H u, w y) - ∑ y ∈ inN H u, w y := by linarith [hw v]
      rw [abs_of_nonneg h1, abs_of_nonneg h2]; ring
    · by_cases hxv : x = v
      · rw [hxv, ite_eq_right huv_ne.symm, ite_eq_left rfl, ite_eq_right huv_ne.symm, ite_eq_left rfl, add_zero]
        have her : (∑ y ∈ (inN H v).erase u, w y) = (∑ y ∈ inN H v, w y) - w u := by
          have := Finset.add_sum_erase (inN H v) w (mem_inN.mpr hHuv); linarith
        rw [her]
        unfold weightedScore at hv_lo
        have h1 : (∑ y ∈ outN H v, w y) - ((∑ y ∈ inN H v, w y) - w u) ≤ 0 := by linarith
        have h2 : (∑ y ∈ outN H v, w y) - ∑ y ∈ inN H v, w y ≤ 0 := by linarith [hw u]
        rw [abs_of_nonpos h1, abs_of_nonpos h2]; ring
      · rw [ite_eq_right hxu, ite_eq_right hxv, ite_eq_right hxu, ite_eq_right hxv, add_zero, add_zero]
  have hscore_sum : (∑ x : V, w x * |weightedScore H' w x|) + 2 * (w u * w v) =
      ∑ x : V, w x * |weightedScore H w x| := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hscore_pt x
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
    linarith
  unfold weightedPhiTilde
  linarith

/-- Predicate: `M` is a valid matching in `B_free(D)` (between `F(D)` and `N₂^{ne}(D)`). -/
def IsFreeMatching {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (M : Finset ((V × V) × (V × V))) : Prop :=
  (∀ x ∈ M, x.1 ∈ freeArcPairs D ∧ x.2 ∈ nonEdgeN2Pairs D ∧ bipAdj D x.1 x.2) ∧
  (∀ x ∈ M, ∀ y ∈ M, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2)

/-- Maximum matching size `ν(B_free(D))` in the free-arc bipartite graph `B_free(D)`. -/
noncomputable def freeMatchingNum {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset ((V × V) × (V × V)))).filter (IsFreeMatching D)).sup Finset.card

/-- **Theorem 7.7(b) (Free-Arc Matching Peeling Monotonicity for `CONJ B-FREE`):**
    Deleting any free arc `e = (u, v) ∈ F(D)` with `h_D(u) > 0 > h_D(v)` never increases
    `ν(B_free(D)) + ∑_x |h_D(x)| - |F(D)|`. -/
theorem freeArc_matching_peel_mono {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    {u v : V} (he : (u, v) ∈ freeArcPairs D)
    (hu_pos : (inN D u).card < (outN D u).card)
    (hv_neg : (outN D v).card < (inN D v).card) :
    let D' : V → V → Prop := fun a b => D a b ∧ ¬ (a = u ∧ b = v)
    (freeMatchingNum D' : ℤ) + (∑ x : V, |((outN D' x).card : ℤ) - ((inN D' x).card : ℤ)|) -
        ((freeArcPairs D').card : ℤ) ≤
      (freeMatchingNum D : ℤ) + (∑ x : V, |((outN D x).card : ℤ) - ((inN D x).card : ℤ)|) -
        ((freeArcPairs D).card : ℤ) := by
  classical
  dsimp only
  let D' : V → V → Prop := fun a b => D a b ∧ ¬ (a = u ∧ b = v)
  have hhe := Finset.mem_filter.mp he
  have hDuv : D u v := (Finset.mem_filter.mp hhe.1).2
  have hno3 : ¬ ∃ z : V, D v z ∧ D z u := hhe.2
  have huv_ne : u ≠ v := fun h => hD.1 u (h ▸ hDuv)
  -- 1. `F(D') = F(D).erase (u, v)` because `(u, v)` lies in zero `3`-cycles of `D`!
  have hF_eq : freeArcPairs D' = (freeArcPairs D).erase (u, v) := by
    ext ⟨a, b⟩
    simp only [freeArcPairs, arcPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, D']
    constructor
    · rintro ⟨⟨hDab, hnot⟩, hno3'⟩
      refine ⟨fun h => hnot ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩, hDab, ?_⟩
      rintro ⟨z, hDbz, hDza⟩
      apply hno3'
      refine ⟨z, ⟨hDbz, ?_⟩, ⟨hDza, ?_⟩⟩
      · rintro ⟨rfl, rfl⟩; exact hno3 ⟨a, hDza, hDab⟩
      · rintro ⟨rfl, rfl⟩; exact hno3 ⟨b, hDab, hDbz⟩
    · rintro ⟨hnot, hDab, hno3_ab⟩
      exact ⟨⟨hDab, fun ⟨h1, h2⟩ => hnot (Prod.ext h1 h2)⟩, fun ⟨z, h1, h2⟩ => hno3_ab ⟨z, h1.1, h2.1⟩⟩
  have hF_card : (freeArcPairs D').card + 1 = (freeArcPairs D).card := by
    rw [hF_eq, Finset.card_erase_add_one he]
  -- 2. `ν(B_free(D')) ≤ ν(B_free(D)) + 1`: drop at most the single edge hitting `(u, v)`!
  have hnu_le : freeMatchingNum D' ≤ freeMatchingNum D + 1 := by
    unfold freeMatchingNum
    refine Finset.sup_le fun M hM => ?_
    have hM_valid : IsFreeMatching D' M := (Finset.mem_filter.mp hM).2
    let M' : Finset ((V × V) × (V × V)) := M.filter fun x => x.2 ≠ (u, v)
    let Mhit : Finset ((V × V) × (V × V)) := M.filter fun x => x.2 = (u, v)
    have hhit_le : Mhit.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      by_contra hxy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      exact (hM_valid.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy).2 (h1.trans h2.symm)
    have hM_split : Mhit.card + M'.card = M.card :=
      Finset.card_filter_add_card_filter_not (s := M) (p := fun x => x.2 = (u, v))
    have hM'_valid : IsFreeMatching D M' := by
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => hM_valid.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy⟩
      obtain ⟨hxM, hx_ne_uv⟩ := Finset.mem_filter.mp hx
      obtain ⟨hf', hp', hadj'⟩ := hM_valid.1 x hxM
      rw [hF_eq] at hf'
      have hf : x.1 ∈ freeArcPairs D := Finset.mem_of_mem_erase hf'
      have hp : x.2 ∈ nonEdgeN2Pairs D := by
        obtain ⟨hpN2', hnot_rev'⟩ := Finset.mem_filter.mp hp'
        obtain ⟨hne_p, hnot_fwd', z, h1, h2⟩ := mem_exactSecondN.mp (Finset.mem_filter.mp hpN2').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_exactSecondN.mpr ⟨hne_p, ?_, ⟨z, h1.1, h2.1⟩⟩⟩, ?_⟩
        · intro hDp
          apply hnot_fwd'
          exact ⟨hDp, fun ⟨h1eq, h2eq⟩ => hx_ne_uv (Prod.ext h1eq h2eq)⟩
        · intro hDp_rev
          apply hnot_rev'
          refine ⟨hDp_rev, fun ⟨h1eq, h2eq⟩ => ?_⟩
          -- If `x.2 = (v, u)`, then `v → z → u` in `D`, contradicting `hno3`!
          have hxv : x.2.1 = v := h2eq
          have hxu : x.2.2 = u := h1eq
          exact hno3 ⟨z, hxv ▸ h1.1, hxu ▸ h2.1⟩
      have hadj : bipAdj D x.1 x.2 := by
        rcases hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2.1⟩
        · exact Or.inr ⟨h1, h2.1⟩
      exact ⟨hf, hp, hadj⟩
    have hM'_le : M'.card ≤ ((Finset.univ : Finset (Finset ((V × V) × (V × V)))).filter (IsFreeMatching D)).sup Finset.card :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM'_valid⟩)
    omega
  -- 3. `∑ |h_{D'}| + 2 = ∑ |h_D|`
  have hupd := unweighted_score_eraseOne hDuv huv_ne
  have hH_sum : (∑ x : V, |((outN D' x).card : ℤ) - ((inN D' x).card : ℤ)|) + 2 =
      ∑ x : V, |((outN D x).card : ℤ) - ((inN D x).card : ℤ)| := by
    have hpt : ∀ x : V,
        |((outN D' x).card : ℤ) - ((inN D' x).card : ℤ)| +
          (if x = u then (1 : ℤ) else 0) + (if x = v then 1 else 0) =
        |((outN D x).card : ℤ) - ((inN D x).card : ℤ)| := by
      intro x
      have hs := hupd.1 x
      unfold posetScore at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
      have hsz : ((outN D' x).card : ℤ) - ((inN D' x).card : ℤ) =
          (((outN D x).card : ℤ) - ((inN D x).card : ℤ)) -
          (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
        have hcast : (((outN D' x).card : ℝ) - ((inN D' x).card : ℝ)) =
            ((((outN D x).card : ℤ) - ((inN D x).card : ℤ) -
              (if x = u then (1 : ℤ) else 0) + (if x = v then (1 : ℤ) else 0) : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hcast
      rw [hsz]
      by_cases hxu : x = u
      · rw [hxu, ite_eq_left rfl, ite_eq_right huv_ne]
        have hu1 : (1 : ℤ) ≤ ((outN D u).card : ℤ) - ((inN D u).card : ℤ) := by omega
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
      · by_cases hxv : x = v
        · rw [hxv, ite_eq_right huv_ne.symm, ite_eq_left rfl]
          have hv1 : ((outN D v).card : ℤ) - ((inN D v).card : ℤ) ≤ -1 := by omega
          rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; omega
        · rw [ite_eq_right hxu, ite_eq_right hxv, sub_zero, add_zero, add_zero, add_zero]
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt x
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
    linarith
  have hnu_z : (freeMatchingNum D' : ℤ) ≤ (freeMatchingNum D : ℤ) + 1 := by exact_mod_cast hnu_le
  have hF_z : ((freeArcPairs D').card : ℤ) + 1 = ((freeArcPairs D).card : ℤ) := by exact_mod_cast hF_card
  linarith

/-- **Theorem 7.7(c)(i) (General Non-Eulerian Sub-Degree-1 Hall Bound with `(A²)` Surplus):**
    For EVERY finite oriented graph `D` (not necessarily Eulerian!) and EVERY `S ⊆ F(D)` with
    `Δ⁺(S) ≤ 1` and `Δ⁻(S) ≤ 1`,
    `2 |S| + 2 ∑_{(u,v) ∈ S} (A²)_{uv} ≤ 2 |N_{B_free(D)}(S)| + ∑_x |h_D(x)|`. -/
theorem oriented_subdeg_one_bipartite_hall {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D)
    (hS_out : ∀ a : V, (S.filter fun e => e.1 = a).card ≤ 1)
    (hS_in : ∀ b : V, (S.filter fun e => e.2 = b).card ≤ 1) :
    2 * (S.card : ℤ) + 2 * (∑ e ∈ S, ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card : ℤ)) ≤
      2 * (((nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p).card : ℤ) +
      ∑ x : V, |((outN D x).card : ℤ) - ((inN D x).card : ℤ)| := by
  classical
  let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
  let h : V → ℤ := fun x => ((outN D x).card : ℤ) - ((inN D x).card : ℤ)
  -- For every `e = (u, v) ∈ S ⊆ F(D)`, `bipArcN D u v ⊆ T.filter (bipAdj D e)` and `deg(e) ≥ 2 + 2(A²) + h v - h u`
  have hdegL : ∀ e ∈ S,
      2 + 2 * ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card : ℤ) + h e.2 - h e.1 ≤
      ((T.filter fun p => bipAdj D e p).card : ℤ) := by
    intro ⟨u, v⟩ heS
    have hfree : (u, v) ∈ freeArcPairs D := hSsub heS
    have hDuv : D u v := (Finset.mem_filter.mp (Finset.mem_filter.mp hfree).1).2
    have hdeg := bipartite_arc_deg_eq D hD hDuv
    have hsub : bipArcN D u v ⊆ T.filter fun p => bipAdj D (u, v) p := by
      intro p hp
      have hp_ne := freeArc_bipN_subset_nonEdge D hfree hp
      have hadj := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_ne, ⟨(u, v), heS, hadj⟩⟩, hadj⟩
    have hcard_le : ((bipArcN D u v).card : ℤ) ≤ ((T.filter fun p => bipAdj D (u, v) p).card : ℤ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hc1 : (0 : ℤ) ≤ ((Finset.univ.filter fun z : V => D u z ∧ z ≠ v ∧ ¬ D v z ∧ ¬ D z v).card : ℤ) :=
      Nat.cast_nonneg _
    have hc2 : (0 : ℤ) ≤ ((Finset.univ.filter fun z : V => D z v ∧ z ≠ u ∧ ¬ D u z ∧ ¬ D z u).card : ℤ) :=
      Nat.cast_nonneg _
    dsimp only [h] at hdeg ⊢
    linarith
  -- Every `p ∈ T` has degree ≤ 2 into `S`
  have hdegR : ∀ p ∈ T, (S.filter fun e => bipAdj D e p).card ≤ 2 := by
    intro ⟨a, b⟩ _
    have hsub : (S.filter fun e => bipAdj D e (a, b)) ⊆
        (S.filter fun e => e.1 = a) ∪ (S.filter fun e => e.2 = b) := by
      intro e he
      obtain ⟨heS, hadj⟩ := Finset.mem_filter.mp he
      rw [Finset.mem_union]
      rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨heS, h1.symm⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨heS, h2.symm⟩)
    calc (S.filter fun e => bipAdj D e (a, b)).card
        ≤ ((S.filter fun e => e.1 = a) ∪ (S.filter fun e => e.2 = b)).card := Finset.card_le_card hsub
      _ ≤ (S.filter fun e => e.1 = a).card + (S.filter fun e => e.2 = b).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hS_out a) (hS_in b)
  have hdc_nat : (∑ e ∈ S, (T.filter fun p => bipAdj D e p).card) =
      ∑ p ∈ T, (S.filter fun e => bipAdj D e p).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hdc : (∑ e ∈ S, ((T.filter fun p => bipAdj D e p).card : ℤ)) ≤ 2 * (T.card : ℤ) := by
    have hR : (∑ p ∈ T, (S.filter fun e => bipAdj D e p).card) ≤ 2 * T.card := by
      calc (∑ p ∈ T, (S.filter fun e => bipAdj D e p).card)
          ≤ ∑ _p ∈ T, 2 := Finset.sum_le_sum hdegR
        _ = 2 * T.card := by simp [mul_comm]
    rw [← hdc_nat] at hR
    exact_mod_cast hR
  -- Score telescope: `∑_{(u,v) ∈ S} (h v - h u) = ∑_x (d⁻_S(x) - d⁺_S(x)) * h x ≥ -∑_x |h x|`
  have hscore_lb : -(∑ x : V, |h x|) ≤ ∑ e ∈ S, (h e.2 - h e.1) := by
    have hsplit : (∑ e ∈ S, (h e.2 - h e.1)) =
        ∑ x : V, (((S.filter fun e => e.2 = x).card : ℤ) - ((S.filter fun e => e.1 = x).card : ℤ)) * h x := by
      have h1 : (∑ e ∈ S, h e.2) = ∑ x : V, ((S.filter fun e => e.2 = x).card : ℤ) * h x := by
        have : (∑ e ∈ S, h e.2) = ∑ e ∈ S, ∑ x : V, if e.2 = x then h x else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_ite_eq Finset.univ e.2 (fun x => h x), ite_eq_left (Finset.mem_univ _)]
        rw [this, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ e ∈ S, h e.1) = ∑ x : V, ((S.filter fun e => e.1 = x).card : ℤ) * h x := by
        have : (∑ e ∈ S, h e.1) = ∑ e ∈ S, ∑ x : V, if e.1 = x then h x else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_ite_eq Finset.univ e.1 (fun x => h x), ite_eq_left (Finset.mem_univ _)]
        rw [this, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have ho : (S.filter fun e => e.1 = x).card ≤ 1 := hS_out x
    have hi : (S.filter fun e => e.2 = x).card ≤ 1 := hS_in x
    have hc_lo : (-1 : ℤ) ≤ ((S.filter fun e => e.2 = x).card : ℤ) - ((S.filter fun e => e.1 = x).card : ℤ) := by omega
    have hc_hi : ((S.filter fun e => e.2 = x).card : ℤ) - ((S.filter fun e => e.1 = x).card : ℤ) ≤ 1 := by omega
    rcases le_total 0 (h x) with hh | hh
    · rw [abs_of_nonneg hh]; nlinarith only [hc_lo, hh]
    · rw [abs_of_nonpos hh]; nlinarith only [hc_hi, hh]
  have hsumL := Finset.sum_le_sum hdegL
  have hsum_simp : (∑ e ∈ S, (2 + 2 * ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card : ℤ) + h e.2 - h e.1)) =
      2 * (S.card : ℤ) + 2 * (∑ e ∈ S, ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card : ℤ)) +
      ∑ e ∈ S, (h e.2 - h e.1) := by
    have : ∀ e ∈ S, 2 + 2 * ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card : ℤ) + h e.2 - h e.1 =
        (2 + 2 * ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card : ℤ)) + (h e.2 - h e.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_simp] at hsumL
  change 2 * (S.card : ℤ) + 2 * (∑ e ∈ S, ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card : ℤ)) ≤
    2 * (T.card : ℤ) + ∑ x : V, |h x|
  linarith

/-- Corollary of Theorem 7.7(c)(i): every oriented graph `D` with `Δ⁺(F(D)) ≤ 1` and `Δ⁻(F(D)) ≤ 1`
    satisfies `|A(D)| ≤ |N₂(D)| + (1/2) ∑_x |h_D(x)|` (a factor-of-2 tightening of `Φ_abs(D) ≥ 0`). -/
theorem oriented_freeMaxDeg_one_phiAbs_half {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (hF_out : ∀ a : V, ((freeArcPairs D).filter fun e => e.1 = a).card ≤ 1)
    (hF_in : ∀ b : V, ((freeArcPairs D).filter fun e => e.2 = b).card ≤ 1) :
    2 * ((arcPairs D).card : ℤ) ≤
      2 * ((n2Pairs D).card : ℤ) + ∑ x : V, |((outN D x).card : ℤ) - ((inN D x).card : ℤ)| := by
  have h1 := oriented_subdeg_one_bipartite_hall D hD (freeArcPairs D) Subset.rfl hF_out hF_in
  have hsub : ((nonEdgeN2Pairs D).filter fun p => ∃ e ∈ freeArcPairs D, bipAdj D e p).card ≤
      (nonEdgeN2Pairs D).card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsub_z : (((nonEdgeN2Pairs D).filter fun p => ∃ e ∈ freeArcPairs D, bipAdj D e p).card : ℤ) ≤
      ((nonEdgeN2Pairs D).card : ℤ) := by exact_mod_cast hsub
  have ha2_nn : (0 : ℤ) ≤ ∑ e ∈ freeArcPairs D, ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hid := weighted_n2_sub_arcs_eq_free D hD (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hid
  have hid_z : ((n2Pairs D).card : ℤ) - ((arcPairs D).card : ℤ) =
      ((nonEdgeN2Pairs D).card : ℤ) - ((freeArcPairs D).card : ℤ) := by
    have hcast : (((n2Pairs D).card : ℤ) - ((arcPairs D).card : ℤ) : ℝ) =
        (((nonEdgeN2Pairs D).card : ℤ) - ((freeArcPairs D).card : ℤ) : ℝ) := by
      push_cast; exact hid
    exact_mod_cast hcast
  linarith

/-- Forward half of Theorem 7.7(c)(ii): exact Eulerian global quadratic cut lower bound for
    arbitrary `S ⊆ F(D)`. -/
theorem eulerian_global_cut_sq_fwd {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D) :
    let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
    (∑ u : V, (S.filter fun e => e.1 = u).card ^ 2) + S.card +
      (∑ u : V, (((Finset.univ.filter fun z : V => z ≠ u ∧ ¬ D z u ∧ (u, z) ∉ S) ×ˢ
        (Finset.univ.filter fun x : V => (u, x) ∈ S)).filter fun p => D p.1 p.2).card) ≤
      (∑ u : V, (S.filter fun e => e.1 = u).card * (T.filter fun p => p.1 = u).card) +
      (∑ v : V, (S.filter fun e => e.2 = v).card * (T.filter fun p => p.2 = v).card) := by
  classical
  dsimp only
  let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
  -- Pointwise bound at each `u : V`:
  -- `k_u² + k_u + e(Z_u^+, X_u) ≤ k_u * d_T^+(u) + ∑_{v ∈ X_u} d_T^-(v)`
  have hpt : ∀ u : V,
      (S.filter fun e => e.1 = u).card ^ 2 + (S.filter fun e => e.1 = u).card +
        (((Finset.univ.filter fun z : V => z ≠ u ∧ ¬ D z u ∧ (u, z) ∉ S) ×ˢ
          (Finset.univ.filter fun x : V => (u, x) ∈ S)).filter (fun p => D p.1 p.2)).card ≤
      (S.filter fun e => e.1 = u).card * (T.filter fun p => p.1 = u).card +
        ∑ v ∈ Finset.univ.filter (fun x : V => (u, x) ∈ S), (T.filter fun p => p.2 = v).card := by
    intro u
    let X : Finset V := Finset.univ.filter fun x => (u, x) ∈ S
    let Z : Finset V := Finset.univ.filter fun z => z ≠ u ∧ ¬ D z u ∧ (u, z) ∉ S
    have hk_eq : (S.filter fun e => e.1 = u).card = X.card := by
      have hbij : (S.filter fun e => e.1 = u) = X.image fun x => (u, x) := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, X, Prod.mk.injEq]
        exact ⟨fun ⟨hS, hau⟩ => ⟨b, hau ▸ hS, hau.symm, rfl⟩, fun ⟨x, hx, hua, hxb⟩ => ⟨hua ▸ hxb ▸ hx, hua.symm⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    rw [hk_eq]
    have hXsub : X ⊆ outN D u := by
      intro x hx
      have hfree := hSsub (Finset.mem_filter.mp hx).2
      exact mem_outN.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hfree).1).2
    let k := X.card
    let d := (outN D u).card
    have hk_le_d : k ≤ d := Finset.card_le_card hXsub
    let Y : Finset V := (X.biUnion (outN D)) \ closedOutN D u
    have hY_le : Y.card ≤ (T.filter fun p => p.1 = u).card := by
      have hsub : Y.image (fun y => (u, y)) ⊆ T.filter fun p => p.1 = u := by
        intro p hp
        obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hy_bi, hy_notH⟩ := Finset.mem_sdiff.mp hyY
        obtain ⟨v, hvX, hvy⟩ := Finset.mem_biUnion.mp hy_bi
        have hvS : (u, v) ∈ S := (Finset.mem_filter.mp hvX).2
        have hDuv : D u v := mem_outN.mp (hXsub hvX)
        have hDvy : D v y := mem_outN.mp hvy
        have hne : y ≠ u := fun h => hy_notH (h ▸ mem_closedOutN.mpr (Or.inl rfl))
        have hnotD : ¬ D u y := fun h => hy_notH (mem_closedOutN.mpr (Or.inr h))
        have hbip : (u, y) ∈ bipArcN D u v :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_exactSecondN.mpr ⟨hne, hnotD, ⟨v, hDuv, hDvy⟩⟩⟩,
            Or.inl ⟨rfl, hDvy⟩⟩
        have hneN2 := freeArc_bipN_subset_nonEdge D (hSsub hvS) hbip
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hneN2, ⟨(u, v), hvS, Or.inl ⟨rfl, hDvy⟩⟩⟩, rfl⟩
      calc Y.card = (Y.image fun y => (u, y)).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)).symm
        _ ≤ (T.filter fun p => p.1 = u).card := Finset.card_le_card hsub
    -- Cut identity on `X`: `eOut = eIn`
    let eOut : ℕ := ∑ x ∈ X, (outN D x \ X).card
    let eIn : ℕ := ∑ x ∈ X, (inN D x \ X).card
    have hcut : eOut = eIn := by
      have h1 : eOut + ∑ x ∈ X, (outN D x ∩ X).card = ∑ x ∈ X, (outN D x).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.card_sdiff_add_card_inter _ _
      have h2 : eIn + ∑ x ∈ X, (inN D x ∩ X).card = ∑ x ∈ X, (inN D x).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.card_sdiff_add_card_inter _ _
      have hintern : (∑ x ∈ X, (outN D x ∩ X).card) = ∑ x ∈ X, (inN D x ∩ X).card := by
        have ho : (∑ x ∈ X, (outN D x ∩ X).card) = ∑ x ∈ X, ∑ y ∈ X, if D x y then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have : outN D x ∩ X = X.filter fun y => D x y := by ext y; simp [mem_outN, and_comm]
          rw [this, Finset.sum_boole]; simp
        have hi : (∑ x ∈ X, (inN D x ∩ X).card) = ∑ x ∈ X, ∑ y ∈ X, if D y x then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have : inN D x ∩ X = X.filter fun y => D y x := by ext y; simp [mem_inN, and_comm]
          rw [this, Finset.sum_boole]; simp
        rw [ho, hi, Finset.sum_comm]
      have htot : (∑ x ∈ X, (outN D x).card) = ∑ x ∈ X, (inN D x).card :=
        Finset.sum_congr rfl fun x _ => heul x
      omega
    have heOut_le : eOut ≤ k * (Y.card + (d - k)) := by
      have hptO : ∀ x ∈ X, (outN D x \ X).card ≤ Y.card + (d - k) := by
        intro x hxX
        have hsub : outN D x \ X ⊆ Y ∪ (outN D u \ X) := by
          intro y hy
          obtain ⟨hy_out, hy_notX⟩ := Finset.mem_sdiff.mp hy
          by_cases hyH : y ∈ closedOutN D u
          · rcases mem_closedOutN.mp hyH with hyu | hDuy
            · exact absurd (hyu ▸ mem_outN.mp hy_out) (hD.2 u x (mem_outN.mp (hXsub hxX)))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_outN.mpr hDuy, hy_notX⟩))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxX, hy_out⟩, hyH⟩))
        calc (outN D x \ X).card
            ≤ (Y ∪ (outN D u \ X)).card := Finset.card_le_card hsub
          _ ≤ Y.card + (outN D u \ X).card := Finset.card_union_le _ _
          _ = Y.card + (d - k) := by rw [Finset.card_sdiff_of_subset hXsub]
      calc eOut ≤ ∑ _x ∈ X, (Y.card + (d - k)) := Finset.sum_le_sum hptO
        _ = k * (Y.card + (d - k)) := by simp [k]
    -- Partition `inN D x \ X` into `{u}`, `inN D x ∩ inN D u`, and `inN D x ∩ Z`!
    let eu : ℕ := ((inN D u ×ˢ X).filter fun p => D p.1 p.2).card
    let eZ : ℕ := ((Z ×ˢ X).filter fun p => D p.1 p.2).card
    have hu_notX : u ∉ X := fun huX => hD.1 u (mem_outN.mp (hXsub huX))
    have hin_disj_X : Disjoint (inN D u) X := by
      rw [Finset.disjoint_left]; intro a ha haX
      exact hD.2 a u (mem_inN.mp ha) (mem_outN.mp (hXsub haX))
    have hZ_disj_X : Disjoint Z X := by
      rw [Finset.disjoint_left]; intro a ha haX
      exact (Finset.mem_filter.mp ha).2.2.2 (Finset.mem_filter.mp haX).2
    have hZ_disj_in : Disjoint Z (inN D u) := by
      rw [Finset.disjoint_left]; intro a ha ha_in
      exact (Finset.mem_filter.mp ha).2.2.1 (mem_inN.mp ha_in)
    have heIn_ge : k + eu + eZ ≤ eIn := by
      have heu_eq : eu = ∑ x ∈ X, (inN D x ∩ inN D u).card := by
        dsimp only [eu]; rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only; rw [← Finset.card_filter]; congr 1; ext a; simp [mem_inN, and_comm]
      have heZ_eq : eZ = ∑ x ∈ X, (inN D x ∩ Z).card := by
        dsimp only [eZ]; rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only; rw [← Finset.card_filter]; congr 1; ext a; simp [mem_inN, and_comm]
      rw [heu_eq, heZ_eq]
      have hptI : ∀ x ∈ X, 1 + (inN D x ∩ inN D u).card + (inN D x ∩ Z).card ≤ (inN D x \ X).card := by
        intro x hxX
        have hu_mem : u ∈ inN D x \ X := Finset.mem_sdiff.mpr ⟨mem_inN.mpr (mem_outN.mp (hXsub hxX)), hu_notX⟩
        have hu_not_U : u ∉ (inN D x ∩ inN D u) ∪ (inN D x ∩ Z) := by
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact hD.1 u (mem_inN.mp (Finset.mem_inter.mp h1).2)
          · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1 rfl
        have hdisj_UZ : Disjoint (inN D x ∩ inN D u) (inN D x ∩ Z) :=
          Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right hZ_disj_in.symm)
        have hsub : insert u ((inN D x ∩ inN D u) ∪ (inN D x ∩ Z)) ⊆ inN D x \ X := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hu_mem
          · rcases Finset.mem_union.mp ha' with h1 | h2
            · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h1).1, Finset.disjoint_left.mp hin_disj_X (Finset.mem_inter.mp h1).2⟩
            · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h2).1, Finset.disjoint_left.mp hZ_disj_X (Finset.mem_inter.mp h2).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu_not_U, Finset.card_union_of_disjoint hdisj_UZ] at hc
        omega
      calc k + (∑ x ∈ X, (inN D x ∩ inN D u).card) + ∑ x ∈ X, (inN D x ∩ Z).card
          = ∑ x ∈ X, (1 + (inN D x ∩ inN D u).card + (inN D x ∩ Z).card) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, k]
        _ ≤ eIn := Finset.sum_le_sum hptI
    -- `k * d - eu = |{(a, v) ∈ inN D u × X | ¬ D a v}| ≤ ∑_{v ∈ X} d_T^-(v)`
    let Fbwd : Finset (V × V) := (inN D u ×ˢ X).filter fun p => ¬ D p.1 p.2
    have heu_add : eu + Fbwd.card = k * d := by
      have h1 := Finset.card_filter_add_card_filter_not (s := inN D u ×ˢ X) (p := fun p => D p.1 p.2)
      rw [Finset.card_product, ← heul u, mul_comm] at h1
      exact h1
    have hFbwd_le : Fbwd.card ≤ ∑ v ∈ X, (T.filter fun p => p.2 = v).card := by
      have hcard_eq : Fbwd.card = ∑ v ∈ X, ((inN D u).filter fun a => ¬ D a v).card := by
        dsimp only [Fbwd]; rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      rw [hcard_eq]
      refine Finset.sum_le_sum fun v hvX => ?_
      have hvS : (u, v) ∈ S := (Finset.mem_filter.mp hvX).2
      have hDuv : D u v := mem_outN.mp (hXsub hvX)
      have hsub : ((inN D u).filter fun a => ¬ D a v).image (fun a => (a, v)) ⊆ T.filter fun p => p.2 = v := by
        intro p hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨ha_in, hnotD⟩ := Finset.mem_filter.mp ha
        have hDau : D a u := mem_inN.mp ha_in
        have hne : v ≠ a := fun h => hD.2 a u hDau (h ▸ hDuv)
        have hbip : (a, v) ∈ bipArcN D u v :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_exactSecondN.mpr ⟨hne, hnotD, ⟨u, hDau, hDuv⟩⟩⟩,
            Or.inr ⟨rfl, hDau⟩⟩
        have hneN2 := freeArc_bipN_subset_nonEdge D (hSsub hvS) hbip
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hneN2, ⟨(u, v), hvS, Or.inr ⟨rfl, hDau⟩⟩⟩, rfl⟩
      calc ((inN D u).filter fun a => ¬ D a v).card
          = (((inN D u).filter fun a => ¬ D a v).image fun a => (a, v)).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)).symm
        _ ≤ (T.filter fun p => p.2 = v).card := Finset.card_le_card hsub
    -- Combine: `k + eu + eZ ≤ k * (Y.card + (d - k))` and `eu + Fbwd.card = k * d`
    -- `⇒ k^2 + k + eZ ≤ k * Y.card + Fbwd.card ≤ k * d_T^+(u) + ∑_{v ∈ X} d_T^-(v)`
    have hkd_mul : k * (Y.card + (d - k)) + k ^ 2 = k * Y.card + k * d := by
      have h1 : (Y.card + (d - k)) + k = Y.card + d := by omega
      calc k * (Y.card + (d - k)) + k ^ 2 = k * ((Y.card + (d - k)) + k) := by ring
        _ = k * (Y.card + d) := by rw [h1]
        _ = k * Y.card + k * d := by ring
    have hmul_Y : k * Y.card ≤ k * (T.filter fun p => p.1 = u).card := Nat.mul_le_mul_left k hY_le
    change k ^ 2 + k + eZ ≤ k * (T.filter fun p => p.1 = u).card + ∑ v ∈ X, (T.filter fun p => p.2 = v).card
    omega
  -- Sum `hpt u` over all `u : V`
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpt u
  simp only [Finset.sum_add_distrib] at hsum
  have hS_card : (∑ u : V, (S.filter fun e => e.1 = u).card) = S.card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have h1 : ∀ e ∈ S, (∑ u : V, if e.1 = u then 1 else 0) = 1 := fun e _ => by
      rw [Finset.sum_ite_eq Finset.univ e.1 (fun _ => (1 : ℕ)), ite_eq_left (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_dTm : (∑ u : V, ∑ v ∈ Finset.univ.filter (fun x : V => (u, x) ∈ S), (T.filter fun p => p.2 = v).card) =
      ∑ v : V, (S.filter fun e => e.2 = v).card * (T.filter fun p => p.2 = v).card := by
    have h1 : ∀ u : V, (∑ v ∈ Finset.univ.filter (fun x : V => (u, x) ∈ S), (T.filter fun p => p.2 = v).card) =
        ∑ v : V, if (u, v) ∈ S then (T.filter fun p => p.2 = v).card else 0 := fun u =>
      Finset.sum_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hbij : (S.filter fun e => e.2 = v) = (Finset.univ.filter fun u : V => (u, v) ∈ S).image fun u => (u, v) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨hS, hbv⟩ => ⟨a, hbv ▸ hS, rfl, hbv.symm⟩, fun ⟨u, hu, hua, hvb⟩ => ⟨hua ▸ hvb ▸ hu, hvb.symm⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  rw [hS_card, hsum_dTm] at hsum
  exact hsum

/-- **Theorem 7.7(c)(ii) (Full Dual Global Quadratic Cut Bound in Eulerian `D`):**
    Combines `eulerian_global_cut_sq_fwd` on `D` and on its reversal `D^rev` to give the exact
    `max (fwd_sq + fwd_Z) (bwd_sq + bwd_Z) + |S|` lower bound on `∑ d⁺_S d⁺_T + ∑ d⁻_S d⁻_T`. -/
theorem eulerian_global_cut_sq_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D) :
    let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
    max ((∑ u : V, (S.filter fun e => e.1 = u).card ^ 2) +
          (∑ u : V, (((Finset.univ.filter fun z : V => z ≠ u ∧ ¬ D z u ∧ (u, z) ∉ S) ×ˢ
            (Finset.univ.filter fun x : V => (u, x) ∈ S)).filter fun p => D p.1 p.2).card))
        ((∑ v : V, (S.filter fun e => e.2 = v).card ^ 2) +
          (∑ v : V, (((Finset.univ.filter fun x : V => (x, v) ∈ S) ×ˢ
            (Finset.univ.filter fun z : V => z ≠ v ∧ ¬ D v z ∧ (z, v) ∉ S)).filter fun p => D p.1 p.2).card)) +
      S.card ≤
      (∑ u : V, (S.filter fun e => e.1 = u).card * (T.filter fun p => p.1 = u).card) +
      (∑ v : V, (S.filter fun e => e.2 = v).card * (T.filter fun p => p.2 = v).card) := by
  classical
  dsimp only
  have hfwd := eulerian_global_cut_sq_fwd D hD heul S hSsub
  -- Apply `eulerian_global_cut_sq_fwd` to `D^rev` and `S^rev = S.image Prod.swap`
  let Drev : V → V → Prop := fun a b => D b a
  have hDrev : IsOrientedRel Drev := ⟨hD.1, fun a b h1 h2 => hD.2 b a h1 h2⟩
  have hout_rev : ∀ v : V, outN Drev v = inN D v := fun v => by ext x; simp [mem_outN, mem_inN, Drev]
  have hin_rev : ∀ v : V, inN Drev v = outN D v := fun v => by ext x; simp [mem_outN, mem_inN, Drev]
  have heul_rev : ∀ v : V, (outN Drev v).card = (inN Drev v).card := fun v => by
    rw [hout_rev, hin_rev, heul v]
  let Srev : Finset (V × V) := S.image Prod.swap
  have hSrev_sub : Srev ⊆ freeArcPairs Drev := by
    intro ⟨a, b⟩ hab
    obtain ⟨⟨u, v⟩, huvS, heq⟩ := Finset.mem_image.mp hab
    cases heq
    have hfree := Finset.mem_filter.mp (hSsub huvS)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hfree.1).2⟩, ?_⟩
    rintro ⟨z, h1, h2⟩; exact hfree.2 ⟨z, h2, h1⟩
  have hbwd := eulerian_global_cut_sq_fwd Drev hDrev heul_rev Srev hSrev_sub
  let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
  let Trev : Finset (V × V) := (nonEdgeN2Pairs Drev).filter fun p => ∃ e ∈ Srev, bipAdj Drev e p
  have hTrev_eq : Trev = T.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Trev, T, Srev, nonEdgeN2Pairs, n2Pairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, mem_exactSecondN, bipAdj, Drev]
    constructor
    · rintro ⟨⟨⟨hne, hnotba, z, hDbz, hDza⟩, hnotab⟩, ⟨c, d⟩, ⟨⟨u, v⟩, huvS, heq⟩, hadj⟩
      cases heq
      refine ⟨(b, a), ⟨⟨⟨hne.symm, hnotba, z, hDza, hDbz⟩, hnotab⟩, ⟨(u, v), huvS, ?_⟩⟩, rfl⟩
      rcases hadj with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, h⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨⟨hne, hnotxy, z, hDxz, hDzy⟩, hnotyx⟩, ⟨⟨u, v⟩, huvS, hadj⟩⟩, heq⟩
      cases heq
      refine ⟨⟨⟨hne.symm, hnotxy, z, hDzy, hDxz⟩, hnotyx⟩, (v, u), ⟨(u, v), huvS, rfl⟩, ?_⟩
      rcases hadj with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, h⟩
  have hSrev_card : Srev.card = S.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hS1 : ∀ v : V, (Srev.filter fun e => e.1 = v).card = (S.filter fun e => e.2 = v).card := by
    intro v
    have heq : (Srev.filter fun e => e.1 = v) = (S.filter fun e => e.2 = v).image Prod.swap := by
      ext ⟨a, b⟩; simp only [Srev, Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨⟨u, w, h, h1, h2⟩, hav⟩ => ⟨u, w, ⟨h, h1 ▸ hav⟩, h1, h2⟩,
             fun ⟨u, w, ⟨h, hwv⟩, h1, h2⟩ => ⟨⟨u, w, h, h1, h2⟩, h1 ▸ hwv⟩⟩
    rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hS2 : ∀ u : V, (Srev.filter fun e => e.2 = u).card = (S.filter fun e => e.1 = u).card := by
    intro u
    have heq : (Srev.filter fun e => e.2 = u) = (S.filter fun e => e.1 = u).image Prod.swap := by
      ext ⟨a, b⟩; simp only [Srev, Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨⟨v, w, h, h1, h2⟩, hbu⟩ => ⟨v, w, ⟨h, h2 ▸ hbu⟩, h1, h2⟩,
             fun ⟨v, w, ⟨h, hvu⟩, h1, h2⟩ => ⟨⟨v, w, h, h1, h2⟩, h2 ▸ hvu⟩⟩
    rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hT1 : ∀ v : V, (Trev.filter fun p => p.1 = v).card = (T.filter fun p => p.2 = v).card := by
    intro v
    have heq : (Trev.filter fun p => p.1 = v) = (T.filter fun p => p.2 = v).image Prod.swap := by
      rw [hTrev_eq]; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨⟨u, w, h, h1, h2⟩, hav⟩ => ⟨u, w, ⟨h, h1 ▸ hav⟩, h1, h2⟩,
             fun ⟨u, w, ⟨h, hwv⟩, h1, h2⟩ => ⟨⟨u, w, h, h1, h2⟩, h1 ▸ hwv⟩⟩
    rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hT2 : ∀ u : V, (Trev.filter fun p => p.2 = u).card = (T.filter fun p => p.1 = u).card := by
    intro u
    have heq : (Trev.filter fun p => p.2 = u) = (T.filter fun p => p.1 = u).image Prod.swap := by
      rw [hTrev_eq]; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨⟨v, w, h, h1, h2⟩, hbu⟩ => ⟨v, w, ⟨h, h2 ▸ hbu⟩, h1, h2⟩,
             fun ⟨v, w, ⟨h, hvu⟩, h1, h2⟩ => ⟨⟨v, w, h, h1, h2⟩, h2 ▸ hvu⟩⟩
    rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hZ_eq : ∀ v : V,
      (((Finset.univ.filter fun z : V => z ≠ v ∧ ¬ Drev z v ∧ (v, z) ∉ Srev) ×ˢ
        (Finset.univ.filter fun x : V => (v, x) ∈ Srev)).filter fun p => Drev p.1 p.2).card =
      (((Finset.univ.filter fun x : V => (x, v) ∈ S) ×ˢ
        (Finset.univ.filter fun z : V => z ≠ v ∧ ¬ D v z ∧ (z, v) ∉ S)).filter fun p => D p.1 p.2).card := by
    intro v
    have hmem_Srev : ∀ a b : V, (a, b) ∈ Srev ↔ (b, a) ∈ S := fun a b => by
      simp only [Srev, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨u, w, h, h1, h2⟩ => h1 ▸ h2 ▸ h, fun h => ⟨b, a, h, rfl, rfl⟩⟩
    have heq : (((Finset.univ.filter fun z : V => z ≠ v ∧ ¬ Drev z v ∧ (v, z) ∉ Srev) ×ˢ
          (Finset.univ.filter fun x : V => (v, x) ∈ Srev)).filter fun p => Drev p.1 p.2) =
        (((Finset.univ.filter fun x : V => (x, v) ∈ S) ×ˢ
          (Finset.univ.filter fun z : V => z ≠ v ∧ ¬ D v z ∧ (z, v) ∉ S)).filter fun p => D p.1 p.2).image Prod.swap := by
      ext ⟨z, x⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, hmem_Srev, Drev]
      exact ⟨fun ⟨⟨⟨h1, h2, h3⟩, hx⟩, hDxz⟩ => ⟨x, z, ⟨⟨hx, h1, h2, h3⟩, hDxz⟩, rfl, rfl⟩,
             fun ⟨a, b, ⟨⟨ha, h1, h2, h3⟩, hDab⟩, hbz, hax⟩ => ⟨⟨⟨hbz ▸ h1, hbz ▸ h2, hbz ▸ h3⟩, hax ▸ ha⟩, hax ▸ hbz ▸ hDab⟩⟩
    rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hbwd' : (∑ v : V, (S.filter fun e => e.2 = v).card ^ 2) +
      (∑ v : V, (((Finset.univ.filter fun x : V => (x, v) ∈ S) ×ˢ
        (Finset.univ.filter fun z : V => z ≠ v ∧ ¬ D v z ∧ (z, v) ∉ S)).filter fun p => D p.1 p.2).card) +
      S.card ≤
      (∑ u : V, (S.filter fun e => e.1 = u).card * (T.filter fun p => p.1 = u).card) +
      (∑ v : V, (S.filter fun e => e.2 = v).card * (T.filter fun p => p.2 = v).card) := by
    dsimp only at hbwd
    change (∑ u : V, (Srev.filter fun e => e.1 = u).card ^ 2) + Srev.card +
      (∑ u : V, (((Finset.univ.filter fun z : V => z ≠ u ∧ ¬ Drev z u ∧ (u, z) ∉ Srev) ×ˢ
        (Finset.univ.filter fun x : V => (u, x) ∈ Srev)).filter fun p => Drev p.1 p.2).card) ≤
      (∑ u : V, (Srev.filter fun e => e.1 = u).card * (Trev.filter fun p => p.1 = u).card) +
      (∑ v : V, (Srev.filter fun e => e.2 = v).card * (Trev.filter fun p => p.2 = v).card) at hbwd
    simp only [hSrev_card, hS1, hS2, hT1, hT2, hZ_eq] at hbwd
    omega
  have hfwd' : (∑ u : V, (S.filter fun e => e.1 = u).card ^ 2) +
      (∑ u : V, (((Finset.univ.filter fun z : V => z ≠ u ∧ ¬ D z u ∧ (u, z) ∉ S) ×ˢ
        (Finset.univ.filter fun x : V => (u, x) ∈ S)).filter fun p => D p.1 p.2).card) +
      S.card ≤
      (∑ u : V, (S.filter fun e => e.1 = u).card * (T.filter fun p => p.1 = u).card) +
      (∑ v : V, (S.filter fun e => e.2 = v).card * (T.filter fun p => p.2 = v).card) := by
    dsimp only at hfwd
    change (∑ u : V, (S.filter fun e => e.1 = u).card ^ 2) + S.card +
      (∑ u : V, (((Finset.univ.filter fun z : V => z ≠ u ∧ ¬ D z u ∧ (u, z) ∉ S) ×ˢ
        (Finset.univ.filter fun x : V => (u, x) ∈ S)).filter fun p => D p.1 p.2).card) ≤
      (∑ u : V, (S.filter fun e => e.1 = u).card * (T.filter fun p => p.1 = u).card) +
      (∑ v : V, (S.filter fun e => e.2 = v).card * (T.filter fun p => p.2 = v).card) at hfwd
    omega
  rcases max_cases
      ((∑ u : V, (S.filter fun e => e.1 = u).card ^ 2) +
        (∑ u : V, (((Finset.univ.filter fun z : V => z ≠ u ∧ ¬ D z u ∧ (u, z) ∉ S) ×ˢ
          (Finset.univ.filter fun x : V => (u, x) ∈ S)).filter fun p => D p.1 p.2).card))
      ((∑ v : V, (S.filter fun e => e.2 = v).card ^ 2) +
        (∑ v : V, (((Finset.univ.filter fun x : V => (x, v) ∈ S) ×ˢ
          (Finset.univ.filter fun z : V => z ≠ v ∧ ¬ D v z ∧ (z, v) ∉ S)).filter fun p => D p.1 p.2).card))
      with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]; exact hfwd'
  · rw [hmax]; exact hbwd'

/-- **Theorem 7.7(d)(i) (Weighted Conjecture E for Balanced Oriented Split Graphs with Balanced Tournament Core):**
    If `(D, w)` (`w > 0`) is a `w`-balanced oriented split graph (`V = X ⊔ Y`, `X` independent,
    `D[Y]` a tournament) whose tournament core `(D[Y], w|_Y)` is itself `w`-balanced
    (e.g. any Eulerian split graph with regular tournament core, including unsaturated ones),
    then `wᵀ A(D) w ≤ wᵀ N₂(D) w`. -/
theorem weighted_conjE_of_balanced_split {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hbal : ∀ v : V, (∑ y ∈ outN D v, w y) = ∑ x ∈ inN D v, w x)
    (Y : Finset V)
    (hX_indep : ∀ x1 ∉ Y, ∀ x2 ∉ Y, ¬ D x1 x2)
    (hY_tourn : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 → D y1 y2 ∨ D y2 y1)
    (hY_bal : ∀ y ∈ Y, (∑ z ∈ outN D y ∩ Y, w z) = ∑ z ∈ inN D y ∩ Y, w z) :
    (∑ e ∈ arcPairs D, w e.1 * w e.2) ≤ ∑ p ∈ n2Pairs D, w p.1 * w p.2 := by
  classical
  let X : Finset V := Finset.univ \ Y
  -- Step 1: Balanced tournament core `D[Y]` has zero free arcs, so `N_T^{++}(y) = N_T^-(y)` for all `y ∈ Y`.
  have hY_noFree : ∀ y1 ∈ Y, ∀ y2 ∈ Y, D y1 y2 → ∃ z ∈ Y, D y2 z ∧ D z y1 := by
    intro y1 hy1 y2 hy2 h12
    by_contra hno
    push Not at hno
    have hsub_out : insert y2 (outN D y2 ∩ Y) ⊆ outN D y1 ∩ Y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨mem_outN.mpr h12, hy2⟩
      · obtain ⟨hz_out, hzY⟩ := Finset.mem_inter.mp hz'
        have h2z : D y2 z := mem_outN.mp hz_out
        have hne : y1 ≠ z := fun h => hD.2 y1 y2 h12 (h ▸ h2z)
        rcases hY_tourn y1 hy1 z hzY hne with h1z | hz1
        · exact Finset.mem_inter.mpr ⟨mem_outN.mpr h1z, hzY⟩
        · exact absurd hz1 (hno z hzY h2z)
    have hsub_in : insert y1 (inN D y1 ∩ Y) ⊆ inN D y2 ∩ Y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨mem_inN.mpr h12, hy1⟩
      · obtain ⟨hz_in, hzY⟩ := Finset.mem_inter.mp hz'
        have hz1 : D z y1 := mem_inN.mp hz_in
        have hne : y2 ≠ z := fun h => hD.2 y1 y2 h12 (h ▸ hz1)
        rcases hY_tourn y2 hy2 z hzY hne with h2z | hz2
        · exact absurd hz1 (hno z hzY h2z)
        · exact Finset.mem_inter.mpr ⟨mem_inN.mpr hz2, hzY⟩
    have hy2_not : y2 ∉ outN D y2 ∩ Y := fun h => hD.1 y2 (mem_outN.mp (Finset.mem_inter.mp h).1)
    have hy1_not : y1 ∉ inN D y1 ∩ Y := fun h => hD.1 y1 (mem_inN.mp (Finset.mem_inter.mp h).1)
    have hs1 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub_out fun a _ _ => (hw a).le
    have hs2 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub_in fun a _ _ => (hw a).le
    rw [Finset.sum_insert hy2_not] at hs1
    rw [Finset.sum_insert hy1_not] at hs2
    have hb1 := hY_bal y1 hy1
    have hb2 := hY_bal y2 hy2
    linarith [hw y1, hw y2]
  -- Step 2: For every `y ∈ Y`, `exactSecondN D y ∩ Y = inN D y ∩ Y`
  have hY_n2 : ∀ y ∈ Y, exactSecondN D y ∩ Y = inN D y ∩ Y := by
    intro y hy; ext z
    simp only [Finset.mem_inter, mem_exactSecondN, mem_inN]
    constructor
    · rintro ⟨⟨hzy, hnotD, _⟩, hzY⟩
      exact ⟨(hY_tourn y hy z hzY hzy.symm).resolve_left hnotD, hzY⟩
    · rintro ⟨hDzy, hzY⟩
      obtain ⟨a, haY, hDya, hDaz⟩ := hY_noFree z hzY y hy hDzy
      exact ⟨⟨fun h => hD.1 z (h ▸ hDzy), hD.2 z y hDzy, ⟨a, hDya, hDaz⟩⟩, hzY⟩
  -- Step 3: For every `x ∈ X`, `w(N_Y^{++}(x)) ≥ d_w(x)` and `w(N_Y^{--}(x)) ≥ d_w(x)`
  have hX_out_sub : ∀ x ∈ X, outN D x ⊆ Y := by
    intro x hx y hy; by_contra hyY
    exact hX_indep x (Finset.mem_sdiff.mp hx).2 y hyY (mem_outN.mp hy)
  have hX_in_sub : ∀ x ∈ X, inN D x ⊆ Y := by
    intro x hx y hy; by_contra hyY
    exact hX_indep y hyY x (Finset.mem_sdiff.mp hx).2 (mem_inN.mp hy)
  have hY_cut_bal : ∀ C : Finset V, C ⊆ Y →
      (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ (Y \ C), w z) =
      ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ (Y \ C), w z := by
    intro C hCY
    have h1 : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ (Y \ C), w z) +
        (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ C, w z) =
        ∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ Y, w z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_add, ← Finset.sum_union]
      · congr 2; ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨h1, hCY h2⟩),
               fun ⟨h1, h2⟩ => by by_cases hz : z ∈ C; exact Or.inr ⟨h1, hz⟩; exact Or.inl ⟨h1, h2, hz⟩⟩
      · rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
    have h2 : (∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ (Y \ C), w z) +
        (∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ C, w z) =
        ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ Y, w z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_add, ← Finset.sum_union]
      · congr 2; ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨h1, hCY h2⟩),
               fun ⟨h1, h2⟩ => by by_cases hz : z ∈ C; exact Or.inr ⟨h1, hz⟩; exact Or.inl ⟨h1, h2, hz⟩⟩
      · rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
    have hint : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ C, w z) = ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ C, w z := by
      have ho : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ C, w z) = ∑ c ∈ C, ∑ z ∈ C, if D c z then w c * w z else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        have : outN D c ∩ C = C.filter fun z => D c z := by ext z; simp [mem_outN, and_comm]
        rw [this, Finset.sum_filter]
      have hi : (∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ C, w z) = ∑ c ∈ C, ∑ z ∈ C, if D z c then w c * w z else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        have : inN D c ∩ C = C.filter fun z => D z c := by ext z; simp [mem_inN, and_comm]
        rw [this, Finset.sum_filter]
      rw [ho, hi, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    have htot : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ Y, w z) = ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ Y, w z :=
      Finset.sum_congr rfl fun c hc => by rw [hY_bal c (hCY hc)]
    linarith
  have hX_fwd : ∀ x ∈ X, (∑ y ∈ outN D x, w y) ≤ ∑ y ∈ exactSecondN D x ∩ Y, w y := by
    intro x hx
    let A : Finset V := outN D x
    let B : Finset V := exactSecondN D x ∩ Y
    let C : Finset V := Y \ (A ∪ B)
    have hAY : A ⊆ Y := hX_out_sub x hx
    have hBY : B ⊆ Y := Finset.inter_subset_right
    by_cases hCe : C = ∅
    · have hsub : inN D x ⊆ B := by
        intro y hy
        have hyY : y ∈ Y := hX_in_sub x hx hy
        have hy_in_AB : y ∈ A ∪ B := by
          by_contra hnot
          have : y ∈ C := Finset.mem_sdiff.mpr ⟨hyY, hnot⟩
          rw [hCe] at this; exact Finset.notMem_empty _ this
        rcases Finset.mem_union.mp hy_in_AB with hyA | hyB
        · exact absurd (mem_inN.mp hy) (hD.2 x y (mem_outN.mp hyA))
        · exact hyB
      rw [hbal x]
      exact Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub fun a _ _ => (hw a).le
    · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCe
      have hCw_pos : 0 < ∑ c ∈ C, w c := Finset.sum_pos (fun c _ => hw c) hCne
      have hC_beats_A : ∀ c ∈ C, ∀ a ∈ A, D c a := by
        intro c hc a ha
        obtain ⟨hcY, hc_notAB⟩ := Finset.mem_sdiff.mp hc
        have haY : a ∈ Y := hAY ha
        have hne : c ≠ a := fun h => hc_notAB (Finset.mem_union.mpr (Or.inl (h ▸ ha)))
        rcases hY_tourn c hcY a haY hne with hca | hac
        · exact hca
        · exfalso; apply hc_notAB; refine Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨?_, hcY⟩))
          have hxc : c ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hcY)
          have hnot_xc : ¬ D x c := fun h => hc_notAB (Finset.mem_union.mpr (Or.inl (mem_outN.mpr h)))
          exact mem_exactSecondN.mpr ⟨hxc, hnot_xc, ⟨a, mem_outN.mp ha, hac⟩⟩
      have hA_sub_out : ∀ c ∈ C, A ⊆ outN D c ∩ (Y \ C) := by
        intro c hc a ha
        refine Finset.mem_inter.mpr ⟨mem_outN.mpr (hC_beats_A c hc a ha),
          Finset.mem_sdiff.mpr ⟨hAY ha, fun haC => (Finset.mem_sdiff.mp haC).2 (Finset.mem_union.mpr (Or.inl ha))⟩⟩
      have hin_sub_B : ∀ c ∈ C, inN D c ∩ (Y \ C) ⊆ B := by
        intro c hc z hz
        obtain ⟨hz_in, hz_YC⟩ := Finset.mem_inter.mp hz
        obtain ⟨hzY, hz_notC⟩ := Finset.mem_sdiff.mp hz_YC
        have hz_AB : z ∈ A ∪ B := by
          by_contra hnot; exact hz_notC (Finset.mem_sdiff.mpr ⟨hzY, hnot⟩)
        rcases Finset.mem_union.mp hz_AB with hzA | hzB
        · exact absurd (mem_inN.mp hz_in) (hD.2 c z (hC_beats_A c hc z hzA))
        · exact hzB
      have hL : (∑ c ∈ C, w c) * (∑ a ∈ A, w a) ≤ ∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ (Y \ C), w z := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hA_sub_out c hc) fun a _ _ => (hw a).le) (hw c).le
      have hR : (∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ (Y \ C), w z) ≤ (∑ c ∈ C, w c) * (∑ b ∈ B, w b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hin_sub_B c hc) fun a _ _ => (hw a).le) (hw c).le
      have hcutC := hY_cut_bal C Finset.sdiff_subset
      exact le_of_mul_le_mul_left (by linarith) hCw_pos
  have hX_bwd : ∀ x ∈ X, (∑ y ∈ inN D x, w y) ≤
      ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y := by
    intro x hx
    let A : Finset V := inN D x
    let B : Finset V := Y.filter (fun y => x ∈ exactSecondN D y)
    let C : Finset V := Y \ (A ∪ B)
    have hAY : A ⊆ Y := hX_in_sub x hx
    by_cases hCe : C = ∅
    · have hsub : outN D x ⊆ B := by
        intro y hy
        have hyY : y ∈ Y := hX_out_sub x hx hy
        have hy_AB : y ∈ A ∪ B := by
          by_contra hnot
          have : y ∈ C := Finset.mem_sdiff.mpr ⟨hyY, hnot⟩
          rw [hCe] at this; exact Finset.notMem_empty _ this
        rcases Finset.mem_union.mp hy_AB with hyA | hyB
        · exact absurd (mem_outN.mp hy) (hD.2 y x (mem_inN.mp hyA))
        · exact hyB
      rw [← hbal x]
      exact Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub fun a _ _ => (hw a).le
    · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCe
      have hCw_pos : 0 < ∑ c ∈ C, w c := Finset.sum_pos (fun c _ => hw c) hCne
      have hA_beats_C : ∀ c ∈ C, ∀ a ∈ A, D a c := by
        intro c hc a ha
        obtain ⟨hcY, hc_notAB⟩ := Finset.mem_sdiff.mp hc
        have haY : a ∈ Y := hAY ha
        have hne : a ≠ c := fun h => hc_notAB (Finset.mem_union.mpr (Or.inl (h ▸ ha)))
        rcases hY_tourn a haY c hcY hne with hac | hca
        · exact hac
        · exfalso; apply hc_notAB; refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hcY, ?_⟩))
          have hxc : x ≠ c := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hcY)
          have hnot_cx : ¬ D c x := fun h => hc_notAB (Finset.mem_union.mpr (Or.inl (mem_inN.mpr h)))
          exact mem_exactSecondN.mpr ⟨hxc, hnot_cx, ⟨a, hca, mem_inN.mp ha⟩⟩
      have hA_sub_in : ∀ c ∈ C, A ⊆ inN D c ∩ (Y \ C) := by
        intro c hc a ha
        refine Finset.mem_inter.mpr ⟨mem_inN.mpr (hA_beats_C c hc a ha),
          Finset.mem_sdiff.mpr ⟨hAY ha, fun haC => (Finset.mem_sdiff.mp haC).2 (Finset.mem_union.mpr (Or.inl ha))⟩⟩
      have hout_sub_B : ∀ c ∈ C, outN D c ∩ (Y \ C) ⊆ B := by
        intro c hc z hz
        obtain ⟨hz_out, hz_YC⟩ := Finset.mem_inter.mp hz
        obtain ⟨hzY, hz_notC⟩ := Finset.mem_sdiff.mp hz_YC
        have hz_AB : z ∈ A ∪ B := by
          by_contra hnot; exact hz_notC (Finset.mem_sdiff.mpr ⟨hzY, hnot⟩)
        rcases Finset.mem_union.mp hz_AB with hzA | hzB
        · exact absurd (mem_outN.mp hz_out) (hD.2 z c (hA_beats_C c hc z hzA))
        · exact hzB
      have hL : (∑ c ∈ C, w c) * (∑ a ∈ A, w a) ≤ ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ (Y \ C), w z := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hA_sub_in c hc) fun a _ _ => (hw a).le) (hw c).le
      have hR : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ (Y \ C), w z) ≤ (∑ c ∈ C, w c) * (∑ b ∈ B, w b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hout_sub_B c hc) fun a _ _ => (hw a).le) (hw c).le
      have hcutC := hY_cut_bal C Finset.sdiff_subset
      exact le_of_mul_le_mul_left (by linarith) hCw_pos
  -- Step 4: Assemble `wᵀ A w` and `wᵀ N₂ w` across `X ⊔ Y`!
  have hdisj_XY : Disjoint X Y := Finset.sdiff_disjoint
  have hunion_XY : X ∪ Y = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ Y)
  have hA_eq : (∑ e ∈ arcPairs D, w e.1 * w e.2) = ∑ u : V, w u * ∑ v ∈ outN D u, w v := by
    have : (∑ e ∈ arcPairs D, w e.1 * w e.2) = ∑ u : V, ∑ v : V, if D u v then w u * w v else 0 := by
      unfold arcPairs; rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [this]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; unfold outN; rw [Finset.sum_filter]
  have hN2_eq : (∑ p ∈ n2Pairs D, w p.1 * w p.2) = ∑ u : V, w u * ∑ v ∈ exactSecondN D u, w v := by
    have : (∑ p ∈ n2Pairs D, w p.1 * w p.2) = ∑ u : V, ∑ v : V, if v ∈ exactSecondN D u then w u * w v else 0 := by
      unfold n2Pairs; rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [this]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Split `∑_{v ∈ S} w v = ∑_{v ∈ S ∩ Y} w v + ∑_{v ∈ S ∩ X} w v`
  have hsplit_V : ∀ S : Finset V, (∑ v ∈ S, w v) = (∑ v ∈ S ∩ Y, w v) + ∑ v ∈ S ∩ X, w v := by
    intro S
    rw [← Finset.sum_union (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_XY.symm))]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, X, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hv : v ∈ Y <;> simp [hv]
  -- Double count `Y → X` arcs and `Y →→ X` pairs
  have hYX_arcs : (∑ y ∈ Y, w y * ∑ x ∈ outN D y ∩ X, w x) = ∑ x ∈ X, w x * ∑ y ∈ inN D x, w y := by
    have hL : (∑ y ∈ Y, w y * ∑ x ∈ outN D y ∩ X, w x) = ∑ y ∈ Y, ∑ x ∈ X, if D y x then w y * w x else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      have : outN D y ∩ X = X.filter fun x => D y x := by ext x; simp [mem_outN, and_comm]
      rw [this, Finset.sum_filter]
    have hR : (∑ x ∈ X, w x * ∑ y ∈ inN D x, w y) = ∑ x ∈ X, ∑ y ∈ Y, if D y x then w x * w y else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      have : inN D x = Y.filter fun y => D y x := by
        ext y; simp only [mem_inN, Finset.mem_filter]
        exact ⟨fun h => ⟨hX_in_sub x hx (mem_inN.mpr h), h⟩, fun h => h.2⟩
      rw [this, Finset.sum_filter]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hYX_n2 : (∑ y ∈ Y, w y * ∑ x ∈ exactSecondN D y ∩ X, w x) =
      ∑ x ∈ X, w x * ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y := by
    have hL : (∑ y ∈ Y, w y * ∑ x ∈ exactSecondN D y ∩ X, w x) =
        ∑ y ∈ Y, ∑ x ∈ X, if x ∈ exactSecondN D y then w y * w x else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      have : exactSecondN D y ∩ X = X.filter fun x => x ∈ exactSecondN D y := by ext x; simp [and_comm]
      rw [this, Finset.sum_filter]
    have hR : (∑ x ∈ X, w x * ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y) =
        ∑ x ∈ X, ∑ y ∈ Y, if x ∈ exactSecondN D y then w x * w y else 0 := by
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum, Finset.sum_filter]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  -- Expand both totals over `X ⊔ Y`
  rw [hA_eq, hN2_eq, ← hunion_XY, Finset.sum_union hdisj_XY, Finset.sum_union hdisj_XY]
  have hAY_split : (∑ y ∈ Y, w y * ∑ v ∈ outN D y, w v) =
      (∑ y ∈ Y, w y * ∑ v ∈ outN D y ∩ Y, w v) + ∑ y ∈ Y, w y * ∑ x ∈ outN D y ∩ X, w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by rw [← mul_add, ← hsplit_V]
  have hN2Y_split : (∑ y ∈ Y, w y * ∑ v ∈ exactSecondN D y, w v) =
      (∑ y ∈ Y, w y * ∑ v ∈ outN D y ∩ Y, w v) + ∑ y ∈ Y, w y * ∑ x ∈ exactSecondN D y ∩ X, w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => by
      rw [← mul_add, hY_bal y hy, ← hY_n2 y hy, ← hsplit_V]
  have hN2X_ge : (∑ x ∈ X, w x * ∑ y ∈ exactSecondN D x ∩ Y, w y) ≤
      ∑ x ∈ X, w x * ∑ v ∈ exactSecondN D x, w v :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (f := w) Finset.inter_subset_left fun a _ _ => (hw a).le) (hw x).le
  have hfwd_sum : (∑ x ∈ X, w x * ∑ y ∈ outN D x, w y) ≤ ∑ x ∈ X, w x * ∑ y ∈ exactSecondN D x ∩ Y, w y :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hX_fwd x hx) (hw x).le
  have hbwd_sum : (∑ x ∈ X, w x * ∑ y ∈ inN D x, w y) ≤
      ∑ x ∈ X, w x * ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hX_bwd x hx) (hw x).le
  rw [hAY_split, hN2Y_split, hYX_arcs, hYX_n2]
  linarith

/-- Number of transitive triangles `tt(D) = |{(u, x, y) | u → x, x → y, u → y}|`. -/
def transTriCount {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ :=
  (Finset.univ.filter fun t : V × V × V => D t.1 t.2.1 ∧ D t.2.1 t.2.2 ∧ D t.1 t.2.2).card

/-- **Theorem 7.7(d)(ii) (3-Line `tt(D)` Degree-Weighted Conjecture E Bound):**
    For every Eulerian oriented graph `D`,
    `∑_u d_D(u)² ≤ ∑_u d_D(u) * |N₂(u)| + tt(D)`. -/
theorem eulerian_deg_n2_ge_sq_sub_tt {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card) :
    (∑ u : V, (outN D u).card ^ 2) ≤
      (∑ u : V, (outN D u).card * (exactSecondN D u).card) + transTriCount D := by
  classical
  have hpt : ∀ u : V,
      (∑ x ∈ outN D u, (outN D x).card) ≤
        (outN D u).card * (exactSecondN D u).card +
        ∑ x ∈ outN D u, (outN D x ∩ outN D u).card := by
    intro u
    have hx_le : ∀ x ∈ outN D u,
        (outN D x).card ≤ (exactSecondN D u).card + (outN D x ∩ outN D u).card := by
      intro x hx
      have hDux : D u x := mem_outN.mp hx
      have hsub : outN D x \ outN D u ⊆ exactSecondN D u := by
        intro y hy
        obtain ⟨hy_out, hy_not⟩ := Finset.mem_sdiff.mp hy
        have hDxy : D x y := mem_outN.mp hy_out
        have hyu : y ≠ u := fun h => hD.2 u x hDux (h ▸ hDxy)
        exact mem_exactSecondN.mpr ⟨hyu, fun h => hy_not (mem_outN.mpr h), ⟨x, hDux, hDxy⟩⟩
      have hsp := Finset.card_sdiff_add_card_inter (outN D x) (outN D u)
      have hle := Finset.card_le_card hsub
      omega
    calc ∑ x ∈ outN D u, (outN D x).card
        ≤ ∑ x ∈ outN D u, ((exactSecondN D u).card + (outN D x ∩ outN D u).card) := Finset.sum_le_sum hx_le
      _ = (outN D u).card * (exactSecondN D u).card + ∑ x ∈ outN D u, (outN D x ∩ outN D u).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpt u
  rw [Finset.sum_add_distrib] at hsum
  have hL : (∑ u : V, ∑ x ∈ outN D u, (outN D x).card) = ∑ x : V, (outN D x).card ^ 2 := by
    have h1 : (∑ u : V, ∑ x ∈ outN D u, (outN D x).card) =
        ∑ u : V, ∑ x : V, if D u x then (outN D x).card else 0 :=
      Finset.sum_congr rfl fun u _ => by unfold outN; rw [Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have : (Finset.univ.filter fun u : V => D u x) = inN D x := rfl
    rw [this, ← heul x, sq]
  have htt : (∑ u : V, ∑ x ∈ outN D u, (outN D x ∩ outN D u).card) = transTriCount D := by
    unfold transTriCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    have h1 : (∑ x ∈ outN D u, (outN D x ∩ outN D u).card) =
        ∑ x : V, if D u x then (outN D x ∩ outN D u).card else 0 := by
      unfold outN; rw [Finset.sum_filter]
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hDux : D u x
    · rw [ite_eq_left hDux]
      have hset : outN D x ∩ outN D u = Finset.univ.filter fun y => D u x ∧ D x y ∧ D u y := by
        ext y; simp [mem_outN, hDux]
      rw [hset, Finset.card_filter]
    · rw [ite_eq_right hDux]
      exact (Finset.sum_eq_zero fun y _ => by simp [hDux]).symm
  rw [hL, htt] at hsum
  exact hsum

/-- Diregular corollary of Theorem 7.7(d)(ii): `r * |A(D)| ≤ r * |N₂(D)| + tt(D)` for every
    `r`-diregular oriented graph `D` (closing Conjecture E in 3 lines when `tt(D) = 0`). -/
theorem diregular_n2_ge_arcs_sub_tt {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D) (r : ℕ)
    (hout : ∀ v : V, (outN D v).card = r) (hin : ∀ v : V, (inN D v).card = r) :
    r * (arcPairs D).card ≤ r * (n2Pairs D).card + transTriCount D := by
  have heul : ∀ v : V, (outN D v).card = (inN D v).card := fun v => by rw [hout v, hin v]
  have h := eulerian_deg_n2_ge_sq_sub_tt D hD heul
  have hA : (arcPairs D).card = ∑ u : V, (outN D u).card := by
    unfold arcPairs; rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by unfold outN; rw [Finset.card_filter]
  have hN2 : (n2Pairs D).card = ∑ u : V, (exactSecondN D u).card := by
    unfold n2Pairs; rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by
      dsimp only; rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hL : (∑ u : V, (outN D u).card ^ 2) = r * (arcPairs D).card := by
    rw [hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [hout u, sq]
  have hR : (∑ u : V, (outN D u).card * (exactSecondN D u).card) = r * (n2Pairs D).card := by
    rw [hN2, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [hout u]
  rw [hL, hR] at h
  exact h

/-- **Pointwise Balanced-Tournament-Core `N₂` Domination (No Balance Needed on `x`!):**
    For ANY oriented graph `D`, positive weights `w`, subset `Y` whose induced subgraph `D[Y]` is
    a `w`-balanced tournament, and ANY outside vertex `x ∉ Y`,
    `min(w(N⁺(x) ∩ Y), w(N⁻(x) ∩ Y))` is bounded above by BOTH `w(N₂(x) ∩ Y)` and
    `w({y ∈ Y | x ∈ N₂(y)})`. -/
theorem balanced_tournament_core_pointwise_n2 {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (Y : Finset V)
    (hY_tourn : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → D a b ∨ D b a)
    (hY_bal : ∀ y ∈ Y, (∑ z ∈ outN D y ∩ Y, w z) = ∑ z ∈ inN D y ∩ Y, w z)
    (x : V) (hx : x ∉ Y) :
    min (∑ y ∈ outN D x ∩ Y, w y) (∑ y ∈ inN D x ∩ Y, w y) ≤ ∑ y ∈ exactSecondN D x ∩ Y, w y ∧
    min (∑ y ∈ outN D x ∩ Y, w y) (∑ y ∈ inN D x ∩ Y, w y) ≤
      ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y := by
  classical
  have hY_cut_bal : ∀ C ⊆ Y,
      (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ (Y \ C), w z) =
        ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ (Y \ C), w z := by
    intro C hCY
    have hsplit_out : ∀ c ∈ C,
        (∑ z ∈ outN D c ∩ Y, w z) =
          (∑ z ∈ outN D c ∩ C, w z) + ∑ z ∈ outN D c ∩ (Y \ C), w z := by
      intro c _
      have hdisj : Disjoint (outN D c ∩ C) (outN D c ∩ (Y \ C)) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)
      rw [← Finset.sum_union hdisj]
      congr 1; ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨h1, h2⟩; by_cases hz : z ∈ C
        · exact Or.inl ⟨h1, hz⟩
        · exact Or.inr ⟨h1, h2, hz⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
        · exact ⟨h1, hCY h2⟩
        · exact ⟨h1, h2⟩
    have hsplit_in : ∀ c ∈ C,
        (∑ z ∈ inN D c ∩ Y, w z) =
          (∑ z ∈ inN D c ∩ C, w z) + ∑ z ∈ inN D c ∩ (Y \ C), w z := by
      intro c _
      have hdisj : Disjoint (inN D c ∩ C) (inN D c ∩ (Y \ C)) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)
      rw [← Finset.sum_union hdisj]
      congr 1; ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨h1, h2⟩; by_cases hz : z ∈ C
        · exact Or.inl ⟨h1, hz⟩
        · exact Or.inr ⟨h1, h2, hz⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
        · exact ⟨h1, hCY h2⟩
        · exact ⟨h1, h2⟩
    have htot : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ Y, w z) =
        ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ Y, w z :=
      Finset.sum_congr rfl fun c hc => by rw [hY_bal c (hCY hc)]
    have hintern : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ C, w z) =
        ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ C, w z := by
      have ho : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ C, w z) =
          ∑ c ∈ C, ∑ z ∈ C, if D c z then w c * w z else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        have : outN D c ∩ C = C.filter fun z => D c z := by ext z; simp [mem_outN, and_comm]
        rw [this, Finset.sum_filter]
      have hi : (∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ C, w z) =
          ∑ c ∈ C, ∑ z ∈ C, if D z c then w c * w z else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        have : inN D c ∩ C = C.filter fun z => D z c := by ext z; simp [mem_inN, and_comm]
        rw [this, Finset.sum_filter]
      rw [ho, hi, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    have hL : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ Y, w z) =
        (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ C, w z) +
          ∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ (Y \ C), w z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c hc => by rw [hsplit_out c hc, mul_add]
    have hR : (∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ Y, w z) =
        (∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ C, w z) +
          ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ (Y \ C), w z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c hc => by rw [hsplit_in c hc, mul_add]
    linarith
  constructor
  · let A : Finset V := outN D x ∩ Y
    let B : Finset V := exactSecondN D x ∩ Y
    let C : Finset V := Y \ (A ∪ B)
    have hAY : A ⊆ Y := Finset.inter_subset_right
    by_cases hCe : C = ∅
    · have hsub : inN D x ∩ Y ⊆ B := by
        intro y hy
        obtain ⟨hy_in, hyY⟩ := Finset.mem_inter.mp hy
        have hy_AB : y ∈ A ∪ B := by
          by_contra hnot
          have : y ∈ C := Finset.mem_sdiff.mpr ⟨hyY, hnot⟩
          rw [hCe] at this; exact Finset.notMem_empty _ this
        rcases Finset.mem_union.mp hy_AB with hyA | hyB
        · exact absurd (mem_outN.mp (Finset.mem_inter.mp hyA).1) (hD.2 y x (mem_inN.mp hy_in))
        · exact hyB
      exact le_trans (min_le_right _ _)
        (Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub fun a _ _ => (hw a).le)
    · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCe
      have hCw_pos : 0 < ∑ c ∈ C, w c := Finset.sum_pos (fun c _ => hw c) hCne
      have hC_beats_A : ∀ c ∈ C, ∀ a ∈ A, D c a := by
        intro c hc a ha
        obtain ⟨hcY, hc_notAB⟩ := Finset.mem_sdiff.mp hc
        have haY : a ∈ Y := hAY ha
        have hne : c ≠ a := fun h => hc_notAB (Finset.mem_union.mpr (Or.inl (h ▸ ha)))
        rcases hY_tourn c hcY a haY hne with hca | hac
        · exact hca
        · exfalso; apply hc_notAB; refine Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨?_, hcY⟩))
          have hxc : c ≠ x := fun h => hx (h ▸ hcY)
          have hnot_xc : ¬ D x c := fun h => hc_notAB (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hcY⟩)))
          exact mem_exactSecondN.mpr ⟨hxc, hnot_xc, ⟨a, mem_outN.mp (Finset.mem_inter.mp ha).1, hac⟩⟩
      have hA_sub_out : ∀ c ∈ C, A ⊆ outN D c ∩ (Y \ C) := by
        intro c hc a ha
        refine Finset.mem_inter.mpr ⟨mem_outN.mpr (hC_beats_A c hc a ha),
          Finset.mem_sdiff.mpr ⟨hAY ha, fun haC => (Finset.mem_sdiff.mp haC).2 (Finset.mem_union.mpr (Or.inl ha))⟩⟩
      have hin_sub_B : ∀ c ∈ C, inN D c ∩ (Y \ C) ⊆ B := by
        intro c hc z hz
        obtain ⟨hz_in, hz_YC⟩ := Finset.mem_inter.mp hz
        obtain ⟨hzY, hz_notC⟩ := Finset.mem_sdiff.mp hz_YC
        have hz_AB : z ∈ A ∪ B := by
          by_contra hnot; exact hz_notC (Finset.mem_sdiff.mpr ⟨hzY, hnot⟩)
        rcases Finset.mem_union.mp hz_AB with hzA | hzB
        · exact absurd (mem_inN.mp hz_in) (hD.2 c z (hC_beats_A c hc z hzA))
        · exact hzB
      have hL : (∑ c ∈ C, w c) * (∑ a ∈ A, w a) ≤ ∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ (Y \ C), w z := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hA_sub_out c hc) fun a _ _ => (hw a).le) (hw c).le
      have hR : (∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ (Y \ C), w z) ≤ (∑ c ∈ C, w c) * (∑ b ∈ B, w b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hin_sub_B c hc) fun a _ _ => (hw a).le) (hw c).le
      have hcutC := hY_cut_bal C Finset.sdiff_subset
      exact le_trans (min_le_left _ _) (le_of_mul_le_mul_left (by linarith) hCw_pos)
  · let A : Finset V := inN D x ∩ Y
    let B : Finset V := Y.filter (fun y => x ∈ exactSecondN D y)
    let C : Finset V := Y \ (A ∪ B)
    have hAY : A ⊆ Y := Finset.inter_subset_right
    by_cases hCe : C = ∅
    · have hsub : outN D x ∩ Y ⊆ B := by
        intro y hy
        obtain ⟨hy_out, hyY⟩ := Finset.mem_inter.mp hy
        have hy_AB : y ∈ A ∪ B := by
          by_contra hnot
          have : y ∈ C := Finset.mem_sdiff.mpr ⟨hyY, hnot⟩
          rw [hCe] at this; exact Finset.notMem_empty _ this
        rcases Finset.mem_union.mp hy_AB with hyA | hyB
        · exact absurd (mem_outN.mp hy_out) (hD.2 y x (mem_inN.mp (Finset.mem_inter.mp hyA).1))
        · exact hyB
      exact le_trans (min_le_left _ _)
        (Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub fun a _ _ => (hw a).le)
    · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCe
      have hCw_pos : 0 < ∑ c ∈ C, w c := Finset.sum_pos (fun c _ => hw c) hCne
      have hA_beats_C : ∀ c ∈ C, ∀ a ∈ A, D a c := by
        intro c hc a ha
        obtain ⟨hcY, hc_notAB⟩ := Finset.mem_sdiff.mp hc
        have haY : a ∈ Y := hAY ha
        have hne : a ≠ c := fun h => hc_notAB (Finset.mem_union.mpr (Or.inl (h ▸ ha)))
        rcases hY_tourn a haY c hcY hne with hac | hca
        · exact hac
        · exfalso; apply hc_notAB; refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hcY, ?_⟩))
          have hxc : x ≠ c := fun h => hx (h ▸ hcY)
          have hnot_cx : ¬ D c x := fun h => hc_notAB (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨mem_inN.mpr h, hcY⟩)))
          exact mem_exactSecondN.mpr ⟨hxc, hnot_cx, ⟨a, hca, mem_inN.mp (Finset.mem_inter.mp ha).1⟩⟩
      have hA_sub_in : ∀ c ∈ C, A ⊆ inN D c ∩ (Y \ C) := by
        intro c hc a ha
        refine Finset.mem_inter.mpr ⟨mem_inN.mpr (hA_beats_C c hc a ha),
          Finset.mem_sdiff.mpr ⟨hAY ha, fun haC => (Finset.mem_sdiff.mp haC).2 (Finset.mem_union.mpr (Or.inl ha))⟩⟩
      have hout_sub_B : ∀ c ∈ C, outN D c ∩ (Y \ C) ⊆ B := by
        intro c hc z hz
        obtain ⟨hz_out, hz_YC⟩ := Finset.mem_inter.mp hz
        obtain ⟨hzY, hz_notC⟩ := Finset.mem_sdiff.mp hz_YC
        have hz_AB : z ∈ A ∪ B := by
          by_contra hnot; exact hz_notC (Finset.mem_sdiff.mpr ⟨hzY, hnot⟩)
        rcases Finset.mem_union.mp hz_AB with hzA | hzB
        · exact absurd (mem_outN.mp hz_out) (hD.2 z c (hA_beats_C c hc z hzA))
        · exact hzB
      have hL : (∑ c ∈ C, w c) * (∑ a ∈ A, w a) ≤ ∑ c ∈ C, w c * ∑ z ∈ inN D c ∩ (Y \ C), w z := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hA_sub_in c hc) fun a _ _ => (hw a).le) (hw c).le
      have hR : (∑ c ∈ C, w c * ∑ z ∈ outN D c ∩ (Y \ C), w z) ≤ (∑ c ∈ C, w c) * (∑ b ∈ B, w b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hout_sub_B c hc) fun a _ _ => (hw a).le) (hw c).le
      have hcutC := hY_cut_bal C Finset.sdiff_subset
      exact le_trans (min_le_right _ _) (le_of_mul_le_mul_left (by linarith) hCw_pos)

/-- **Balanced Tournament Core Peel Theorem (Generalizes `weighted_conjE_of_balanced_split` to Arbitrary Joins!):**
    Let `(D, w)` (`w > 0`) be any `w`-balanced oriented graph, and let `Y ⊆ V` be any subset such
    that `D[Y]` is a `w`-balanced tournament and `D[V \ Y]` is `w`-balanced (equivalently, every
    `x ∉ Y` has `w(N⁺(x) ∩ Y) = w(N⁻(x) ∩ Y)`).  Writing `X := V \ Y` and `DX := D[X]`,
    peeling `Y` NEVER increases the weighted Conjecture E surplus:
    `wᵀ(N₂(DX) - A(DX))w ≤ wᵀ(N₂(D) - A(D))w`. -/
theorem weighted_conjE_balanced_tournament_core_peel {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (Y : Finset V)
    (hY_tourn : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → D a b ∨ D b a)
    (hY_bal : ∀ y ∈ Y, (∑ z ∈ outN D y ∩ Y, w z) = ∑ z ∈ inN D y ∩ Y, w z)
    (hX_bal_Y : ∀ x ∉ Y, (∑ y ∈ outN D x ∩ Y, w y) = ∑ y ∈ inN D x ∩ Y, w y) :
    let X : Finset V := Finset.univ \ Y
    let DX : {x : V // x ∈ X} → {x : V // x ∈ X} → Prop := fun a b => D a.1 b.1
    let wX : {x : V // x ∈ X} → ℝ := fun a => w a.1
    (∑ p ∈ n2Pairs DX, wX p.1 * wX p.2) - (∑ e ∈ arcPairs DX, wX e.1 * wX e.2) ≤
      (∑ p ∈ n2Pairs D, w p.1 * w p.2) - (∑ e ∈ arcPairs D, w e.1 * w e.2) := by
  classical
  dsimp only
  let X : Finset V := Finset.univ \ Y
  let DX : {x : V // x ∈ X} → {x : V // x ∈ X} → Prop := fun a b => D a.1 b.1
  let wX : {x : V // x ∈ X} → ℝ := fun a => w a.1
  -- Step 1: Every arc inside `Y` lies in a directed 3-cycle in `D[Y]`, so `inN D y ∩ Y ⊆ exactSecondN D y ∩ Y`.
  have hY_n2 : ∀ y ∈ Y, inN D y ∩ Y ⊆ exactSecondN D y ∩ Y := by
    intro y hy z hz
    obtain ⟨hz_in, hzY⟩ := Finset.mem_inter.mp hz
    have hDzy : D z y := mem_inN.mp hz_in
    have hzy : z ≠ y := fun h => hD.1 y (h ▸ hDzy)
    refine Finset.mem_inter.mpr ⟨mem_exactSecondN.mpr ⟨hzy, hD.2 z y hDzy, ?_⟩, hzY⟩
    by_contra hno
    push Not at hno
    have hout_sub : outN D y ∩ Y ⊆ outN D z ∩ Y := by
      intro u hu
      obtain ⟨hu_out, huY⟩ := Finset.mem_inter.mp hu
      have hDyu : D y u := mem_outN.mp hu_out
      have huz : u ≠ z := fun h => hD.2 z y hDzy (h ▸ hDyu)
      rcases hY_tourn z hzY u huY huz.symm with hzu | huz'
      · exact Finset.mem_inter.mpr ⟨mem_outN.mpr hzu, huY⟩
      · exact absurd huz' (hno u hDyu)
    have hnot_in : y ∉ outN D y ∩ Y := fun h => hD.1 y (mem_outN.mp (Finset.mem_inter.mp h).1)
    have hy_in_z : y ∈ outN D z ∩ Y := Finset.mem_inter.mpr ⟨mem_outN.mpr hDzy, hy⟩
    have hstrict_out : (∑ u ∈ outN D y ∩ Y, w u) < ∑ u ∈ outN D z ∩ Y, w u := by
      have hsub : insert y (outN D y ∩ Y) ⊆ outN D z ∩ Y := Finset.insert_subset_iff.mpr ⟨hy_in_z, hout_sub⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub fun a _ _ => (hw a).le
      rw [Finset.sum_insert hnot_in] at hle; linarith [hw y]
    have hdisj_y : Disjoint (outN D y ∩ Y) (inN D y ∩ Y) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 =>
        hD.2 y u (mem_outN.mp (Finset.mem_inter.mp hu1).1) (mem_inN.mp (Finset.mem_inter.mp hu2).1)
    have hdisj_z : Disjoint (outN D z ∩ Y) (inN D z ∩ Y) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 =>
        hD.2 z u (mem_outN.mp (Finset.mem_inter.mp hu1).1) (mem_inN.mp (Finset.mem_inter.mp hu2).1)
    have hsum_y : (∑ u ∈ outN D y ∩ Y, w u) + (∑ u ∈ inN D y ∩ Y, w u) = (∑ u ∈ Y, w u) - w y := by
      rw [← Finset.sum_union hdisj_y]
      have heq : (outN D y ∩ Y) ∪ (inN D y ∩ Y) = Y.erase y := by
        ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, mem_outN, mem_inN]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨fun he => hD.1 y (he ▸ h1), h2⟩
          · exact ⟨fun he => hD.1 y (he ▸ h1), h2⟩
        · intro ⟨hne, huY⟩
          rcases hY_tourn y hy u huY hne.symm with h1 | h2
          · exact Or.inl ⟨h1, huY⟩
          · exact Or.inr ⟨h2, huY⟩
      rw [heq]; have := Finset.add_sum_erase Y w hy; linarith
    have hsum_z : (∑ u ∈ outN D z ∩ Y, w u) + (∑ u ∈ inN D z ∩ Y, w u) = (∑ u ∈ Y, w u) - w z := by
      rw [← Finset.sum_union hdisj_z]
      have heq : (outN D z ∩ Y) ∪ (inN D z ∩ Y) = Y.erase z := by
        ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, mem_outN, mem_inN]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨fun he => hD.1 z (he ▸ h1), h2⟩
          · exact ⟨fun he => hD.1 z (he ▸ h1), h2⟩
        · intro ⟨hne, huY⟩
          rcases hY_tourn z hzY u huY hne.symm with h1 | h2
          · exact Or.inl ⟨h1, huY⟩
          · exact Or.inr ⟨h2, huY⟩
      rw [heq]; have := Finset.add_sum_erase Y w hzY; linarith
    have h2y : 2 * (∑ u ∈ outN D y ∩ Y, w u) = (∑ u ∈ Y, w u) - w y := by linarith [hY_bal y hy]
    have h2z : 2 * (∑ u ∈ outN D z ∩ Y, w u) = (∑ u ∈ Y, w u) - w z := by linarith [hY_bal z hzY]
    have hsub2 : insert y (outN D y ∩ Y) ⊆ outN D z ∩ Y := Finset.insert_subset_iff.mpr ⟨hy_in_z, hout_sub⟩
    have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub2 fun a _ _ => (hw a).le
    rw [Finset.sum_insert hnot_in] at hle2
    linarith [hw y, hw z]
  -- Step 2: Pointwise cross-block inequalities for every `x ∈ X`.
  have hX_fwd : ∀ x ∈ X, (∑ y ∈ outN D x ∩ Y, w y) ≤ ∑ y ∈ exactSecondN D x ∩ Y, w y := by
    intro x hx
    have hxY : x ∉ Y := (Finset.mem_sdiff.mp hx).2
    have h := (balanced_tournament_core_pointwise_n2 D hD w hw Y hY_tourn hY_bal x hxY).1
    rw [hX_bal_Y x hxY, min_self] at h
    exact (hX_bal_Y x hxY).trans_le h
  have hX_bwd : ∀ x ∈ X, (∑ y ∈ inN D x ∩ Y, w y) ≤
      ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y := by
    intro x hx
    have hxY : x ∉ Y := (Finset.mem_sdiff.mp hx).2
    have h := (balanced_tournament_core_pointwise_n2 D hD w hw Y hY_tourn hY_bal x hxY).2
    rw [hX_bal_Y x hxY, min_self] at h
    exact h
  -- Step 3: Split `D` sums across `X ⊔ Y` and match the `X × X` block to `DX`!
  have hdisj_XY : Disjoint X Y := Finset.sdiff_disjoint
  have hunion_XY : X ∪ Y = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ Y)
  have hA_eq : (∑ e ∈ arcPairs D, w e.1 * w e.2) = ∑ u : V, w u * ∑ v ∈ outN D u, w v := by
    have : (∑ e ∈ arcPairs D, w e.1 * w e.2) = ∑ u : V, ∑ v : V, if D u v then w u * w v else 0 := by
      unfold arcPairs; rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [this]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; unfold outN; rw [Finset.sum_filter]
  have hN2_eq : (∑ p ∈ n2Pairs D, w p.1 * w p.2) = ∑ u : V, w u * ∑ v ∈ exactSecondN D u, w v := by
    have : (∑ p ∈ n2Pairs D, w p.1 * w p.2) = ∑ u : V, ∑ v : V, if v ∈ exactSecondN D u then w u * w v else 0 := by
      unfold n2Pairs; rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [this]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsplit_V : ∀ S : Finset V, (∑ v ∈ S, w v) = (∑ v ∈ S ∩ Y, w v) + ∑ v ∈ S ∩ X, w v := by
    intro S
    rw [← Finset.sum_union (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_XY.symm))]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, X, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hv : v ∈ Y <;> simp [hv]
  have hAX_eq : (∑ e ∈ arcPairs DX, wX e.1 * wX e.2) = ∑ x ∈ X, w x * ∑ z ∈ outN D x ∩ X, w z := by
    have h1 : (∑ e ∈ arcPairs DX, wX e.1 * wX e.2) =
        ∑ a : {x : V // x ∈ X}, ∑ b : {x : V // x ∈ X}, if D a.1 b.1 then w a.1 * w b.1 else 0 := by
      unfold arcPairs; rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [h1, Finset.univ_eq_attach]
    rw [Finset.sum_attach (s := X) (f := fun x => ∑ b ∈ X.attach, if D x b.1 then w x * w b.1 else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_attach (s := X) (f := fun z => if D x z then w x * w z else 0), Finset.mul_sum]
    have : outN D x ∩ X = X.filter fun z => D x z := by ext z; simp [mem_outN, and_comm]
    rw [this, Finset.sum_filter]
  have hN2X_le : (∑ p ∈ n2Pairs DX, wX p.1 * wX p.2) ≤ ∑ x ∈ X, w x * ∑ z ∈ exactSecondN D x ∩ X, w z := by
    have h1 : (∑ p ∈ n2Pairs DX, wX p.1 * wX p.2) =
        ∑ a : {x : V // x ∈ X}, ∑ b : {x : V // x ∈ X}, if b ∈ exactSecondN DX a then w a.1 * w b.1 else 0 := by
      unfold n2Pairs; rw [Finset.sum_filter, Fintype.sum_prod_type]
    have h2 : (∑ a : {x : V // x ∈ X}, ∑ b : {x : V // x ∈ X}, if b ∈ exactSecondN DX a then w a.1 * w b.1 else 0) ≤
        ∑ a : {x : V // x ∈ X}, ∑ b : {x : V // x ∈ X}, if b.1 ∈ exactSecondN D a.1 then w a.1 * w b.1 else 0 := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases hmem : b ∈ exactSecondN DX a
      · have hmemD : b.1 ∈ exactSecondN D a.1 := by
          obtain ⟨hne, hnotD, ⟨z, haz, hzb⟩⟩ := mem_exactSecondN.mp hmem
          exact mem_exactSecondN.mpr ⟨fun h => hne (Subtype.ext h), hnotD, ⟨z.1, haz, hzb⟩⟩
        simp [hmem, hmemD]
      · simp only [hmem, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (hw a.1).le (hw b.1).le
        · exact le_rfl
    have h3 : (∑ a : {x : V // x ∈ X}, ∑ b : {x : V // x ∈ X}, if b.1 ∈ exactSecondN D a.1 then w a.1 * w b.1 else 0) =
        ∑ x ∈ X, w x * ∑ z ∈ exactSecondN D x ∩ X, w z := by
      rw [Finset.univ_eq_attach]
      rw [Finset.sum_attach (s := X) (f := fun x => ∑ b ∈ X.attach, if b.1 ∈ exactSecondN D x then w x * w b.1 else 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_attach (s := X) (f := fun z => if z ∈ exactSecondN D x then w x * w z else 0), Finset.mul_sum]
      have : exactSecondN D x ∩ X = X.filter fun z => z ∈ exactSecondN D x := by ext z; simp [and_comm]
      rw [this, Finset.sum_filter]
    linarith
  have hYX_arcs : (∑ y ∈ Y, w y * ∑ x ∈ outN D y ∩ X, w x) = ∑ x ∈ X, w x * ∑ y ∈ inN D x ∩ Y, w y := by
    have hL : (∑ y ∈ Y, w y * ∑ x ∈ outN D y ∩ X, w x) = ∑ y ∈ Y, ∑ x ∈ X, if D y x then w y * w x else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      have : outN D y ∩ X = X.filter fun x => D y x := by ext x; simp [mem_outN, and_comm]
      rw [this, Finset.sum_filter]
    have hR : (∑ x ∈ X, w x * ∑ y ∈ inN D x ∩ Y, w y) = ∑ x ∈ X, ∑ y ∈ Y, if D y x then w x * w y else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      have : inN D x ∩ Y = Y.filter fun y => D y x := by ext y; simp [mem_inN, and_comm]
      rw [this, Finset.sum_filter]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hYX_n2 : (∑ y ∈ Y, w y * ∑ x ∈ exactSecondN D y ∩ X, w x) =
      ∑ x ∈ X, w x * ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y := by
    have hL : (∑ y ∈ Y, w y * ∑ x ∈ exactSecondN D y ∩ X, w x) =
        ∑ y ∈ Y, ∑ x ∈ X, if x ∈ exactSecondN D y then w y * w x else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      have : exactSecondN D y ∩ X = X.filter fun x => x ∈ exactSecondN D y := by ext x; simp [and_comm]
      rw [this, Finset.sum_filter]
    have hR : (∑ x ∈ X, w x * ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y) =
        ∑ x ∈ X, ∑ y ∈ Y, if x ∈ exactSecondN D y then w x * w y else 0 := by
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum, Finset.sum_filter]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hAX_split : (∑ x ∈ X, w x * ∑ v ∈ outN D x, w v) =
      (∑ x ∈ X, w x * ∑ y ∈ outN D x ∩ Y, w y) + ∑ x ∈ X, w x * ∑ z ∈ outN D x ∩ X, w z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_add, ← hsplit_V]
  have hN2X_split : (∑ x ∈ X, w x * ∑ v ∈ exactSecondN D x, w v) =
      (∑ x ∈ X, w x * ∑ y ∈ exactSecondN D x ∩ Y, w y) + ∑ x ∈ X, w x * ∑ z ∈ exactSecondN D x ∩ X, w z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_add, ← hsplit_V]
  have hAY_split : (∑ y ∈ Y, w y * ∑ v ∈ outN D y, w v) =
      (∑ y ∈ Y, w y * ∑ v ∈ outN D y ∩ Y, w v) + ∑ y ∈ Y, w y * ∑ x ∈ outN D y ∩ X, w x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [← mul_add, ← hsplit_V]
  have hN2Y_split : (∑ y ∈ Y, w y * ∑ v ∈ outN D y ∩ Y, w v) +
        (∑ y ∈ Y, w y * ∑ x ∈ exactSecondN D y ∩ X, w x) ≤
      ∑ y ∈ Y, w y * ∑ v ∈ exactSecondN D y, w v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← mul_add, hY_bal y hy, hsplit_V (exactSecondN D y), mul_add]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w) (hY_n2 y hy) fun a _ _ => (hw a).le
    have hmul := mul_le_mul_of_nonneg_left hle (hw y).le
    linarith only [hmul]
  have hfwd_sum : (∑ x ∈ X, w x * ∑ y ∈ outN D x ∩ Y, w y) ≤ ∑ x ∈ X, w x * ∑ y ∈ exactSecondN D x ∩ Y, w y :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hX_fwd x hx) (hw x).le
  have hbwd_sum : (∑ x ∈ X, w x * ∑ y ∈ inN D x ∩ Y, w y) ≤
      ∑ x ∈ X, w x * ∑ y ∈ Y.filter (fun y => x ∈ exactSecondN D y), w y :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hX_bwd x hx) (hw x).le
  change (∑ p ∈ n2Pairs DX, wX p.1 * wX p.2) - (∑ e ∈ arcPairs DX, wX e.1 * wX e.2) ≤
      (∑ p ∈ n2Pairs D, w p.1 * w p.2) - (∑ e ∈ arcPairs D, w e.1 * w e.2)
  rw [hA_eq, hN2_eq, ← hunion_XY, Finset.sum_union hdisj_XY, Finset.sum_union hdisj_XY,
      hAX_split, hN2X_split, hAY_split, hYX_arcs]
  linarith only [hAX_eq, hN2X_le, hYX_n2, hN2Y_split, hfwd_sum, hbwd_sum]

/-- Immediate corollary of `weighted_conjE_balanced_tournament_core_peel`:
    weighted Conjecture E lifts across any balanced join with a `w`-balanced tournament core `D[Y]`. -/
theorem weighted_conjE_of_balanced_tournament_core_peel {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (Y : Finset V)
    (hY_tourn : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → D a b ∨ D b a)
    (hY_bal : ∀ y ∈ Y, (∑ z ∈ outN D y ∩ Y, w z) = ∑ z ∈ inN D y ∩ Y, w z)
    (hX_bal_Y : ∀ x ∉ Y, (∑ y ∈ outN D x ∩ Y, w y) = ∑ y ∈ inN D x ∩ Y, w y)
    (hX_conjE :
      let X : Finset V := Finset.univ \ Y
      let DX : {x : V // x ∈ X} → {x : V // x ∈ X} → Prop := fun a b => D a.1 b.1
      let wX : {x : V // x ∈ X} → ℝ := fun a => w a.1
      (∑ e ∈ arcPairs DX, wX e.1 * wX e.2) ≤ ∑ p ∈ n2Pairs DX, wX p.1 * wX p.2) :
    (∑ e ∈ arcPairs D, w e.1 * w e.2) ≤ ∑ p ∈ n2Pairs D, w p.1 * w p.2 := by
  have hpeel := weighted_conjE_balanced_tournament_core_peel D hD w hw Y hY_tourn hY_bal hX_bal_Y
  dsimp only at hpeel hX_conjE
  linarith

/-- **Full Weighted `CONJ B-FREE` Closure Without Transitive Triangles on `S` (Arbitrary `Δ±(S)`!):**
    In ANY `w`-balanced oriented graph `(D, w)` (`w > 0`) and ANY subset `S ⊆ F(D)` of free arcs
    such that no arc of `S` is a short leg of a transitive triangle (`D u v ∧ D v b → ¬ D u b` and
    `D u v ∧ D a u → ¬ D a v`), the weighted forward and backward bipartite neighborhoods satisfy
    `w(Fwd(S)) + w(Bwd(S)) ≥ 2 * w(S)`, hence `w(N_{B_free}(S)) ≥ w(S)` unconditionally for
    ARBITRARY `S ⊆ F(D)` (all `Δ⁺(S), Δ⁻(S)`)! -/
theorem balanced_no_trans_tri_bipartite_hall_weighted {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (hbal : ∀ v : V, (∑ z ∈ outN D v, w z) = ∑ z ∈ inN D v, w z)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D)
    (hnotrans : ∀ e ∈ S, (∀ b : V, D e.2 b → ¬ D e.1 b) ∧ (∀ a : V, D a e.1 → ¬ D a e.2)) :
    let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
    (∑ e ∈ S, w e.1 * w e.2) ≤ ∑ p ∈ T, w p.1 * w p.2 := by
  classical
  dsimp only
  let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
  let X : V → Finset V := fun u => Finset.univ.filter fun x => (u, x) ∈ S
  let Y : V → Finset V := fun v => Finset.univ.filter fun u => (u, v) ∈ S
  let s : V → ℝ := fun u => ∑ x ∈ X u, w x
  let t : V → ℝ := fun v => ∑ u ∈ Y v, w u
  -- Step 1: Forward bound `∑_{(u,v) ∈ S} w u * w v * (w(N⁺(v)) / s u) ≤ ∑_{p ∈ T} w p.1 * w p.2`.
  have hfwd_u : ∀ u : V,
      (∑ x ∈ X u, w u * w x * ((∑ b ∈ outN D x, w b) / s u)) ≤
        w u * ∑ p ∈ T.filter (fun p => p.1 = u), w p.2 := by
    intro u
    by_cases hXe : X u = ∅
    · rw [hXe, Finset.sum_empty]
      exact mul_nonneg (hw u).le (Finset.sum_nonneg fun p _ => (hw p.2).le)
    · have hXne : (X u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
      have hsu_pos : 0 < s u := Finset.sum_pos (fun x _ => hw x) hXne
      let Nu : Finset V := (X u).biUnion (outN D)
      have hNu_sub : Nu.image (fun b => (u, b)) ⊆ T.filter (fun p => p.1 = u) := by
        intro p hp
        obtain ⟨b, hbNu, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨x, hxX, hxb⟩ := Finset.mem_biUnion.mp hbNu
        have huxS : (u, x) ∈ S := (Finset.mem_filter.mp hxX).2
        have hux_free := hSsub huxS
        have hDux : D u x := (Finset.mem_filter.mp (Finset.mem_filter.mp hux_free).1).2
        have hDxb : D x b := mem_outN.mp hxb
        have hne : b ≠ u := fun h => hD.2 u x hDux (h ▸ hDxb)
        have hnot_ub : ¬ D u b := (hnotrans (u, x) huxS).1 b hDxb
        have hbip : (u, b) ∈ bipArcN D u x :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_exactSecondN.mpr ⟨hne, hnot_ub, ⟨x, hDux, hDxb⟩⟩⟩, Or.inl ⟨rfl, hDxb⟩⟩
        have hneN2 := freeArc_bipN_subset_nonEdge D hux_free hbip
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hneN2, ⟨(u, x), huxS, Or.inl ⟨rfl, hDxb⟩⟩⟩, rfl⟩
      have hNu_le : (∑ b ∈ Nu, w b) ≤ ∑ p ∈ T.filter (fun p => p.1 = u), w p.2 := by
        have himg : (∑ b ∈ Nu, w b) = ∑ p ∈ Nu.image (fun b => (u, b)), w p.2 := by
          rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hNu_sub fun p _ _ => (hw p.2).le
      have hinner : (∑ x ∈ X u, w x * ∑ b ∈ outN D x, w b) ≤ s u * ∑ b ∈ Nu, w b := by
        have hle : ∀ x ∈ X u, w x * ∑ b ∈ outN D x, w b ≤ w x * ∑ b ∈ Nu, w b := fun x hx =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := w)
            (Finset.subset_biUnion_of_mem (outN D) hx) fun b _ _ => (hw b).le) (hw x).le
        calc (∑ x ∈ X u, w x * ∑ b ∈ outN D x, w b)
            ≤ ∑ x ∈ X u, w x * ∑ b ∈ Nu, w b := Finset.sum_le_sum hle
          _ = s u * ∑ b ∈ Nu, w b := by rw [← Finset.sum_mul]
      have hrew : (∑ x ∈ X u, w u * w x * ((∑ b ∈ outN D x, w b) / s u)) =
          (w u / s u) * (∑ x ∈ X u, w x * ∑ b ∈ outN D x, w b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hrew]
      have hmul1 := mul_le_mul_of_nonneg_left hinner (div_nonneg (hw u).le hsu_pos.le)
      have hsimp : (w u / s u) * (s u * ∑ b ∈ Nu, w b) = w u * ∑ b ∈ Nu, w b := by
        field_simp [hsu_pos.ne']
      have hmul2 := mul_le_mul_of_nonneg_left hNu_le (hw u).le
      linarith only [hmul1, hsimp, hmul2]
  have hfwd : (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2, w b) / s e.1)) ≤ ∑ p ∈ T, w p.1 * w p.2 := by
    have hL : (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2, w b) / s e.1)) =
        ∑ u : V, ∑ x ∈ X u, w u * w x * ((∑ b ∈ outN D x, w b) / s u) := by
      have h1 : (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2, w b) / s e.1)) =
          ∑ u : V, ∑ x : V, if (u, x) ∈ S then w u * w x * ((∑ b ∈ outN D x, w b) / s u) else 0 := by
        have hprod := Fintype.sum_prod_type (fun p : V × V => if p ∈ S then w p.1 * w p.2 * ((∑ b ∈ outN D p.2, w b) / s p.1) else 0)
        rw [← hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => by dsimp only [X]; rw [Finset.sum_filter]
    have hR : (∑ u : V, w u * ∑ p ∈ T.filter (fun p => p.1 = u), w p.2) = ∑ p ∈ T, w p.1 * w p.2 := by
      have h1 : (∑ u : V, w u * ∑ p ∈ T.filter (fun p => p.1 = u), w p.2) =
          ∑ u : V, ∑ p ∈ T, if p.1 = u then w p.1 * w p.2 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => by split_ifs with hp <;> simp [hp]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_ite_eq Finset.univ p.1 (fun _ => w p.1 * w p.2), ite_eq_left (Finset.mem_univ _)]
    rw [hL, ← hR]; exact Finset.sum_le_sum fun u _ => hfwd_u u
  -- Step 2: Backward bound `∑_{(u,v) ∈ S} w u * w v * (w(N⁻(u)) / t v) ≤ ∑_{p ∈ T} w p.1 * w p.2`.
  have hbwd_v : ∀ v : V,
      (∑ u ∈ Y v, w u * w v * ((∑ a ∈ inN D u, w a) / t v)) ≤
        w v * ∑ p ∈ T.filter (fun p => p.2 = v), w p.1 := by
    intro v
    by_cases hYe : Y v = ∅
    · rw [hYe, Finset.sum_empty]
      exact mul_nonneg (hw v).le (Finset.sum_nonneg fun p _ => (hw p.1).le)
    · have hYne : (Y v).Nonempty := Finset.nonempty_iff_ne_empty.mpr hYe
      have htv_pos : 0 < t v := Finset.sum_pos (fun u _ => hw u) hYne
      let Mv : Finset V := (Y v).biUnion (inN D)
      have hMv_sub : Mv.image (fun a => (a, v)) ⊆ T.filter (fun p => p.2 = v) := by
        intro p hp
        obtain ⟨a, haMv, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨u, huY, hau⟩ := Finset.mem_biUnion.mp haMv
        have huvS : (u, v) ∈ S := (Finset.mem_filter.mp huY).2
        have huv_free := hSsub huvS
        have hDuv : D u v := (Finset.mem_filter.mp (Finset.mem_filter.mp huv_free).1).2
        have hDau : D a u := mem_inN.mp hau
        have hne : v ≠ a := fun h => hD.2 u v hDuv (h ▸ hDau)
        have hnot_av : ¬ D a v := (hnotrans (u, v) huvS).2 a hDau
        have hbip : (a, v) ∈ bipArcN D u v :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_exactSecondN.mpr ⟨hne, hnot_av, ⟨u, hDau, hDuv⟩⟩⟩, Or.inr ⟨rfl, hDau⟩⟩
        have hneN2 := freeArc_bipN_subset_nonEdge D huv_free hbip
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hneN2, ⟨(u, v), huvS, Or.inr ⟨rfl, hDau⟩⟩⟩, rfl⟩
      have hMv_le : (∑ a ∈ Mv, w a) ≤ ∑ p ∈ T.filter (fun p => p.2 = v), w p.1 := by
        have himg : (∑ a ∈ Mv, w a) = ∑ p ∈ Mv.image (fun a => (a, v)), w p.1 := by
          rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hMv_sub fun p _ _ => (hw p.1).le
      have hinner : (∑ u ∈ Y v, w u * ∑ a ∈ inN D u, w a) ≤ t v * ∑ a ∈ Mv, w a := by
        have hle : ∀ u ∈ Y v, w u * ∑ a ∈ inN D u, w a ≤ w u * ∑ a ∈ Mv, w a := fun u hu =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := w)
            (Finset.subset_biUnion_of_mem (inN D) hu) fun a _ _ => (hw a).le) (hw u).le
        calc (∑ u ∈ Y v, w u * ∑ a ∈ inN D u, w a)
            ≤ ∑ u ∈ Y v, w u * ∑ a ∈ Mv, w a := Finset.sum_le_sum hle
          _ = t v * ∑ a ∈ Mv, w a := by rw [← Finset.sum_mul]
      have hrew : (∑ u ∈ Y v, w u * w v * ((∑ a ∈ inN D u, w a) / t v)) =
          (w v / t v) * (∑ u ∈ Y v, w u * ∑ a ∈ inN D u, w a) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      rw [hrew]
      have hmul1 := mul_le_mul_of_nonneg_left hinner (div_nonneg (hw v).le htv_pos.le)
      have hsimp : (w v / t v) * (t v * ∑ a ∈ Mv, w a) = w v * ∑ a ∈ Mv, w a := by
        field_simp [htv_pos.ne']
      have hmul2 := mul_le_mul_of_nonneg_left hMv_le (hw v).le
      linarith only [hmul1, hsimp, hmul2]
  have hbwd : (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1, w a) / t e.2)) ≤ ∑ p ∈ T, w p.1 * w p.2 := by
    have hL : (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1, w a) / t e.2)) =
        ∑ v : V, ∑ u ∈ Y v, w u * w v * ((∑ a ∈ inN D u, w a) / t v) := by
      have h1 : (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1, w a) / t e.2)) =
          ∑ u : V, ∑ v : V, if (u, v) ∈ S then w u * w v * ((∑ a ∈ inN D u, w a) / t v) else 0 := by
        have hprod := Fintype.sum_prod_type (fun p : V × V => if p ∈ S then w p.1 * w p.2 * ((∑ a ∈ inN D p.1, w a) / t p.2) else 0)
        rw [← hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by dsimp only [Y]; rw [Finset.sum_filter]
    have hR : (∑ v : V, w v * ∑ p ∈ T.filter (fun p => p.2 = v), w p.1) = ∑ p ∈ T, w p.1 * w p.2 := by
      have h1 : (∑ v : V, w v * ∑ p ∈ T.filter (fun p => p.2 = v), w p.1) =
          ∑ v : V, ∑ p ∈ T, if p.2 = v then w p.1 * w p.2 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => by split_ifs with hp <;> simp [hp, mul_comm]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_ite_eq Finset.univ p.2 (fun _ => w p.1 * w p.2), ite_eq_left (Finset.mem_univ _)]
    rw [hL, ← hR]; exact Finset.sum_le_sum fun v _ => hbwd_v v
  -- Step 3: Pointwise AM-GM on every `e = (u, v) ∈ S`: `(w(N⁺ v) / s u) * (w(N⁻ u) / t v) ≥ 1`, hence sum ≥ 2!
  have hpt : ∀ e ∈ S, 2 * (w e.1 * w e.2) ≤
      w e.1 * w e.2 * ((∑ b ∈ outN D e.2, w b) / s e.1) +
      w e.1 * w e.2 * ((∑ a ∈ inN D e.1, w a) / t e.2) := by
    intro e he
    have hXsub : X e.1 ⊆ outN D e.1 := fun x hx =>
      mem_outN.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (hSsub (Finset.mem_filter.mp hx).2)).1).2
    have hYsub : Y e.2 ⊆ inN D e.2 := fun u hu =>
      mem_inN.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (hSsub (Finset.mem_filter.mp hu).2)).1).2
    have hsu_pos : 0 < s e.1 := Finset.sum_pos (fun x _ => hw x) ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have htv_pos : 0 < t e.2 := Finset.sum_pos (fun u _ => hw u) ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have hsu_le : s e.1 ≤ ∑ a ∈ inN D e.1, w a := by
      rw [← hbal e.1]; exact Finset.sum_le_sum_of_subset_of_nonneg (f := w) hXsub fun x _ _ => (hw x).le
    have htv_le : t e.2 ≤ ∑ b ∈ outN D e.2, w b := by
      rw [hbal e.2]; exact Finset.sum_le_sum_of_subset_of_nonneg (f := w) hYsub fun u _ _ => (hw u).le
    set A : ℝ := (∑ b ∈ outN D e.2, w b) / s e.1
    set B : ℝ := (∑ a ∈ inN D e.1, w a) / t e.2
    have hA_pos : 0 < A := div_pos (lt_of_lt_of_le htv_pos htv_le) hsu_pos
    have hAB_ge : 1 ≤ A * B := by
      have h1 : 1 ≤ (∑ b ∈ outN D e.2, w b) / t e.2 := (one_le_div htv_pos).mpr htv_le
      have h2 : 1 ≤ (∑ a ∈ inN D e.1, w a) / s e.1 := (one_le_div hsu_pos).mpr hsu_le
      have heq : A * B = ((∑ b ∈ outN D e.2, w b) / t e.2) * ((∑ a ∈ inN D e.1, w a) / s e.1) := by
        dsimp only [A, B]; field_simp [hsu_pos.ne', htv_pos.ne']
      rw [heq]; nlinarith only [h1, h2]
    have hsum2 : 2 ≤ A + B := by
      have hsq : 0 ≤ (A - 1) ^ 2 + (A * B - 1) := by nlinarith only [sq_nonneg (A - 1), hAB_ge]
      have hid : A * (A + B - 2) = (A - 1) ^ 2 + (A * B - 1) := by ring
      nlinarith only [hA_pos, hsq, hid]
    have hww : 0 ≤ w e.1 * w e.2 := mul_nonneg (hw e.1).le (hw e.2).le
    have hmul := mul_le_mul_of_nonneg_left hsum2 hww
    linarith only [hmul]
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
  linarith only [hsum_pt, hfwd, hbwd]

/-- Unweighted corollary: full `CONJ B-FREE` Hall condition (`|S| ≤ |N_{B_free}(S)|`) for EVERY
    Eulerian oriented graph `D` with no transitive triangles (`∀ u v b, D u v → D v b → ¬ D u b`)! -/
theorem eulerian_no_trans_tri_bipartite_hall {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (hnt : ∀ u v b : V, D u v → D v b → ¬ D u b)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D) :
    S.card ≤ ((nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p).card := by
  have hbal : ∀ v : V, (∑ _z ∈ outN D v, (1 : ℝ)) = ∑ _z ∈ inN D v, (1 : ℝ) := fun v => by
    simp [heul v]
  have hnotrans : ∀ e ∈ S, (∀ b : V, D e.2 b → ¬ D e.1 b) ∧ (∀ a : V, D a e.1 → ¬ D a e.2) := fun e he => by
    have hDe : D e.1 e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hSsub he)).1).2
    exact ⟨fun b hdb => hnt e.1 e.2 b hDe hdb, fun a hda => hnt a e.1 e.2 hda hDe⟩
  have h := balanced_no_trans_tri_bipartite_hall_weighted D hD (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    hbal S hSsub hnotrans
  dsimp only at h
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  exact_mod_cast h

/-- **Theorem 7.8(b) (Exact Diamond-Excess Double-Counting Inequality for `CONJ B-FREE`):**
    In ANY Eulerian oriented graph `D` and ANY subset `S ⊆ F(D)` with `T := N_{B_free}(S)`,
    writing `a2(x, y) := |{z : D x z ∧ D z y}|`:
    `|S| + ∑_{e ∈ S} a2(e.1, e.2) ≤ |T| + ∑_{p ∈ T} (a2(p.1, p.2) - 1)`
    (equivalently `|S| + ∑_{e ∈ S} a2(e) ≤ ∑_{p ∈ T} a2(p)`).
    In particular, every Eulerian oriented graph with NO non-edge diamonds (`a2(a, b) ≤ 1` on
    `N₂^{ne}(D)`) satisfies full `CONJ B-FREE` (`|S| ≤ |N_{B_free}(S)|` for ALL `S ⊆ F(D)`). -/
theorem eulerian_diamond_excess_bipartite_hall {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D) :
    let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
    S.card + (∑ e ∈ S, (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card) ≤
      ∑ p ∈ T, (Finset.univ.filter fun z : V => D p.1 z ∧ D z p.2).card := by
  classical
  dsimp only
  let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
  -- Step 1: Left bipartite degree lower bound `2 + 2 * a2(u, v) ≤ |(T.filter (bipAdj D (u, v)))|`
  -- (exact copy of the 6-line `oriented_subdeg_one_bipartite_hall` left-degree bound at `h = 0`).
  have hdegL : ∀ e ∈ S,
      2 + 2 * (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card ≤
        (T.filter fun p => bipAdj D e p).card := by
    intro e he
    have he_free := hSsub he
    have he_arc : D e.1 e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_free).1).2
    have hbip_sub : bipArcN D e.1 e.2 ⊆ T.filter (fun p => bipAdj D e p) := by
      intro p hp
      have hp_ne := freeArc_bipN_subset_nonEdge D he_free hp
      have hp_adj : bipAdj D e p := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_ne, ⟨e, he, hp_adj⟩⟩, hp_adj⟩
    have hcard_bip : (bipArcN D e.1 e.2).card ≤ (T.filter fun p => bipAdj D e p).card :=
      Finset.card_le_card hbip_sub
    have hfwd_sub : (outN D e.2 \ outN D e.1).image (fun b => (e.1, b)) ⊆ bipArcN D e.1 e.2 := by
      intro p hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hb_out, hb_not⟩ := Finset.mem_sdiff.mp hb
      have hDeb : D e.2 b := mem_outN.mp hb_out
      have hne : b ≠ e.1 := fun h => hD.2 e.1 e.2 he_arc (h ▸ hDeb)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_exactSecondN.mpr ⟨hne, fun h => hb_not (mem_outN.mpr h), ⟨e.2, he_arc, hDeb⟩⟩⟩, Or.inl ⟨rfl, hDeb⟩⟩
    have hbwd_sub : (inN D e.1 \ inN D e.2).image (fun a => (a, e.2)) ⊆ bipArcN D e.1 e.2 := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ha_in, ha_not⟩ := Finset.mem_sdiff.mp ha
      have hDae : D a e.1 := mem_inN.mp ha_in
      have hne : e.2 ≠ a := fun h => hD.2 e.1 e.2 he_arc (h ▸ hDae)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_exactSecondN.mpr ⟨hne, fun h => ha_not (mem_inN.mpr h), ⟨e.1, hDae, he_arc⟩⟩⟩, Or.inr ⟨rfl, hDae⟩⟩
    have hdisj_fb : Disjoint ((outN D e.2 \ outN D e.1).image fun b => (e.1, b))
        ((inN D e.1 \ inN D e.2).image fun a => (a, e.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨a, _, heq⟩ := Finset.mem_image.mp hp2
      cases heq
      exact hD.1 e.2 (mem_outN.mp (Finset.mem_sdiff.mp hb).1)
    have hfb_card : (outN D e.2 \ outN D e.1).card + (inN D e.1 \ inN D e.2).card ≤ (bipArcN D e.1 e.2).card := by
      have h1 : ((outN D e.2 \ outN D e.1).image fun b => (e.1, b)).card = (outN D e.2 \ outN D e.1).card :=
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
      have h2 : ((inN D e.1 \ inN D e.2).image fun a => (a, e.2)).card = (inN D e.1 \ inN D e.2).card :=
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
      calc (outN D e.2 \ outN D e.1).card + (inN D e.1 \ inN D e.2).card
          = (((outN D e.2 \ outN D e.1).image fun b => (e.1, b)) ∪
              ((inN D e.1 \ inN D e.2).image fun a => (a, e.2))).card := by
            rw [Finset.card_union_of_disjoint hdisj_fb, h1, h2]
        _ ≤ (bipArcN D e.1 e.2).card := Finset.card_le_card (Finset.union_subset hfwd_sub hbwd_sub)
    have hnot_out : e.2 ∉ outN D e.2 ∩ outN D e.1 := fun h => hD.1 e.2 (mem_outN.mp (Finset.mem_inter.mp h).1)
    have hnot_in : e.1 ∉ inN D e.1 ∩ inN D e.2 := fun h => hD.1 e.1 (mem_inN.mp (Finset.mem_inter.mp h).1)
    have hA2_out_disj : Disjoint (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2) (outN D e.2 ∩ outN D e.1) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact hD.2 z e.2 (Finset.mem_filter.mp hz1).2.2 (mem_outN.mp (Finset.mem_inter.mp hz2).1)
    have hA2_out_sub : insert e.2 ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2) ∪
        (outN D e.2 ∩ outN D e.1)) ⊆ outN D e.1 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact mem_outN.mpr he_arc
      · rcases Finset.mem_union.mp hz' with hz1 | hz2
        · exact mem_outN.mpr (Finset.mem_filter.mp hz1).2.1
        · exact (Finset.mem_inter.mp hz2).2
    have he2_not_A2 : e.2 ∉ (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2) ∪ (outN D e.2 ∩ outN D e.1) := by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · exact hD.1 e.2 (Finset.mem_filter.mp h1).2.2
      · exact hnot_out h2
    have hle_out1 : 1 + (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card +
        (outN D e.2 ∩ outN D e.1).card ≤ (outN D e.1).card := by
      have hc := Finset.card_le_card hA2_out_sub
      rw [Finset.card_insert_of_notMem he2_not_A2, Finset.card_union_of_disjoint hA2_out_disj] at hc; omega
    have hA2_in_disj : Disjoint (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2) (inN D e.1 ∩ inN D e.2) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact hD.2 e.1 z (Finset.mem_filter.mp hz1).2.1 (mem_inN.mp (Finset.mem_inter.mp hz2).1)
    have hA2_in_sub : insert e.1 ((Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2) ∪
        (inN D e.1 ∩ inN D e.2)) ⊆ inN D e.2 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact mem_inN.mpr he_arc
      · rcases Finset.mem_union.mp hz' with hz1 | hz2
        · exact mem_inN.mpr (Finset.mem_filter.mp hz1).2.2
        · exact (Finset.mem_inter.mp hz2).2
    have he1_not_A2 : e.1 ∉ (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2) ∪ (inN D e.1 ∩ inN D e.2) := by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · exact hD.1 e.1 (Finset.mem_filter.mp h1).2.1
      · exact hnot_in h2
    have hle_in2 : 1 + (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card +
        (inN D e.1 ∩ inN D e.2).card ≤ (inN D e.2).card := by
      have hc := Finset.card_le_card hA2_in_sub
      rw [Finset.card_insert_of_notMem he1_not_A2, Finset.card_union_of_disjoint hA2_in_disj] at hc; omega
    have hs1 := Finset.card_sdiff_add_card_inter (outN D e.2) (outN D e.1)
    have hs2 := Finset.card_sdiff_add_card_inter (inN D e.1) (inN D e.2)
    have heul1 := heul e.1
    have heul2 := heul e.2
    omega
  -- Step 2: Right bipartite degree upper bound `|(S.filter (bipAdj D · p))| ≤ 2 * a2(p.1, p.2)`.
  have hdegR : ∀ p ∈ T,
      (S.filter fun e => bipAdj D e p).card ≤
        2 * (Finset.univ.filter fun z : V => D p.1 z ∧ D z p.2).card := by
    intro p _
    let M : Finset V := Finset.univ.filter fun z : V => D p.1 z ∧ D z p.2
    have hsub : (S.filter fun e => bipAdj D e p) ⊆
        (M.image fun z => (p.1, z)) ∪ (M.image fun z => (z, p.2)) := by
      intro e he
      obtain ⟨heS, hadj⟩ := Finset.mem_filter.mp he
      have hDe : D e.1 e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hSsub heS)).1).2
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨e.2, ?_, by cases e; simp_all⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hDe, h2⟩
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e.1, ?_, by cases e; simp_all⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1 ▸ hDe⟩
    calc (S.filter fun e => bipAdj D e p).card
        ≤ ((M.image fun z => (p.1, z)) ∪ (M.image fun z => (z, p.2))).card := Finset.card_le_card hsub
      _ ≤ (M.image fun z => (p.1, z)).card + (M.image fun z => (z, p.2)).card := Finset.card_union_le _ _
      _ ≤ M.card + M.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * M.card := by omega
  -- Step 3: Double counting!
  have hdc : (∑ e ∈ S, (T.filter fun p => bipAdj D e p).card) =
      ∑ p ∈ T, (S.filter fun e => bipAdj D e p).card := by
    have h1 : (∑ e ∈ S, (T.filter fun p => bipAdj D e p).card) =
        ∑ e ∈ S, ∑ p ∈ T, if bipAdj D e p then 1 else 0 :=
      Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
    have h2 : (∑ p ∈ T, (S.filter fun e => bipAdj D e p).card) =
        ∑ p ∈ T, ∑ e ∈ S, if bipAdj D e p then 1 else 0 :=
      Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
    rw [h1, h2, Finset.sum_comm]
  have hL : 2 * S.card + 2 * (∑ e ∈ S, (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card) ≤
      ∑ e ∈ S, (T.filter fun p => bipAdj D e p).card := by
    calc 2 * S.card + 2 * (∑ e ∈ S, (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card)
        = ∑ e ∈ S, (2 + 2 * (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.mul_sum]
      _ ≤ ∑ e ∈ S, (T.filter fun p => bipAdj D e p).card := Finset.sum_le_sum hdegL
  have hR : (∑ p ∈ T, (S.filter fun e => bipAdj D e p).card) ≤
      2 * ∑ p ∈ T, (Finset.univ.filter fun z : V => D p.1 z ∧ D z p.2).card := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hdegR
  change S.card + (∑ e ∈ S, (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card) ≤
      ∑ p ∈ T, (Finset.univ.filter fun z : V => D p.1 z ∧ D z p.2).card
  omega

/-- Immediate corollary of Theorem 7.8(b): EVERY Eulerian oriented graph with NO non-edge diamonds
    (`(A²)_{a,b} ≤ 1` for every `(a, b) ∈ N₂^{ne}(D)`) satisfies FULL `CONJ B-FREE`
    (`|S| ≤ |N_{B_free}(S)|` for ALL `S ⊆ F(D)`, arbitrary `Δ±(S)`)! -/
theorem eulerian_no_nonEdge_diamond_bipartite_hall {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (heul : ∀ v : V, (outN D v).card = (inN D v).card)
    (hnodiam : ∀ p ∈ nonEdgeN2Pairs D, (Finset.univ.filter fun z : V => D p.1 z ∧ D z p.2).card ≤ 1)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D) :
    S.card + (∑ e ∈ S, (Finset.univ.filter fun z : V => D e.1 z ∧ D z e.2).card) ≤
      ((nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p).card := by
  have h := eulerian_diamond_excess_bipartite_hall D hD heul S hSsub
  dsimp only at h
  let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
  have hle : (∑ p ∈ T, (Finset.univ.filter fun z : V => D p.1 z ∧ D z p.2).card) ≤ T.card := by
    calc (∑ p ∈ T, (Finset.univ.filter fun z : V => D p.1 z ∧ D z p.2).card)
        ≤ ∑ _p ∈ T, 1 := Finset.sum_le_sum fun p hp => hnodiam p (Finset.mem_filter.mp hp).1
      _ = T.card := by simp
  exact h.trans hle

/-- **Theorem 7.9(a) (Universal Weighted Cut-Average Identity — Out-Side):**
    For ANY oriented `D`, positive `w`-balanced weights, and ANY subset `S` of arcs of `D`
    (with arbitrary transitive triangles and non-edge diamonds!), writing
    `X(u) := {v | (u, v) ∈ S}`, `s(u) := w(X(u))`,
    `f_w(u, v) := w(N⁺(v) \ N⁺(u))`, and `g_w(u, v) := w(N⁻(u) \ N⁻(v))`:
    `∑_{(u,v) ∈ S} w_u w_v (f_w(u,v) + g_w(u,v)) / s(u) ≥ w(S) + ∑_{u : X(u) ≠ ∅} w_u²`.
    Proof: `f_w(u,v) + g_w(u,v) = w(N⁻(v) \ N⁻(u)) + w(N⁺(u) \ N⁺(v)) ≥ w_u + s(u) + w(X(u)∩N⁻(v)) - w(X(u)∩N⁺(v))`,
    and the internal antisymmetric sum over `v ∈ X(u)` cancels identically! -/
theorem balanced_S_weighted_avg_cut_ge {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (hbal : ∀ v : V, (∑ z ∈ outN D v, w z) = ∑ z ∈ inN D v, w z)
    (S : Finset (V × V)) (hSarc : ∀ e ∈ S, D e.1 e.2) :
    let X : V → Finset V := fun u => Finset.univ.filter fun v : V => (u, v) ∈ S
    let s : V → ℝ := fun u => ∑ v ∈ X u, w v
    (∑ e ∈ S, w e.1 * w e.2) + (∑ u ∈ Finset.univ.filter (fun u : V => (X u).Nonempty), w u ^ 2) ≤
      ∑ e ∈ S, w e.1 * w e.2 *
        (((∑ b ∈ outN D e.2 \ outN D e.1, w b) + (∑ a ∈ inN D e.1 \ inN D e.2, w a)) / s e.1) := by
  classical
  dsimp only
  let X : V → Finset V := fun u => Finset.univ.filter fun v : V => (u, v) ∈ S
  let s : V → ℝ := fun u => ∑ v ∈ X u, w v
  let fw : V → V → ℝ := fun u v => ∑ b ∈ outN D v \ outN D u, w b
  let gw : V → V → ℝ := fun u v => ∑ a ∈ inN D u \ inN D v, w a
  have hsum_sdiff : ∀ A B : Finset V, (∑ x ∈ A \ B, w x) + (∑ x ∈ A ∩ B, w x) = ∑ x ∈ A, w x := fun A B => by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hpt : ∀ u : V, ∀ v ∈ X u,
      w u + s u + (∑ x ∈ X u ∩ inN D v, w x) - (∑ x ∈ X u ∩ outN D v, w x) ≤ fw u v + gw u v := by
    intro u v hv
    have huv : D u v := hSarc (u, v) (Finset.mem_filter.mp hv).2
    have hXsub : X u ⊆ outN D u := fun x hx => mem_outN.mpr (hSarc (u, x) (Finset.mem_filter.mp hx).2)
    have hfw_eq : fw u v = (∑ b ∈ outN D v, w b) - ∑ b ∈ outN D v ∩ outN D u, w b := by
      have h1 := hsum_sdiff (outN D v) (outN D u); dsimp only [fw]; linarith
    have hgw_eq : gw u v = (∑ a ∈ inN D u, w a) - ∑ a ∈ inN D u ∩ inN D v, w a := by
      have h1 := hsum_sdiff (inN D u) (inN D v); dsimp only [gw]; linarith
    have h1_eq : (∑ a ∈ inN D v \ inN D u, w a) = (∑ a ∈ inN D v, w a) - ∑ a ∈ inN D v ∩ inN D u, w a := by
      have h1 := hsum_sdiff (inN D v) (inN D u); linarith
    have h2_eq : (∑ b ∈ outN D u \ outN D v, w b) = (∑ b ∈ outN D u, w b) - ∑ b ∈ outN D u ∩ outN D v, w b := by
      have h1 := hsum_sdiff (outN D u) (outN D v); linarith
    have hswap : fw u v + gw u v = (∑ a ∈ inN D v \ inN D u, w a) + ∑ b ∈ outN D u \ outN D v, w b := by
      rw [hfw_eq, hgw_eq, h1_eq, h2_eq, hbal v, ← hbal u, Finset.inter_comm (inN D v),
        Finset.inter_comm (outN D u)]
      ring
    have hsub1 : insert u (X u ∩ inN D v) ⊆ inN D v \ inN D u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_sdiff.mpr ⟨mem_inN.mpr huv, fun h => hD.1 x (mem_inN.mp h)⟩
      · obtain ⟨hxX, hxv⟩ := Finset.mem_inter.mp hx'
        exact Finset.mem_sdiff.mpr ⟨hxv, fun h => hD.2 u x (mem_outN.mp (hXsub hxX)) (mem_inN.mp h)⟩
    have hu_not : u ∉ X u ∩ inN D v := fun h => hD.1 u (mem_outN.mp (hXsub (Finset.mem_inter.mp h).1))
    have hlb1 : w u + (∑ x ∈ X u ∩ inN D v, w x) ≤ ∑ a ∈ inN D v \ inN D u, w a := by
      rw [← Finset.sum_insert hu_not]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => (hw _).le
    have hsub2 : X u \ outN D v ⊆ outN D u \ outN D v := Finset.sdiff_subset_sdiff hXsub (Finset.Subset.refl _)
    have hlb2 : s u - (∑ x ∈ X u ∩ outN D v, w x) ≤ ∑ b ∈ outN D u \ outN D v, w b := by
      have hsplit := hsum_sdiff (X u) (outN D v)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub2 fun x _ _ => (hw x).le
      dsimp only [s]; linarith
    linarith only [hswap, hlb1, hlb2]
  have hrow : ∀ u : V,
      (∑ v ∈ X u, w u * w v) + (if (X u).Nonempty then w u ^ 2 else 0) ≤
        ∑ v ∈ X u, w u * w v * ((fw u v + gw u v) / s u) := by
    intro u
    by_cases hne : (X u).Nonempty
    · rw [ite_eq_left hne]
      have hsu_pos : 0 < s u := Finset.sum_pos (fun v _ => hw v) hne
      have hcancel : (∑ v ∈ X u, w v * ∑ x ∈ X u ∩ inN D v, w x) =
          ∑ v ∈ X u, w v * ∑ x ∈ X u ∩ outN D v, w x := by
        have hL : (∑ v ∈ X u, w v * ∑ x ∈ X u ∩ inN D v, w x) =
            ∑ v ∈ X u, ∑ x ∈ X u, if D x v then w v * w x else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, show X u ∩ inN D v = (X u).filter (fun x => D x v) by
            ext x; simp [mem_inN], Finset.sum_filter]
        have hR : (∑ v ∈ X u, w v * ∑ x ∈ X u ∩ outN D v, w x) =
            ∑ v ∈ X u, ∑ x ∈ X u, if D v x then w v * w x else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, show X u ∩ outN D v = (X u).filter (fun x => D v x) by
            ext x; simp [mem_outN], Finset.sum_filter]
        rw [hL, hR, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hsum_v : s u * (w u + s u) ≤ ∑ v ∈ X u, w v * (fw u v + gw u v) := by
        have h1 : ∀ v ∈ X u,
            w v * (w u + s u) + w v * (∑ x ∈ X u ∩ inN D v, w x) - w v * (∑ x ∈ X u ∩ outN D v, w x) ≤
              w v * (fw u v + gw u v) := fun v hv => by
          have := mul_le_mul_of_nonneg_left (hpt u v hv) (hw v).le; linarith
        have h2 := Finset.sum_le_sum h1
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at h2
        rw [hcancel] at h2
        dsimp only [s] at h2 ⊢; linarith
      have hrew : (∑ v ∈ X u, w u * w v * ((fw u v + gw u v) / s u)) =
          (w u / s u) * ∑ v ∈ X u, w v * (fw u v + gw u v) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      have hmul := mul_le_mul_of_nonneg_left hsum_v (div_nonneg (hw u).le hsu_pos.le)
      have hsimp : (w u / s u) * (s u * (w u + s u)) = w u * s u + w u ^ 2 := by
        field_simp [hsu_pos.ne']; ring
      have hsum_uv : ∑ v ∈ X u, w u * w v = w u * s u := by rw [← Finset.mul_sum]
      rw [hrew, hsum_uv]; linarith only [hmul, hsimp]
    · rw [ite_eq_right hne, Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hsum_all := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset V)) => hrow u
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum_all
  have hS1 : (∑ e ∈ S, w e.1 * w e.2) = ∑ u : V, ∑ v ∈ X u, w u * w v := by
    have h1 : (∑ e ∈ S, w e.1 * w e.2) = ∑ u : V, ∑ v : V, if (u, v) ∈ S then w u * w v else 0 := by
      have hprod := Fintype.sum_prod_type (fun p : V × V => if p ∈ S then w p.1 * w p.2 else 0)
      rw [← hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1]; refine Finset.sum_congr rfl fun u _ => by dsimp only [X]; rw [Finset.sum_filter]
  have hS2 : (∑ e ∈ S, w e.1 * w e.2 * ((fw e.1 e.2 + gw e.1 e.2) / s e.1)) =
      ∑ u : V, ∑ v ∈ X u, w u * w v * ((fw u v + gw u v) / s u) := by
    have h1 : (∑ e ∈ S, w e.1 * w e.2 * ((fw e.1 e.2 + gw e.1 e.2) / s e.1)) =
        ∑ u : V, ∑ v : V, if (u, v) ∈ S then w u * w v * ((fw u v + gw u v) / s u) else 0 := by
      have hprod := Fintype.sum_prod_type (fun p : V × V => if p ∈ S then w p.1 * w p.2 * ((fw p.1 p.2 + gw p.1 p.2) / s p.1) else 0)
      rw [← hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1]; refine Finset.sum_congr rfl fun u _ => by dsimp only [X]; rw [Finset.sum_filter]
  rw [hS1, hS2]; exact hsum_all

/-- **Theorem 7.9(a') (Universal Weighted Cut-Average Identity — In-Side Twin):**
    Symmetric reverse counterpart of `balanced_S_weighted_avg_cut_ge` using `Y(v) := {u | (u, v) ∈ S}`
    and `t(v) := w(Y(v))`:
    `∑_{(u,v) ∈ S} w_u w_v (f_w(u,v) + g_w(u,v)) / t(v) ≥ w(S) + ∑_{v : Y(v) ≠ ∅} w_v²`. -/
theorem balanced_S_weighted_avg_cut_in_ge {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (hbal : ∀ v : V, (∑ z ∈ outN D v, w z) = ∑ z ∈ inN D v, w z)
    (S : Finset (V × V)) (hSarc : ∀ e ∈ S, D e.1 e.2) :
    let Y : V → Finset V := fun v => Finset.univ.filter fun u : V => (u, v) ∈ S
    let t : V → ℝ := fun v => ∑ u ∈ Y v, w u
    (∑ e ∈ S, w e.1 * w e.2) + (∑ v ∈ Finset.univ.filter (fun v : V => (Y v).Nonempty), w v ^ 2) ≤
      ∑ e ∈ S, w e.1 * w e.2 *
        (((∑ b ∈ outN D e.2 \ outN D e.1, w b) + (∑ a ∈ inN D e.1 \ inN D e.2, w a)) / t e.2) := by
  classical
  dsimp only
  let Drev : V → V → Prop := fun a b => D b a
  have hDrev : IsOrientedRel Drev := ⟨hD.1, fun a b hab hba => hD.2 b a hab hba⟩
  have hbal_rev : ∀ v : V, (∑ z ∈ outN Drev v, w z) = ∑ z ∈ inN Drev v, w z := fun v => by
    have h1 : outN Drev v = inN D v := by ext z; simp [Drev, mem_outN, mem_inN]
    have h2 : inN Drev v = outN D v := by ext z; simp [Drev, mem_outN, mem_inN]
    rw [h1, h2, hbal v]
  let Srev : Finset (V × V) := S.image Prod.swap
  have hSrev_arc : ∀ e ∈ Srev, Drev e.1 e.2 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hSarc p hp
  have h := balanced_S_weighted_avg_cut_ge Drev hDrev w hw hbal_rev Srev hSrev_arc
  dsimp only at h
  have hXrev : ∀ v : V, (Finset.univ.filter fun u : V => (v, u) ∈ Srev) =
      Finset.univ.filter fun u : V => (u, v) ∈ S := fun v => by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Srev, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hpv⟩; cases p; simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hpv; rcases hpv with ⟨rfl, rfl⟩; exact hp
    · intro hmem; exact ⟨(u, v), hmem, rfl⟩
  have hS1 : (∑ e ∈ Srev, w e.1 * w e.2) = ∑ e ∈ S, w e.1 * w e.2 := by
    rw [Finset.sum_image (fun a _ b _ hab => Prod.swap_injective hab)]
    refine Finset.sum_congr rfl fun e _ => mul_comm _ _
  have hS2 : (∑ v ∈ Finset.univ.filter (fun v : V => (Finset.univ.filter fun u : V => (v, u) ∈ Srev).Nonempty), w v ^ 2) =
      ∑ v ∈ Finset.univ.filter (fun v : V => (Finset.univ.filter fun u : V => (u, v) ∈ S).Nonempty), w v ^ 2 :=
    Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hXrev v]) fun _ _ => rfl
  have hS3 : (∑ e ∈ Srev, w e.1 * w e.2 *
      (((∑ b ∈ outN Drev e.2 \ outN Drev e.1, w b) + (∑ a ∈ inN Drev e.1 \ inN Drev e.2, w a)) /
        ∑ u ∈ Finset.univ.filter (fun u : V => (e.1, u) ∈ Srev), w u)) =
      ∑ e ∈ S, w e.1 * w e.2 *
        (((∑ b ∈ outN D e.2 \ outN D e.1, w b) + (∑ a ∈ inN D e.1 \ inN D e.2, w a)) /
          ∑ u ∈ Finset.univ.filter (fun u : V => (u, e.2) ∈ S), w u) := by
    rw [Finset.sum_image (fun a _ b _ hab => Prod.swap_injective hab)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : outN Drev e.1 \ outN Drev e.2 = inN D e.1 \ inN D e.2 := by ext z; simp [Drev, mem_outN, mem_inN]
    have h2 : inN Drev e.2 \ inN Drev e.1 = outN D e.2 \ outN D e.1 := by ext z; simp [Drev, mem_outN, mem_inN]
    simp only [Prod.fst_swap, Prod.snd_swap, h1, h2, hXrev e.2]; ring
  rw [hS1, hS2, hS3] at h; exact h

/-- **Exact Forward & Backward Normalized Neighborhood Upper Bounds (Universal — All `D`, `w > 0`, `S ⊆ F(D)`):**
    Writing `Fwd(S)` and `Bwd(S)` for the forward/backward non-edge second-neighborhood hits of `S`:
    1. `∑_{(u,v) ∈ S} w_u w_v (f_w(u,v) / s(u)) ≤ w(Fwd(S))`,
    2. `∑_{(u,v) ∈ S} w_u w_v (g_w(u,v) / t(v)) ≤ w(Bwd(S))`. -/
theorem freeArc_fwd_bwd_weighted_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D) :
    let X : V → Finset V := fun u => Finset.univ.filter fun v : V => (u, v) ∈ S
    let Y : V → Finset V := fun v => Finset.univ.filter fun u : V => (u, v) ∈ S
    let s : V → ℝ := fun u => ∑ v ∈ X u, w v
    let t : V → ℝ := fun v => ∑ u ∈ Y v, w u
    let Fwd : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, p.1 = e.1 ∧ D e.2 p.2
    let Bwd : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, p.2 = e.2 ∧ D p.1 e.1
    (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2 \ outN D e.1, w b) / s e.1)) ≤ (∑ p ∈ Fwd, w p.1 * w p.2) ∧
    (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1 \ inN D e.2, w a) / t e.2)) ≤ (∑ p ∈ Bwd, w p.1 * w p.2) := by
  classical
  dsimp only
  let X : V → Finset V := fun u => Finset.univ.filter fun v : V => (u, v) ∈ S
  let Y : V → Finset V := fun v => Finset.univ.filter fun u : V => (u, v) ∈ S
  let s : V → ℝ := fun u => ∑ v ∈ X u, w v
  let t : V → ℝ := fun v => ∑ u ∈ Y v, w u
  let Fwd : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, p.1 = e.1 ∧ D e.2 p.2
  let Bwd : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, p.2 = e.2 ∧ D p.1 e.1
  constructor
  · have hfwd_u : ∀ u : V,
        (∑ v ∈ X u, w u * w v * ((∑ b ∈ outN D v \ outN D u, w b) / s u)) ≤
          w u * ∑ p ∈ Fwd.filter (fun p => p.1 = u), w p.2 := by
      intro u
      by_cases hXe : X u = ∅
      · rw [hXe, Finset.sum_empty]
        exact mul_nonneg (hw u).le (Finset.sum_nonneg fun p _ => (hw p.2).le)
      · have hXne : (X u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
        have hsu_pos : 0 < s u := Finset.sum_pos (fun v _ => hw v) hXne
        let Nu : Finset V := (X u).biUnion fun v => outN D v \ outN D u
        have hNu_sub : Nu.image (fun b => (u, b)) ⊆ Fwd.filter (fun p => p.1 = u) := by
          intro p hp
          obtain ⟨b, hbNu, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨v, hvX, hbv⟩ := Finset.mem_biUnion.mp hbNu
          have huvS : (u, v) ∈ S := (Finset.mem_filter.mp hvX).2
          have huv_free := hSsub huvS
          have hDuv : D u v := (Finset.mem_filter.mp (Finset.mem_filter.mp huv_free).1).2
          obtain ⟨hb_out, hb_not⟩ := Finset.mem_sdiff.mp hbv
          have hDvb : D v b := mem_outN.mp hb_out
          have hne : b ≠ u := fun h => hD.2 u v hDuv (h ▸ hDvb)
          have hbip : (u, b) ∈ bipArcN D u v :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mem_exactSecondN.mpr ⟨hne, fun h => hb_not (mem_outN.mpr h), ⟨v, hDuv, hDvb⟩⟩⟩, Or.inl ⟨rfl, hDvb⟩⟩
          have hneN2 := freeArc_bipN_subset_nonEdge D huv_free hbip
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hneN2, ⟨(u, v), huvS, rfl, hDvb⟩⟩, rfl⟩
        have hNu_le : (∑ b ∈ Nu, w b) ≤ ∑ p ∈ Fwd.filter (fun p => p.1 = u), w p.2 := by
          have himg : (∑ b ∈ Nu, w b) = ∑ p ∈ Nu.image (fun b => (u, b)), w p.2 := by
            rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
          rw [himg]; exact Finset.sum_le_sum_of_subset_of_nonneg hNu_sub fun p _ _ => (hw p.2).le
        have hinner : (∑ v ∈ X u, w v * ∑ b ∈ outN D v \ outN D u, w b) ≤ s u * ∑ b ∈ Nu, w b := by
          have hle : ∀ v ∈ X u, w v * ∑ b ∈ outN D v \ outN D u, w b ≤ w v * ∑ b ∈ Nu, w b := fun v hv =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := w)
              (Finset.subset_biUnion_of_mem (fun x => outN D x \ outN D u) hv) fun b _ _ => (hw b).le) (hw v).le
          calc (∑ v ∈ X u, w v * ∑ b ∈ outN D v \ outN D u, w b)
              ≤ ∑ v ∈ X u, w v * ∑ b ∈ Nu, w b := Finset.sum_le_sum hle
            _ = s u * ∑ b ∈ Nu, w b := by rw [← Finset.sum_mul]
        have hrew : (∑ v ∈ X u, w u * w v * ((∑ b ∈ outN D v \ outN D u, w b) / s u)) =
            (w u / s u) * ∑ v ∈ X u, w v * ∑ b ∈ outN D v \ outN D u, w b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [hrew]
        have hmul1 := mul_le_mul_of_nonneg_left hinner (div_nonneg (hw u).le hsu_pos.le)
        have hsimp : (w u / s u) * (s u * ∑ b ∈ Nu, w b) = w u * ∑ b ∈ Nu, w b := by field_simp [hsu_pos.ne']
        have hmul2 := mul_le_mul_of_nonneg_left hNu_le (hw u).le
        linarith only [hmul1, hsimp, hmul2]
    have hL : (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2 \ outN D e.1, w b) / s e.1)) =
        ∑ u : V, ∑ v ∈ X u, w u * w v * ((∑ b ∈ outN D v \ outN D u, w b) / s u) := by
      have h1 : (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2 \ outN D e.1, w b) / s e.1)) =
          ∑ u : V, ∑ v : V, if (u, v) ∈ S then w u * w v * ((∑ b ∈ outN D v \ outN D u, w b) / s u) else 0 := by
        have hprod := Fintype.sum_prod_type (fun p : V × V =>
          if p ∈ S then w p.1 * w p.2 * ((∑ b ∈ outN D p.2 \ outN D p.1, w b) / s p.1) else 0)
        rw [← hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1]; refine Finset.sum_congr rfl fun u _ => by dsimp only [X]; rw [Finset.sum_filter]
    have hR : (∑ u : V, w u * ∑ p ∈ Fwd.filter (fun p => p.1 = u), w p.2) = ∑ p ∈ Fwd, w p.1 * w p.2 := by
      have h1 : (∑ u : V, w u * ∑ p ∈ Fwd.filter (fun p => p.1 = u), w p.2) =
          ∑ u : V, ∑ p ∈ Fwd, if p.1 = u then w p.1 * w p.2 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => by split_ifs with hp <;> simp [hp]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_ite_eq Finset.univ p.1 (fun _ => w p.1 * w p.2), ite_eq_left (Finset.mem_univ _)]
    rw [hL, ← hR]; exact Finset.sum_le_sum fun u _ => hfwd_u u
  · have hbwd_v : ∀ v : V,
        (∑ u ∈ Y v, w u * w v * ((∑ a ∈ inN D u \ inN D v, w a) / t v)) ≤
          w v * ∑ p ∈ Bwd.filter (fun p => p.2 = v), w p.1 := by
      intro v
      by_cases hYe : Y v = ∅
      · rw [hYe, Finset.sum_empty]
        exact mul_nonneg (hw v).le (Finset.sum_nonneg fun p _ => (hw p.1).le)
      · have hYne : (Y v).Nonempty := Finset.nonempty_iff_ne_empty.mpr hYe
        have htv_pos : 0 < t v := Finset.sum_pos (fun u _ => hw u) hYne
        let Mv : Finset V := (Y v).biUnion fun u => inN D u \ inN D v
        have hMv_sub : Mv.image (fun a => (a, v)) ⊆ Bwd.filter (fun p => p.2 = v) := by
          intro p hp
          obtain ⟨a, haMv, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨u, huY, hau⟩ := Finset.mem_biUnion.mp haMv
          have huvS : (u, v) ∈ S := (Finset.mem_filter.mp huY).2
          have huv_free := hSsub huvS
          have hDuv : D u v := (Finset.mem_filter.mp (Finset.mem_filter.mp huv_free).1).2
          obtain ⟨ha_in, ha_not⟩ := Finset.mem_sdiff.mp hau
          have hDau : D a u := mem_inN.mp ha_in
          have hne : v ≠ a := fun h => hD.2 u v hDuv (h ▸ hDau)
          have hbip : (a, v) ∈ bipArcN D u v :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mem_exactSecondN.mpr ⟨hne, fun h => ha_not (mem_inN.mpr h), ⟨u, hDau, hDuv⟩⟩⟩, Or.inr ⟨rfl, hDau⟩⟩
          have hneN2 := freeArc_bipN_subset_nonEdge D huv_free hbip
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hneN2, ⟨(u, v), huvS, rfl, hDau⟩⟩, rfl⟩
        have hMv_le : (∑ a ∈ Mv, w a) ≤ ∑ p ∈ Bwd.filter (fun p => p.2 = v), w p.1 := by
          have himg : (∑ a ∈ Mv, w a) = ∑ p ∈ Mv.image (fun a => (a, v)), w p.1 := by
            rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
          rw [himg]; exact Finset.sum_le_sum_of_subset_of_nonneg hMv_sub fun p _ _ => (hw p.1).le
        have hinner : (∑ u ∈ Y v, w u * ∑ a ∈ inN D u \ inN D v, w a) ≤ t v * ∑ a ∈ Mv, w a := by
          have hle : ∀ u ∈ Y v, w u * ∑ a ∈ inN D u \ inN D v, w a ≤ w u * ∑ a ∈ Mv, w a := fun u hu =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := w)
              (Finset.subset_biUnion_of_mem (fun x => inN D x \ inN D v) hu) fun a _ _ => (hw a).le) (hw u).le
          calc (∑ u ∈ Y v, w u * ∑ a ∈ inN D u \ inN D v, w a)
              ≤ ∑ u ∈ Y v, w u * ∑ a ∈ Mv, w a := Finset.sum_le_sum hle
            _ = t v * ∑ a ∈ Mv, w a := by rw [← Finset.sum_mul]
        have hrew : (∑ u ∈ Y v, w u * w v * ((∑ a ∈ inN D u \ inN D v, w a) / t v)) =
            (w v / t v) * ∑ u ∈ Y v, w u * ∑ a ∈ inN D u \ inN D v, w a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        rw [hrew]
        have hmul1 := mul_le_mul_of_nonneg_left hinner (div_nonneg (hw v).le htv_pos.le)
        have hsimp : (w v / t v) * (t v * ∑ a ∈ Mv, w a) = w v * ∑ a ∈ Mv, w a := by field_simp [htv_pos.ne']
        have hmul2 := mul_le_mul_of_nonneg_left hMv_le (hw v).le
        linarith only [hmul1, hsimp, hmul2]
    have hL : (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1 \ inN D e.2, w a) / t e.2)) =
        ∑ v : V, ∑ u ∈ Y v, w u * w v * ((∑ a ∈ inN D u \ inN D v, w a) / t v) := by
      have h1 : (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1 \ inN D e.2, w a) / t e.2)) =
          ∑ u : V, ∑ v : V, if (u, v) ∈ S then w u * w v * ((∑ a ∈ inN D u \ inN D v, w a) / t v) else 0 := by
        have hprod := Fintype.sum_prod_type (fun p : V × V =>
          if p ∈ S then w p.1 * w p.2 * ((∑ a ∈ inN D p.1 \ inN D p.2, w a) / t p.2) else 0)
        rw [← hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by dsimp only [Y]; rw [Finset.sum_filter]
    have hR : (∑ v : V, w v * ∑ p ∈ Bwd.filter (fun p => p.2 = v), w p.1) = ∑ p ∈ Bwd, w p.1 * w p.2 := by
      have h1 : (∑ v : V, w v * ∑ p ∈ Bwd.filter (fun p => p.2 = v), w p.1) =
          ∑ v : V, ∑ p ∈ Bwd, if p.2 = v then w p.1 * w p.2 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => by split_ifs with hp <;> simp [hp, mul_comm]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_ite_eq Finset.univ p.2 (fun _ => w p.1 * w p.2), ite_eq_left (Finset.mem_univ _)]
    rw [hL, ← hR]; exact Finset.sum_le_sum fun v _ => hbwd_v v

/-- **Theorem 7.9(b) (Mixed Transitive-Triangle + Diamond Weighted `CONJ B-FREE` Closure for Disjoint-Hit One-Sided Cuts):**
    In ANY `w`-balanced oriented `(D, w)` and ANY `S ⊆ F(D)` whose forward and backward hit sets are
    disjoint (`Fwd(S) ∩ Bwd(S) = ∅`, e.g., any cut `S ⊆ E(A, B)` with `A ∩ B = ∅`) and whose
    endpoint cut weights are uniformly ordered (`∀ e ∈ S, t(e.2) ≤ s(e.1)` OR `∀ e ∈ S, s(e.1) ≤ t(e.2)`),
    FULL weighted `CONJ B-FREE` holds (with arbitrary transitive triangles AND arbitrary non-edge diamonds!):
    `w(S) ≤ w(N_{B_free}(S))`. -/
theorem balanced_disjoint_fb_onesided_bipartite_hall_weighted {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hD : IsOrientedRel D)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (hbal : ∀ v : V, (∑ z ∈ outN D v, w z) = ∑ z ∈ inN D v, w z)
    (S : Finset (V × V)) (hSsub : S ⊆ freeArcPairs D)
    (hdisj : Disjoint
      ((nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, p.1 = e.1 ∧ D e.2 p.2)
      ((nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, p.2 = e.2 ∧ D p.1 e.1))
    (hside :
      (∀ e ∈ S, (∑ u ∈ Finset.univ.filter (fun u : V => (u, e.2) ∈ S), w u) ≤
        ∑ v ∈ Finset.univ.filter (fun v : V => (e.1, v) ∈ S), w v) ∨
      (∀ e ∈ S, (∑ v ∈ Finset.univ.filter (fun v : V => (e.1, v) ∈ S), w v) ≤
        ∑ u ∈ Finset.univ.filter (fun u : V => (u, e.2) ∈ S), w u)) :
    (∑ e ∈ S, w e.1 * w e.2) ≤
      ∑ p ∈ (nonEdgeN2Pairs D).filter (fun p => ∃ e ∈ S, bipAdj D e p), w p.1 * w p.2 := by
  classical
  let X : V → Finset V := fun u => Finset.univ.filter fun v : V => (u, v) ∈ S
  let Y : V → Finset V := fun v => Finset.univ.filter fun u : V => (u, v) ∈ S
  let s : V → ℝ := fun u => ∑ v ∈ X u, w v
  let t : V → ℝ := fun v => ∑ u ∈ Y v, w u
  let Fwd : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, p.1 = e.1 ∧ D e.2 p.2
  let Bwd : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, p.2 = e.2 ∧ D p.1 e.1
  let T : Finset (V × V) := (nonEdgeN2Pairs D).filter fun p => ∃ e ∈ S, bipAdj D e p
  have hSarc : ∀ e ∈ S, D e.1 e.2 := fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp (hSsub he)).1).2
  have hT_eq : T = Fwd ∪ Bwd := by
    ext p
    dsimp only [T, Fwd, Bwd]
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hp, e, he, h1 | h2⟩
      · exact Or.inl ⟨hp, e, he, h1⟩
      · exact Or.inr ⟨hp, e, he, h2⟩
    · rintro (⟨hp, e, he, h1⟩ | ⟨hp, e, he, h2⟩)
      · exact ⟨hp, e, he, Or.inl h1⟩
      · exact ⟨hp, e, he, Or.inr h2⟩
  obtain ⟨hfwd, hbwd⟩ := freeArc_fwd_bwd_weighted_sum_le D hD w hw S hSsub
  dsimp only at hfwd hbwd
  have hT_sum : (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2 \ outN D e.1, w b) / s e.1)) +
      (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1 \ inN D e.2, w a) / t e.2)) ≤
      ∑ p ∈ T, w p.1 * w p.2 := by
    rw [hT_eq, Finset.sum_union hdisj]; linarith only [hfwd, hbwd]
  rcases hside with hts | hst
  · have havg := balanced_S_weighted_avg_cut_ge D hD w hw hbal S hSarc
    dsimp only at havg
    have hsq_nn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : V => (X u).Nonempty), w u ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcmp : (∑ e ∈ S, w e.1 * w e.2 *
        (((∑ b ∈ outN D e.2 \ outN D e.1, w b) + (∑ a ∈ inN D e.1 \ inN D e.2, w a)) / s e.1)) ≤
        (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2 \ outN D e.1, w b) / s e.1)) +
        (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1 \ inN D e.2, w a) / t e.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have htv_pos : 0 < t e.2 := Finset.sum_pos (fun u _ => hw u) ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      have hdiv : (∑ a ∈ inN D e.1 \ inN D e.2, w a) / s e.1 ≤ (∑ a ∈ inN D e.1 \ inN D e.2, w a) / t e.2 :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg fun a _ => (hw a).le) htv_pos (hts e he)
      have hww : 0 ≤ w e.1 * w e.2 := mul_nonneg (hw e.1).le (hw e.2).le
      have hadd : w e.1 * w e.2 * (((∑ b ∈ outN D e.2 \ outN D e.1, w b) + (∑ a ∈ inN D e.1 \ inN D e.2, w a)) / s e.1) =
          w e.1 * w e.2 * ((∑ b ∈ outN D e.2 \ outN D e.1, w b) / s e.1) +
          w e.1 * w e.2 * ((∑ a ∈ inN D e.1 \ inN D e.2, w a) / s e.1) := by ring
      rw [hadd]
      have hmul := mul_le_mul_of_nonneg_left hdiv hww
      linarith only [hmul]
    linarith only [havg, hsq_nn, hcmp, hT_sum]
  · have havg := balanced_S_weighted_avg_cut_in_ge D hD w hw hbal S hSarc
    dsimp only at havg
    have hsq_nn : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v : V => (Y v).Nonempty), w v ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcmp : (∑ e ∈ S, w e.1 * w e.2 *
        (((∑ b ∈ outN D e.2 \ outN D e.1, w b) + (∑ a ∈ inN D e.1 \ inN D e.2, w a)) / t e.2)) ≤
        (∑ e ∈ S, w e.1 * w e.2 * ((∑ b ∈ outN D e.2 \ outN D e.1, w b) / s e.1)) +
        (∑ e ∈ S, w e.1 * w e.2 * ((∑ a ∈ inN D e.1 \ inN D e.2, w a) / t e.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have hsu_pos : 0 < s e.1 := Finset.sum_pos (fun v _ => hw v) ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      have hdiv : (∑ b ∈ outN D e.2 \ outN D e.1, w b) / t e.2 ≤ (∑ b ∈ outN D e.2 \ outN D e.1, w b) / s e.1 :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg fun b _ => (hw b).le) hsu_pos (hst e he)
      have hww : 0 ≤ w e.1 * w e.2 := mul_nonneg (hw e.1).le (hw e.2).le
      have hadd : w e.1 * w e.2 * (((∑ b ∈ outN D e.2 \ outN D e.1, w b) + (∑ a ∈ inN D e.1 \ inN D e.2, w a)) / t e.2) =
          w e.1 * w e.2 * ((∑ b ∈ outN D e.2 \ outN D e.1, w b) / t e.2) +
          w e.1 * w e.2 * ((∑ a ∈ inN D e.1 \ inN D e.2, w a) / t e.2) := by ring
      rw [hadd]
      have hmul := mul_le_mul_of_nonneg_left hdiv hww
      linarith only [hmul]
    linarith only [havg, hsq_nn, hcmp, hT_sum]

end OrientedClosure

end

end LeanCH.DirectCapstone
