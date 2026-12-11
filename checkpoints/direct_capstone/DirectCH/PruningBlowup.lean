import OAI.Combinatorics.SecondNeighborhood.Main
import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions

/-! # Direct Capstone §3: Asymmetric Matrix Pruning, Transitive Blowups, & Exterior Collapse

All-`q` mutations of generic-rank matrix pruning (`BallAdmissible`), black-box
asymmetric `(a, b)` swapped pruning for `q = a + b`, all-radius deletion and
transitive blowup reduction (`BallReduction`, `StrictBallSubsetGrowth`), weighted
`(k, 1)` pruning, and universal two-step exterior collapse (`|W(W(S))| ≤ 2`).
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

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

lemma disjoint_outBall_revOutBall {V : Type*} [Fintype V] {D : V → V → Prop}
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

lemma not_mem_outBall_self {V : Type*} [Fintype V] {D : V → V → Prop}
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


end

end

end LeanCH.DirectCapstone
