/-
  LeanCH/DATG/WeightedEulerianNineEighths.lean
  Stage `§5.26` Modular Leaf Module #1 (Module 33) — Self-Contained `m = 4` Liang–Xu
  Feedback-Arc Ordering, Marked-Neighborhood Count, Selected-Arc Double Counting,
  Doubly `d`-Regular `d < 5n / 18`, and Unconditional All-`n` Weighted-Eulerian `CH(4)`
  `< 9 / 8` Bound (`V49` §1):

  - **Part 1 — Self-Contained `m = 4` Liang–Xu Feedback-Arc Ordering Theorem (`V49` §1.1):**
    `orderedNonadjCount`, `nonadjPairCount`, `backwardArcCount`,
    `qfree4_exists_liang_xu_order`, `qfree4_subset_exists_liang_xu_order`.
  - **Part 2 — Marked-Neighborhood Count on Eulerian `QFree(4)` Digraphs (`V49` §1.1, Eq. 1):**
    `outNbrNonadjSum`, `eulerian_outNbrNonadjSum_rev`,
    `eulerian_qfree4_marked_neighborhood_count`.
  - **Part 3 — Selected-Arc Double Counting (`V49` §1.2, Eqs. 2–5):**
    `eulerian_qfree4_orientation_selection_bounds`,
    `eulerian_qfree4_averaged_selection_bound`.
  - **Part 4 — Low-Degree Correction, Regular `< 5 / 18`, and Weighted-Eulerian `< 9 / 8` (`V49` §§1.3–1.4):**
    `eulerianNineEighthsRho`, `eulerianNineEighthsRho_lt`,
    `four_mul_eulerianNineEighthsRho_lt_nine_eighths`,
    `unweighted_eulerian_qfree4_arcs_lt_rho`,
    `doublyRegular_qfree4_lt_five_eighteenths`,
    `weightedEulerian_qfree4_quad_le_rho`,
    `weightedEulerian_qfree4_nine_eighths_bound`,
    `weightedEulerian_qfree4_nine_eighths_strict_and_diag`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.TournamentFlagAndHodge

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.26A. `m = 4` Liang–Xu Ordering, Marked-Neighborhood Count,
            Regular `d < 5n / 18`, and Weighted-Eulerian `CH(4)` `< 9 / 8`
    ========================================================================== -/

/-! ### Part 1 — Self-Contained `m = 4` Liang–Xu Feedback-Arc Ordering Theorem -/

/-- Twice the number of unordered nonadjacent pairs inside `X ⊆ Fin n`. -/
def orderedNonadjCount {n : ℕ} (D : OrientedDigraph n) (X : Finset (Fin n)) : ℕ :=
  ∑ u ∈ X, ∑ v ∈ X, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0

/-- Number of unordered nonadjacent pairs inside `X ⊆ Fin n`. -/
def nonadjPairCount {n : ℕ} (D : OrientedDigraph n) (X : Finset (Fin n)) : ℕ :=
  ∑ u ∈ X, ∑ v ∈ X, if u.val < v.val ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0

lemma two_mul_nonadjPairCount {n : ℕ} (D : OrientedDigraph n) (X : Finset (Fin n)) :
    2 * nonadjPairCount D X = orderedNonadjCount D X := by
  unfold nonadjPairCount orderedNonadjCount
  have hswap :
      (∑ u ∈ X, ∑ v ∈ X, if u.val < v.val ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
      (∑ u ∈ X, ∑ v ∈ X, if v.val < u.val ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : v.val < u.val <;> by_cases h2 : D.adj u v = false <;>
      by_cases h3 : D.adj v u = false <;> simp [h1, h2, h3]
  have htwo : 2 * (∑ u ∈ X, ∑ v ∈ X, if u.val < v.val ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
      (∑ u ∈ X, ∑ v ∈ X, if u.val < v.val ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) +
      (∑ u ∈ X, ∑ v ∈ X, if v.val < u.val ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) := by
    rw [two_mul, ← hswap]
  rw [htwo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy u.val v.val with hlt | heq | hgt
  · have hne : u ≠ v := fun h => by rw [h] at hlt; omega
    have hnot : ¬v.val < u.val := by omega
    by_cases ha : D.adj u v = false ∧ D.adj v u = false <;> simp [hlt, hne, hnot, ha]
  · have hEq : u = v := Fin.ext heq
    subst hEq; simp
  · have hne : u ≠ v := fun h => by rw [h] at hgt; omega
    have hnot : ¬u.val < v.val := by omega
    by_cases ha : D.adj u v = false ∧ D.adj v u = false <;> simp [hgt, hne, hnot, ha]

/-- Number of backward arcs of `D` with respect to a linear ordering `pos : Equiv.Perm (Fin n)`
    (arcs `u → v` with `pos v < pos u`). -/
def backwardArcCount {n : ℕ} (D : OrientedDigraph n) (pos : Equiv.Perm (Fin n)) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0

/-- Helper: across any bipartition `(L, R)` of `Fin n`, counting crossing backward arcs `R → L`
    and crossing nonadjacent pairs between `L` and `R` decomposes linear orders cleanly. -/
private def cutBackCost {n : ℕ} (D : OrientedDigraph n) (L : Finset (Fin n)) : ℕ :=
  ∑ u ∈ Lᶜ, ∑ v ∈ L, if D.adj u v = true then 1 else 0

private def cutCrossGaps {n : ℕ} (D : OrientedDigraph n) (L : Finset (Fin n)) : ℕ :=
  ∑ u ∈ L, ∑ v ∈ Lᶜ, if D.adj u v = false ∧ D.adj v u = false then 1 else 0

/-- Open forward 2-ball `B_2^+(v)` of a vertex `v` in `D`. -/
private def openTwoOutBall {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => D.cumBall 2 v x = true

/-- Open backward 2-ball `B_2^-(v)` of a vertex `v` in `D`. -/
private def openTwoInBall {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => D.cumBall 2 x v = true

private lemma mem_openTwoOutBall {n : ℕ} {D : OrientedDigraph n} {v x : Fin n} :
    x ∈ openTwoOutBall D v ↔ D.adj v x = true ∨ ∃ w, D.adj v w = true ∧ D.adj w x = true := by
  simp only [openTwoOutBall, Finset.mem_filter, Finset.mem_univ, true_and,
    D.cumBall_two_eq_true_iff]
  constructor
  · rintro (h | ⟨w, hvw, z, hwz, hzx⟩)
    · exact Or.inl h
    · change z = x at hzx; subst hzx; exact Or.inr ⟨w, hvw, hwz⟩
  · rintro (h | ⟨w, hvw, hwx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hvw, x, hwx, rfl⟩

private lemma mem_openTwoInBall {n : ℕ} {D : OrientedDigraph n} {v x : Fin n} :
    x ∈ openTwoInBall D v ↔ D.adj x v = true ∨ ∃ w, D.adj x w = true ∧ D.adj w v = true := by
  simp only [openTwoInBall, Finset.mem_filter, Finset.mem_univ, true_and,
    D.cumBall_two_eq_true_iff]
  constructor
  · rintro (h | ⟨w, hxw, z, hwz, hzv⟩)
    · exact Or.inl h
    · change z = v at hzv; subst hzv; exact Or.inr ⟨w, hxw, hwz⟩
  · rintro (h | ⟨w, hxw, hwv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hxw, v, hwv, rfl⟩

private lemma self_notMem_openTwoOutBall {n : ℕ} {D : OrientedDigraph n} (v : Fin n) :
    v ∉ openTwoOutBall D v := by
  rw [mem_openTwoOutBall]; rintro (h | ⟨w, hvw, hwv⟩)
  · rw [D.irrefl] at h; cases h
  · rw [D.antisymm v w hvw] at hwv; cases hwv

private lemma self_notMem_openTwoInBall {n : ℕ} {D : OrientedDigraph n} (v : Fin n) :
    v ∉ openTwoInBall D v := by
  rw [mem_openTwoInBall]; rintro (h | ⟨w, hvw, hwv⟩)
  · rw [D.irrefl] at h; cases h
  · rw [D.antisymm v w hvw] at hwv; cases hwv

/-- Forward-to-backward charging inequality on any `QFree(4)` digraph (`V49` §1.1):
    `2 * ∑_v cost^+(v) ≤ ∑_r crossGaps^-(r)`. -/
private lemma qfree4_forward_cut_charge {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    2 * ∑ v : Fin n, cutBackCost D (openTwoOutBall D v)ᶜ ≤
      ∑ r : Fin n, cutCrossGaps D (openTwoInBall D r) := by
  let T : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun p =>
      p.2.1 ∈ openTwoOutBall D p.1 ∧ p.2.2 ∉ openTwoOutBall D p.1 ∧ D.adj p.2.1 p.2.2 = true
  let G : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun q =>
      q.2.1 ∈ openTwoInBall D q.1 ∧ q.2.2 ∉ openTwoInBall D q.1 ∧
      D.adj q.2.1 q.2.2 = false ∧ D.adj q.2.2 q.2.1 = false
  have hT_card : T.card = ∑ v : Fin n, cutBackCost D (openTwoOutBall D v)ᶜ := by
    have h1 : T.card = ∑ v : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if y ∈ openTwoOutBall D v ∧ z ∉ openTwoOutBall D v ∧ D.adj y z = true then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_prod_type]
    rw [h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold cutBackCost
    rw [compl_compl]
    calc ∑ y : Fin n, ∑ z : Fin n,
            (if y ∈ openTwoOutBall D v ∧ z ∉ openTwoOutBall D v ∧ D.adj y z = true then 1 else 0)
        = ∑ y : Fin n, if y ∈ openTwoOutBall D v then
            ∑ z : Fin n, (if z ∉ openTwoOutBall D v ∧ D.adj y z = true then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun y _ => by
                by_cases hy : y ∈ openTwoOutBall D v <;> simp [hy]
      _ = ∑ y ∈ openTwoOutBall D v, ∑ z : Fin n,
            (if z ∉ openTwoOutBall D v ∧ D.adj y z = true then 1 else 0) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ y ∈ openTwoOutBall D v, ∑ z : Fin n,
            if z ∈ (openTwoOutBall D v)ᶜ then (if D.adj y z = true then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
                by_cases hz : z ∈ openTwoOutBall D v <;> simp [hz]
      _ = ∑ y ∈ openTwoOutBall D v, ∑ z ∈ (openTwoOutBall D v)ᶜ,
            (if D.adj y z = true then 1 else 0) :=
              Finset.sum_congr rfl fun y _ => by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hG_card : G.card = ∑ r : Fin n, cutCrossGaps D (openTwoInBall D r) := by
    have h1 : G.card = ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        if a ∈ openTwoInBall D r ∧ b ∉ openTwoInBall D r ∧
          D.adj a b = false ∧ D.adj b a = false then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold cutCrossGaps
    calc ∑ a : Fin n, ∑ b : Fin n,
            (if a ∈ openTwoInBall D r ∧ b ∉ openTwoInBall D r ∧
              D.adj a b = false ∧ D.adj b a = false then 1 else 0)
        = ∑ a : Fin n, if a ∈ openTwoInBall D r then
            ∑ b : Fin n, (if b ∉ openTwoInBall D r ∧ D.adj a b = false ∧ D.adj b a = false then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun a _ => by
                by_cases ha : a ∈ openTwoInBall D r <;> simp [ha]
      _ = ∑ a ∈ openTwoInBall D r, ∑ b : Fin n,
            (if b ∉ openTwoInBall D r ∧ D.adj a b = false ∧ D.adj b a = false then 1 else 0) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ a ∈ openTwoInBall D r, ∑ b : Fin n,
            if b ∈ (openTwoInBall D r)ᶜ then (if D.adj a b = false ∧ D.adj b a = false then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                by_cases hb : b ∈ openTwoInBall D r <;> simp [hb]
      _ = ∑ a ∈ openTwoInBall D r, ∑ b ∈ (openTwoInBall D r)ᶜ,
            (if D.adj a b = false ∧ D.adj b a = false then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Two injective maps `f₁, f₂ : T → G` with disjoint images!
  let f1 : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun p => (p.2.1, p.1, p.2.2)
  let f2 : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun p => (p.2.2, p.2.1, p.1)
  have hT_props : ∀ p ∈ T,
      D.adj p.1 p.2.1 = false ∧
      (∃ w, D.adj p.1 w = true ∧ D.adj w p.2.1 = true) ∧
      D.adj p.2.1 p.1 = false ∧
      D.adj p.1 p.2.2 = false ∧
      D.adj p.2.2 p.1 = false := by
    intro ⟨v, y, z⟩ hp
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hy, hz, hyz⟩
    have hvy_false : D.adj v y = false := Bool.eq_false_iff.mpr fun hvy =>
      hz (mem_openTwoOutBall.mpr (Or.inr ⟨y, hvy, hyz⟩))
    have hvwy : ∃ w, D.adj v w = true ∧ D.adj w y = true := by
      rcases mem_openTwoOutBall.mp hy with h1 | h2
      · rw [hvy_false] at h1; cases h1
      · exact h2
    obtain ⟨w, hvw, hwy⟩ := hvwy
    have hyv_false : D.adj y v = false := Bool.eq_false_iff.mpr fun hyv =>
      hfree ⟨3, by omega, by omega, v, w, hvw, y, hwy, v, hyv, rfl⟩
    have hvz_false : D.adj v z = false := Bool.eq_false_iff.mpr fun hvz =>
      hz (mem_openTwoOutBall.mpr (Or.inl hvz))
    have hzv_false : D.adj z v = false := Bool.eq_false_iff.mpr fun hzv =>
      hfree ⟨4, by omega, by omega, v, w, hvw, y, hwy, z, hyz, v, hzv, rfl⟩
    exact ⟨hvy_false, ⟨w, hvw, hwy⟩, hyv_false, hvz_false, hzv_false⟩
  have hf1_mem : ∀ p ∈ T, f1 p ∈ G := by
    intro ⟨v, y, z⟩ hp
    obtain ⟨_, ⟨w, hvw, hwy⟩, _, hvz, hzv⟩ := hT_props (v, y, z) hp
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨_, _, hyz⟩
    simp only [G, f1, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨mem_openTwoInBall.mpr (Or.inr ⟨w, hvw, hwy⟩), ?_, hvz, hzv⟩
    intro hz_in
    rcases mem_openTwoInBall.mp hz_in with hzy | ⟨t, hzt, hty⟩
    · rw [D.antisymm y z hyz] at hzy; cases hzy
    · exact hfree ⟨3, by omega, by omega, y, z, hyz, t, hzt, y, hty, rfl⟩
  have hf2_mem : ∀ p ∈ T, f2 p ∈ G := by
    intro ⟨v, y, z⟩ hp
    obtain ⟨hvy, _, hyv, _, _⟩ := hT_props (v, y, z) hp
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨_, hz, hyz⟩
    simp only [G, f2, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨mem_openTwoInBall.mpr (Or.inl hyz), ?_, hyv, hvy⟩
    intro hv_in
    rcases mem_openTwoInBall.mp hv_in with hvz | ⟨t, hvt, htz⟩
    · exact hz (mem_openTwoOutBall.mpr (Or.inl hvz))
    · exact hz (mem_openTwoOutBall.mpr (Or.inr ⟨t, hvt, htz⟩))
  have hf1_inj : Function.Injective f1 := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h => by
    simp only [f1, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hf2_inj : Function.Injective f2 := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h => by
    simp only [f2, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hdisj : Disjoint (T.image f1) (T.image f2) := by
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨p2, hp2, heq⟩ := Finset.mem_image.mp hq2
    have hyz1 : D.adj p1.2.1 p1.2.2 = true := (Finset.mem_filter.mp hp1).2.2.2
    have hzv2 : D.adj p2.2.2 p2.1 = false := (hT_props p2 hp2).2.2.2.2
    have h1 : p2.2.2 = p1.2.1 := congrArg Prod.fst heq
    have h2 : p2.1 = p1.2.2 := congrArg (fun x => x.2.2) heq
    rw [h1, h2] at hzv2
    rw [hyz1] at hzv2; cases hzv2
  have hsub : T.image f1 ∪ T.image f2 ⊆ G :=
    Finset.union_subset (Finset.image_subset_iff.mpr hf1_mem) (Finset.image_subset_iff.mpr hf2_mem)
  have hcard : 2 * T.card ≤ G.card := by
    calc 2 * T.card = (T.image f1).card + (T.image f2).card := by
            rw [Finset.card_image_of_injective T hf1_inj, Finset.card_image_of_injective T hf2_inj]; omega
      _ = (T.image f1 ∪ T.image f2).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ G.card := Finset.card_le_card hsub
  rw [hT_card, hG_card] at hcard; exact hcard

private lemma rev_not_hasDirectedCycleLe {n q : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe q) : ¬D.rev.hasDirectedCycleLe q := by
  have hwalk : ∀ (k : ℕ) (u v : Fin n), D.rev.hasWalk k u v → D.hasWalk k v u := by
    intro k
    induction k with
    | zero => intro u v h; exact h.symm
    | succ k ih =>
        intro u v ⟨w, huw, hwv⟩
        exact D.hasWalk_trans (ih w v hwv) ⟨u, huw, rfl⟩
  rintro ⟨k, hk1, hkq, u, hu⟩
  exact hfree ⟨k, hk1, hkq, u, hwalk k u u hu⟩

private lemma openTwoOutBall_rev {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    openTwoOutBall D.rev v = openTwoInBall D v := by
  ext x; rw [mem_openTwoOutBall, mem_openTwoInBall]
  constructor
  · rintro (h | ⟨w, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, h2, h1⟩
  · rintro (h | ⟨w, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, h2, h1⟩

private lemma openTwoInBall_rev {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    openTwoInBall D.rev v = openTwoOutBall D v := by
  ext x; rw [mem_openTwoInBall, mem_openTwoOutBall]
  constructor
  · rintro (h | ⟨w, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, h2, h1⟩
  · rintro (h | ⟨w, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, h2, h1⟩

private lemma cutBackCost_rev {n : ℕ} (D : OrientedDigraph n) (L : Finset (Fin n)) :
    cutBackCost D.rev Lᶜ = cutBackCost D L := by
  unfold cutBackCost
  rw [compl_compl, Finset.sum_comm]
  rfl

private lemma cutCrossGaps_rev {n : ℕ} (D : OrientedDigraph n) (L : Finset (Fin n)) :
    cutCrossGaps D.rev L = cutCrossGaps D Lᶜ := by
  unfold cutCrossGaps
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  dsimp only [OrientedDigraph.rev]
  by_cases h1 : D.adj u v = false <;> by_cases h2 : D.adj v u = false <;> simp [h1, h2]

/-- Helper: pasting linear orders across a bipartition `(L, Lᶜ)`. -/
private lemma paste_linear_order_cut {n : ℕ} (D : OrientedDigraph n)
    (L : Finset (Fin n))
    (hL_ord : let eL : Fin L.card ≃ L := L.equivFin.symm
              ∃ posL : Equiv.Perm (Fin L.card),
                2 * backwardArcCount (inducedDigraph D fun i => (eL i).1) posL ≤
                  nonadjPairCount (inducedDigraph D fun i => (eL i).1) Finset.univ)
    (hR_ord : let R : Finset (Fin n) := Lᶜ
              let eR : Fin R.card ≃ R := R.equivFin.symm
              ∃ posR : Equiv.Perm (Fin R.card),
                2 * backwardArcCount (inducedDigraph D fun i => (eR i).1) posR ≤
                  nonadjPairCount (inducedDigraph D fun i => (eR i).1) Finset.univ)
    (hcut : 2 * cutBackCost D L ≤ cutCrossGaps D L) :
    ∃ pos : Equiv.Perm (Fin n), 2 * backwardArcCount D pos ≤ nonadjPairCount D Finset.univ := by
  classical
  let R : Finset (Fin n) := Lᶜ
  let eL : Fin L.card ≃ L := L.equivFin.symm
  let eR : Fin R.card ≃ R := R.equivFin.symm
  obtain ⟨posL, hL⟩ := hL_ord
  obtain ⟨posR, hR⟩ := hR_ord
  have hcard_sum : L.card + R.card = n := by
    dsimp [R]; rw [Finset.card_add_card_compl, Fintype.card_fin]
  let eSplit : Fin n ≃ L ⊕ R :=
    { toFun := fun x => if hx : x ∈ L then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun x => by by_cases hx : x ∈ L <;> simp [hx]
      right_inv := fun s => by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · simp [Finset.mem_compl.mp hx] }
  let eFin : Fin L.card ⊕ Fin R.card ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hcard_sum)
  let pos : Equiv.Perm (Fin n) :=
    eSplit.trans ((eL.symm.trans posL).sumCongr (eR.symm.trans posR)) |>.trans eFin
  have hpos_L : ∀ (x : Fin n) (hx : x ∈ L),
      (pos x).val = (posL (eL.symm ⟨x, hx⟩)).val := fun x hx => by
    simp [pos, eSplit, eFin, hx]
  have hpos_R : ∀ (x : Fin n) (hx : x ∈ R),
      (pos x).val = L.card + (posR (eR.symm ⟨x, hx⟩)).val := fun x hx => by
    have hnot : x ∉ L := Finset.mem_compl.mp hx
    simp [pos, eSplit, eFin, hnot]
  -- Decompose `backwardArcCount D pos` into L→L, R→R, R→L (L→R has 0 backward arcs).
  have hback : backwardArcCount D pos =
      backwardArcCount (inducedDigraph D fun i => (eL i).1) posL +
      backwardArcCount (inducedDigraph D fun i => (eR i).1) posR +
      cutBackCost D L := by
    have hsplit : ∀ f : Fin n → Fin n → ℕ,
        (∑ u : Fin n, ∑ v : Fin n, f u v) =
          (∑ u ∈ L, ∑ v ∈ L, f u v) + (∑ u ∈ L, ∑ v ∈ R, f u v) +
          (∑ u ∈ R, ∑ v ∈ L, f u v) + (∑ u ∈ R, ∑ v ∈ R, f u v) := fun f => by
      have h1 : ∀ u, ∑ v : Fin n, f u v = (∑ v ∈ L, f u v) + ∑ v ∈ R, f u v := fun u =>
        (Finset.sum_add_sum_compl L (f u)).symm
      simp_rw [h1, Finset.sum_add_distrib]
      have h2 := (Finset.sum_add_sum_compl L (fun u => ∑ v ∈ L, f u v)).symm
      have h3 := (Finset.sum_add_sum_compl L (fun u => ∑ v ∈ R, f u v)).symm
      dsimp only [R] at *
      omega
    unfold backwardArcCount
    rw [hsplit]
    have hLR : ∑ u ∈ L, ∑ v ∈ R, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
        have hnot : ¬(pos v).val < (pos u).val := by
          rw [hpos_L u hu, hpos_R v hv]
          have := (posL (eL.symm ⟨u, hu⟩)).isLt; omega
        simp [hnot]
    have hRL : ∑ u ∈ R, ∑ v ∈ L, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) =
        cutBackCost D L :=
      Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
        have hlt : (pos v).val < (pos u).val := by
          rw [hpos_L v hv, hpos_R u hu]
          have := (posL (eL.symm ⟨v, hv⟩)).isLt; omega
        simp [hlt]
    have hLL : ∑ u ∈ L, ∑ v ∈ L, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) =
        ∑ i : Fin L.card, ∑ j : Fin L.card,
          if (inducedDigraph D fun k => (eL k).1).adj i j = true ∧ (posL j).val < (posL i).val then 1 else 0 := by
      calc ∑ u ∈ L, ∑ v ∈ L, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0)
          = ∑ u : L, ∑ v : L, (if D.adj u.1 v.1 = true ∧ (pos v.1).val < (pos u.1).val then 1 else 0) := by
              rw [← Finset.sum_coe_sort L]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort L _).symm
        _ = ∑ i : Fin L.card, ∑ j : Fin L.card,
              (if D.adj (eL i).1 (eL j).1 = true ∧ (pos (eL j).1).val < (pos (eL i).1).val then 1 else 0) := by
              rw [← Equiv.sum_comp eL]; exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp eL _).symm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hpos_L (eL i).1 (eL i).2, hpos_L (eL j).1 (eL j).2,
                Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
    have hRR : ∑ u ∈ R, ∑ v ∈ R, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) =
        ∑ i : Fin R.card, ∑ j : Fin R.card,
          if (inducedDigraph D fun k => (eR k).1).adj i j = true ∧ (posR j).val < (posR i).val then 1 else 0 := by
      calc ∑ u ∈ R, ∑ v ∈ R, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0)
          = ∑ u : R, ∑ v : R, (if D.adj u.1 v.1 = true ∧ (pos v.1).val < (pos u.1).val then 1 else 0) := by
              rw [← Finset.sum_coe_sort R]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort R _).symm
        _ = ∑ i : Fin R.card, ∑ j : Fin R.card,
              (if D.adj (eR i).1 (eR j).1 = true ∧ (pos (eR j).1).val < (pos (eR i).1).val then 1 else 0) := by
              rw [← Equiv.sum_comp eR]; exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp eR _).symm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hpos_R (eR i).1 (eR i).2, hpos_R (eR j).1 (eR j).2,
                Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              simp only [add_lt_add_iff_left]; rfl
    rw [hLR, hRL, hLL, hRR]; omega
  -- Decompose `orderedNonadjCount D Finset.univ` identically!
  have hgap : nonadjPairCount D Finset.univ =
      nonadjPairCount (inducedDigraph D fun i => (eL i).1) Finset.univ +
      nonadjPairCount (inducedDigraph D fun i => (eR i).1) Finset.univ +
      cutCrossGaps D L := by
    have h2 : 2 * nonadjPairCount D Finset.univ =
        2 * nonadjPairCount (inducedDigraph D fun i => (eL i).1) Finset.univ +
        2 * nonadjPairCount (inducedDigraph D fun i => (eR i).1) Finset.univ +
        2 * cutCrossGaps D L := by
      rw [two_mul_nonadjPairCount, two_mul_nonadjPairCount, two_mul_nonadjPairCount]
      unfold orderedNonadjCount cutCrossGaps
      have hsplit : ∀ f : Fin n → Fin n → ℕ,
          (∑ u : Fin n, ∑ v : Fin n, f u v) =
            (∑ u ∈ L, ∑ v ∈ L, f u v) + (∑ u ∈ L, ∑ v ∈ R, f u v) +
            (∑ u ∈ R, ∑ v ∈ L, f u v) + (∑ u ∈ R, ∑ v ∈ R, f u v) := fun f => by
        have h1 : ∀ u, ∑ v : Fin n, f u v = (∑ v ∈ L, f u v) + ∑ v ∈ R, f u v := fun u =>
          (Finset.sum_add_sum_compl L (f u)).symm
        simp_rw [h1, Finset.sum_add_distrib]
        have h2 := (Finset.sum_add_sum_compl L (fun u => ∑ v ∈ L, f u v)).symm
        have h3 := (Finset.sum_add_sum_compl L (fun u => ∑ v ∈ R, f u v)).symm
        dsimp only [R] at *
        omega
      rw [hsplit]
      have hLL : (∑ u ∈ L, ∑ v ∈ L, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
          ∑ i : Fin L.card, ∑ j : Fin L.card,
            if i ≠ j ∧ (inducedDigraph D fun k => (eL k).1).adj i j = false ∧
              (inducedDigraph D fun k => (eL k).1).adj j i = false then 1 else 0 := by
        calc _ = ∑ u : L, ∑ v : L, if u.1 ≠ v.1 ∧ D.adj u.1 v.1 = false ∧ D.adj v.1 u.1 = false then 1 else 0 := by
                rw [← Finset.sum_coe_sort L]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort L _).symm
          _ = ∑ i : Fin L.card, ∑ j : Fin L.card,
                if (eL i).1 ≠ (eL j).1 ∧ D.adj (eL i).1 (eL j).1 = false ∧ D.adj (eL j).1 (eL i).1 = false then 1 else 0 := by
                rw [← Equiv.sum_comp eL]; exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp eL _).symm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                dsimp only [inducedDigraph]
                by_cases hij : i = j
                · subst hij; simp
                · have hne : (eL i).1 ≠ (eL j).1 := fun h => hij (eL.injective (Subtype.ext h))
                  simp [hij, hne]
      have hRR : (∑ u ∈ R, ∑ v ∈ R, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
          ∑ i : Fin R.card, ∑ j : Fin R.card,
            if i ≠ j ∧ (inducedDigraph D fun k => (eR k).1).adj i j = false ∧
              (inducedDigraph D fun k => (eR k).1).adj j i = false then 1 else 0 := by
        calc _ = ∑ u : R, ∑ v : R, if u.1 ≠ v.1 ∧ D.adj u.1 v.1 = false ∧ D.adj v.1 u.1 = false then 1 else 0 := by
                rw [← Finset.sum_coe_sort R]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort R _).symm
          _ = ∑ i : Fin R.card, ∑ j : Fin R.card,
                if (eR i).1 ≠ (eR j).1 ∧ D.adj (eR i).1 (eR j).1 = false ∧ D.adj (eR j).1 (eR i).1 = false then 1 else 0 := by
                rw [← Equiv.sum_comp eR]; exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp eR _).symm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                dsimp only [inducedDigraph]
                by_cases hij : i = j
                · subst hij; simp
                · have hne : (eR i).1 ≠ (eR j).1 := fun h => hij (eR.injective (Subtype.ext h))
                  simp [hij, hne]
      have hLR : (∑ u ∈ L, ∑ v ∈ R, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
          ∑ u ∈ L, ∑ v ∈ Lᶜ, if D.adj u v = false ∧ D.adj v u = false then 1 else 0 :=
        Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
          have hne : u ≠ v := fun h => (Finset.mem_compl.mp hv) (h ▸ hu)
          simp [hne]
      have hRL : (∑ u ∈ R, ∑ v ∈ L, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
          ∑ u ∈ L, ∑ v ∈ Lᶜ, if D.adj u v = false ∧ D.adj v u = false then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ u := fun h => (Finset.mem_compl.mp hv) (h ▸ hu)
        by_cases h1 : D.adj u v = false <;> by_cases h2 : D.adj v u = false <;> simp [hne, h1, h2]
      rw [hLL, hRR, hLR, hRL]; omega
    omega
  refine ⟨pos, ?_⟩
  dsimp only [eL, eR, R] at hback hgap
  omega

/-- **Self-Contained `m = 4` Liang–Xu Feedback-Arc Ordering Theorem (`V49` §1.1):**
    Every finite `4`-cycle-free oriented digraph `D` admits a linear ordering `pos : Perm (Fin n)`
    with backward arcs at most half its number of unordered nonadjacent pairs:
    `2 * backwardArcCount D pos ≤ nonadjPairCount D Finset.univ`. -/
theorem qfree4_exists_liang_xu_order :
    ∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∃ pos : Equiv.Perm (Fin n), 2 * backwardArcCount D pos ≤ nonadjPairCount D Finset.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D hfree
    by_cases hn : n ≤ 1
    · refine ⟨Equiv.refl (Fin n), ?_⟩
      have h0 : backwardArcCount D (Equiv.refl (Fin n)) = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
          have : u = v := Fin.ext (by omega)
          subst this; simp [D.irrefl]
      omega
    · have hn2 : 2 ≤ n := by omega
      -- Case 1: Not strongly connected -> cut `(Rᶜ, R)` with 0 backward arcs!
      by_cases hsc : ∀ u v : Fin n, ∃ k : ℕ, D.hasWalk k u v
      · -- Case 2: Strongly connected (`n ≥ 2`) -> forward/backward 2-ball cut charging!
        have hpos_out : ∀ v : Fin n, (openTwoOutBall D v).Nonempty := fun v => by
          let w : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hvw_ne : v ≠ w := by
            intro h; have hval := congrArg Fin.val h; dsimp [w] at hval
            by_cases hv : v.val + 1 < n
            · rw [Nat.mod_eq_of_lt hv] at hval; omega
            · have hvn : v.val + 1 = n := by omega
              rw [hvn, Nat.mod_self] at hval; omega
          obtain ⟨k, hwalk⟩ := hsc v w
          cases k with
          | zero => exact absurd hwalk hvw_ne
          | succ k' =>
              obtain ⟨x, hvx, _⟩ := hwalk
              exact ⟨x, mem_openTwoOutBall.mpr (Or.inl hvx)⟩
        have hpos_in : ∀ v : Fin n, (openTwoInBall D v).Nonempty := fun v => by
          let w : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hvw_ne : w ≠ v := by
            intro h; have hval := congrArg Fin.val h; dsimp [w] at hval
            by_cases hv : v.val + 1 < n
            · rw [Nat.mod_eq_of_lt hv] at hval; omega
            · have hvn : v.val + 1 = n := by omega
              rw [hvn, Nat.mod_self] at hval; omega
          obtain ⟨k, hwalk⟩ := hsc w v
          have hlast : ∀ (m : ℕ) (a b : Fin n), a ≠ b → D.hasWalk m a b → ∃ x, D.adj x b = true := by
            intro m
            induction m with
            | zero => intro a b hne h; exact absurd h hne
            | succ m ihm =>
                intro a b _ ⟨c, hac, hcb⟩
                by_cases hcb_eq : c = b
                · subst hcb_eq; exact ⟨a, hac⟩
                · exact ihm c b hcb_eq hcb
          obtain ⟨x, hxv⟩ := hlast k w v hvw_ne hwalk
          exact ⟨x, mem_openTwoInBall.mpr (Or.inl hxv)⟩
        have hfwd := qfree4_forward_cut_charge D hfree
        have hbwd := qfree4_forward_cut_charge D.rev (rev_not_hasDirectedCycleLe hfree)
        simp_rw [openTwoOutBall_rev, openTwoInBall_rev, cutBackCost_rev, cutCrossGaps_rev] at hbwd
        have hsum : ∑ v : Fin n, (2 * cutBackCost D (openTwoOutBall D v)ᶜ +
              2 * cutBackCost D (openTwoInBall D v)) ≤
            ∑ v : Fin n, (cutCrossGaps D (openTwoOutBall D v)ᶜ +
              cutCrossGaps D (openTwoInBall D v)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; omega
        have hex : ∃ v : Fin n,
            2 * cutBackCost D (openTwoOutBall D v)ᶜ ≤ cutCrossGaps D (openTwoOutBall D v)ᶜ ∨
            2 * cutBackCost D (openTwoInBall D v) ≤ cutCrossGaps D (openTwoInBall D v) := by
          by_contra hall; push Not at hall
          have hlt : ∑ v : Fin n, (cutCrossGaps D (openTwoOutBall D v)ᶜ +
                cutCrossGaps D (openTwoInBall D v)) <
              ∑ v : Fin n, (2 * cutBackCost D (openTwoOutBall D v)ᶜ +
                2 * cutBackCost D (openTwoInBall D v)) :=
            Finset.sum_lt_sum (fun v _ => by have := hall v; omega)
              ⟨⟨0, by omega⟩, Finset.mem_univ _, by have := hall ⟨0, by omega⟩; omega⟩
          omega
        obtain ⟨v, hgood | hgood⟩ := hex
        · let L := (openTwoOutBall D v)ᶜ
          have hL_ne : L.Nonempty := ⟨v, Finset.mem_compl.mpr (self_notMem_openTwoOutBall v)⟩
          have hR_ne : Lᶜ.Nonempty := by rw [compl_compl]; exact hpos_out v
          have hL_lt : L.card < n := by
            have := Finset.card_add_card_compl L
            have := Finset.Nonempty.card_pos hR_ne
            simp only [Fintype.card_fin] at *; omega
          have hR_lt : Lᶜ.card < n := by
            have := Finset.card_add_card_compl L
            have := Finset.Nonempty.card_pos hL_ne
            simp only [Fintype.card_fin] at *; omega
          exact paste_linear_order_cut D L
            (ih L.card hL_lt (inducedDigraph D fun i => (L.equivFin.symm i).1)
              (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
            (ih Lᶜ.card hR_lt (inducedDigraph D fun i => (Lᶜ.equivFin.symm i).1)
              (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
            hgood
        · let L := openTwoInBall D v
          have hL_ne : L.Nonempty := hpos_in v
          have hR_ne : Lᶜ.Nonempty := ⟨v, Finset.mem_compl.mpr (self_notMem_openTwoInBall v)⟩
          have hL_lt : L.card < n := by
            have := Finset.card_add_card_compl L
            have := Finset.Nonempty.card_pos hR_ne
            simp only [Fintype.card_fin] at *; omega
          have hR_lt : Lᶜ.card < n := by
            have := Finset.card_add_card_compl L
            have := Finset.Nonempty.card_pos hL_ne
            simp only [Fintype.card_fin] at *; omega
          exact paste_linear_order_cut D L
            (ih L.card hL_lt (inducedDigraph D fun i => (L.equivFin.symm i).1)
              (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
            (ih Lᶜ.card hR_lt (inducedDigraph D fun i => (Lᶜ.equivFin.symm i).1)
              (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
            hgood
      · push Not at hsc
        obtain ⟨u0, v0, hno⟩ := hsc
        classical
        let R : Finset (Fin n) := Finset.univ.filter fun w => ∃ k : ℕ, D.hasWalk k u0 w
        let L : Finset (Fin n) := Rᶜ
        have hu0 : u0 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
        have hv0 : v0 ∈ L := Finset.mem_compl.mpr fun hm =>
          let ⟨k, hk⟩ := (Finset.mem_filter.mp hm).2
          hno k hk
        have hL_lt : L.card < n := by
          have hsum := Finset.card_add_card_compl L
          have hR_pos : 0 < Lᶜ.card := by rw [compl_compl]; exact Finset.Nonempty.card_pos ⟨u0, hu0⟩
          simp only [Fintype.card_fin] at *; omega
        have hR_lt : Lᶜ.card < n := by
          have hsum := Finset.card_add_card_compl L
          have hL_pos : 0 < L.card := Finset.Nonempty.card_pos ⟨v0, hv0⟩
          simp only [Fintype.card_fin] at *; omega
        have hcost0 : cutBackCost D L = 0 := by
          unfold cutBackCost
          refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
          have hxR : x ∈ R := by simpa [L] using hx
          have hyNotR : y ∉ R := Finset.mem_compl.mp hy
          obtain ⟨k, hwalk⟩ := (Finset.mem_filter.mp hxR).2
          have hfalse : D.adj x y = false := Bool.eq_false_iff.mpr fun hxy =>
            hyNotR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, D.hasWalk_trans hwalk ⟨y, hxy, rfl⟩⟩)
          simp [hfalse]
        exact paste_linear_order_cut D L
          (ih L.card hL_lt (inducedDigraph D fun i => (L.equivFin.symm i).1)
            (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
          (ih Lᶜ.card hR_lt (inducedDigraph D fun i => (Lᶜ.equivFin.symm i).1)
            (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
          (by omega)

/-- Subset form of Liang–Xu `m = 4`: any subset `X` of a `QFree(4)` digraph admits a
    reverse-ranked enumeration `ord : Fin X.card ≃ X` (where index `0` is the last vertex
    of the Liang–Xu order) whose backward arcs `x → y` with `i < j` number at most
    `nonadjPairCount D X / 2`. -/
theorem qfree4_subset_exists_liang_xu_order {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (X : Finset (Fin n)) :
    ∃ ord : Fin X.card ≃ X,
      2 * (∑ i : Fin X.card, ∑ j : Fin X.card,
            if i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0) ≤
        nonadjPairCount D X := by
  let eX : Fin X.card ≃ X := X.equivFin.symm
  let DX : OrientedDigraph X.card := inducedDigraph D fun i => (eX i).1
  obtain ⟨pos, hpos⟩ := qfree4_exists_liang_xu_order DX
    (inducedDigraph_not_hasDirectedCycleLe D _ hfree)
  -- Reverse-rank equivalence `ord i = eX (pos.symm ⟨X.card - 1 - i.val, _⟩)`.
  let revPerm : Equiv.Perm (Fin X.card) :=
    { toFun := fun i => ⟨X.card - 1 - i.val, by omega⟩
      invFun := fun i => ⟨X.card - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  let ord : Fin X.card ≃ X := (revPerm.trans pos.symm).trans eX
  refine ⟨ord, ?_⟩
  have hback_eq :
      (∑ i : Fin X.card, ∑ j : Fin X.card,
        if i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0) =
      backwardArcCount DX pos := by
    unfold backwardArcCount
    let σ : Equiv.Perm (Fin X.card) := revPerm.trans pos.symm
    calc ∑ i : Fin X.card, ∑ j : Fin X.card,
            (if i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0)
        = ∑ a : Fin X.card, ∑ b : Fin X.card,
            (if (σ.symm a).val < (σ.symm b).val ∧ D.adj (eX a).1 (eX b).1 = true then 1 else 0) := by
              rw [← Equiv.sum_comp σ.symm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Equiv.sum_comp σ.symm]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [ord, Equiv.trans_apply, σ, Equiv.apply_symm_apply]
      _ = ∑ a : Fin X.card, ∑ b : Fin X.card,
            (if DX.adj a b = true ∧ (pos b).val < (pos a).val then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                have hlt : (σ.symm a).val < (σ.symm b).val ↔ (pos b).val < (pos a).val := by
                  simp only [σ, Equiv.symm_trans_apply, Equiv.symm_symm, revPerm,
                    Equiv.coe_fn_symm_mk]
                  have ha := (pos a).isLt; have hb := (pos b).isLt; omega
                by_cases h1 : D.adj (eX a).1 (eX b).1 = true <;> by_cases h2 : (pos b).val < (pos a).val <;>
                  simp [DX, inducedDigraph, hlt, h1, h2]
  have hgap_eq : nonadjPairCount DX Finset.univ = nonadjPairCount D X := by
    have h2 : 2 * nonadjPairCount DX Finset.univ = 2 * nonadjPairCount D X := by
      rw [two_mul_nonadjPairCount, two_mul_nonadjPairCount]
      unfold orderedNonadjCount
      calc ∑ i : Fin X.card, ∑ j : Fin X.card,
              (if i ≠ j ∧ DX.adj i j = false ∧ DX.adj j i = false then 1 else 0)
          = ∑ i : Fin X.card, ∑ j : Fin X.card,
              (if (eX i).1 ≠ (eX j).1 ∧ D.adj (eX i).1 (eX j).1 = false ∧ D.adj (eX j).1 (eX i).1 = false then 1 else 0) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  dsimp only [DX, inducedDigraph]
                  by_cases hij : i = j
                  · subst hij; simp
                  · have hne : (eX i).1 ≠ (eX j).1 := fun h => hij (eX.injective (Subtype.ext h))
                    simp [hij, hne]
        _ = ∑ u : X, ∑ v : X,
              (if u.1 ≠ v.1 ∧ D.adj u.1 v.1 = false ∧ D.adj v.1 u.1 = false then 1 else 0) := by
                rw [Equiv.sum_comp eX (fun u : X => ∑ j : Fin X.card,
                  if u.1 ≠ (eX j).1 ∧ D.adj u.1 (eX j).1 = false ∧ D.adj (eX j).1 u.1 = false then 1 else 0)]
                exact Finset.sum_congr rfl fun u _ =>
                  Equiv.sum_comp eX (fun v : X =>
                    if u.1 ≠ v.1 ∧ D.adj u.1 v.1 = false ∧ D.adj v.1 u.1 = false then 1 else 0)
        _ = ∑ u ∈ X, ∑ v ∈ X,
              (if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) := by
                rw [Finset.sum_coe_sort X (fun u => ∑ v : X,
                  if u ≠ v.1 ∧ D.adj u v.1 = false ∧ D.adj v.1 u = false then 1 else 0)]
                exact Finset.sum_congr rfl fun u _ =>
                  Finset.sum_coe_sort X (fun v =>
                    if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0)
    omega
  omega

/-! ### Part 2 — Marked-Neighborhood Count on Eulerian `QFree(4)` Digraphs (`V49` §1.1, Eq. 1) -/

private lemma arcCount_eq_sum_outDeg {n : ℕ} (D : OrientedDigraph n) :
    arcCount D = ∑ v : Fin n, D.outDeg v := by
  rw [arcCount_eq_sum_ite]
  exact Finset.sum_congr rfl fun v _ => by
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
    rw [Finset.card_filter]

private lemma sum_ne_eq_card_erase {α : Type*} [DecidableEq α] (S : Finset α) (y : α) :
    (∑ x ∈ S, if y ≠ x then 1 else 0) = (S.erase y).card := by
  rw [← Finset.card_filter]
  congr 1; ext x; simp [Finset.mem_erase, ne_comm, and_comm]

private lemma transHypCount_eq_sum {n : ℕ} (T : OrientedDigraph n) (u x : Fin n) :
    transHypCount T u x = ∑ y : Fin n, if T.adj u y = true ∧ T.adj y x = true then 1 else 0 := by
  unfold transHypCount
  have hEq : T.outNbrs u ∩ T.inNbrs x = Finset.univ.filter fun y => T.adj u y = true ∧ T.adj y x = true := by
    ext y; simp [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs]
  rw [hEq, Finset.card_filter]

private lemma cyc3Count_eq_sum {n : ℕ} (T : OrientedDigraph n) (u x : Fin n) :
    cyc3Count T u x = ∑ y : Fin n, if T.adj x y = true ∧ T.adj y u = true then 1 else 0 := by
  unfold cyc3Count
  have hEq : T.inNbrs u ∩ T.outNbrs x = Finset.univ.filter fun y => T.adj x y = true ∧ T.adj y u = true := by
    ext y; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, and_comm]
  rw [hEq, Finset.card_filter]

/-- Sum over all vertices `v` of unordered nonadjacent pairs in `O_D(v)`: `M = ∑_v M_v`. -/
def outNbrNonadjSum {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ v : Fin n, nonadjPairCount D (D.outNbrs v)

/-- Transitive triangle count `|{(u, y, x) : u → y → x ∧ u → x}|`. -/
private def transTriCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
    if D.adj u y = true ∧ D.adj y x = true ∧ D.adj u x = true then 1 else 0

private lemma two_mul_outNbrNonadjSum_add_two_transTri {n : ℕ} (D : OrientedDigraph n) :
    2 * outNbrNonadjSum D + 2 * transTriCount D =
      ∑ v : Fin n, D.outDeg v * (D.outDeg v - 1) := by
  have hper : ∀ v : Fin n,
      2 * nonadjPairCount D (D.outNbrs v) +
        2 * (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj y x = true then 1 else 0) =
      D.outDeg v * (D.outDeg v - 1) := fun v => by
    rw [two_mul_nonadjPairCount]
    unfold orderedNonadjCount
    have hsw : (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj y x = true then 1 else 0) =
        (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj x y = true then 1 else 0) := by
      rw [Finset.sum_comm]
    have hpart : ∀ y ∈ D.outNbrs v, ∀ x ∈ D.outNbrs v,
        (if y ≠ x ∧ D.adj y x = false ∧ D.adj x y = false then 1 else 0) +
        (if D.adj y x = true then 1 else 0) +
        (if D.adj x y = true then 1 else 0) = if y ≠ x then 1 else 0 := fun y _ x _ => by
      by_cases hyx : y = x
      · subst hyx; simp [D.irrefl]
      · cases h1 : D.adj y x
        · cases h2 : D.adj x y <;> simp [hyx]
        · have h2 := D.antisymm y x h1; simp [hyx, h2]
    have hsum : (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v,
          if y ≠ x ∧ D.adj y x = false ∧ D.adj x y = false then 1 else 0) +
        (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj y x = true then 1 else 0) +
        (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj x y = true then 1 else 0) =
        ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if y ≠ x then 1 else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => hpart y hy x hx
    have hneq : ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if y ≠ x then 1 else 0) =
        D.outDeg v * (D.outDeg v - 1) := by
      calc ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if y ≠ x then 1 else 0)
          = ∑ y ∈ D.outNbrs v, ((D.outNbrs v).erase y).card :=
              Finset.sum_congr rfl fun y _ => sum_ne_eq_card_erase (D.outNbrs v) y
        _ = ∑ _y ∈ D.outNbrs v, (D.outDeg v - 1) :=
              Finset.sum_congr rfl fun y hy => Finset.card_erase_of_mem hy
        _ = D.outDeg v * (D.outDeg v - 1) := by rw [Finset.sum_const, smul_eq_mul]; rfl
    omega
  have htri : ∑ v : Fin n, ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if D.adj y x = true then 1 else 0) =
      transTriCount D := by
    unfold transTriCount
    refine Finset.sum_congr rfl fun v _ => ?_
    calc ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if D.adj y x = true then 1 else 0)
        = ∑ y ∈ D.outNbrs v, ∑ x : Fin n, (if D.adj v x = true then if D.adj y x = true then 1 else 0 else 0) :=
            Finset.sum_congr rfl fun y _ =>
              Finset.sum_filter (p := fun x => D.adj v x = true)
                (f := fun x => if D.adj y x = true then 1 else 0)
      _ = ∑ y ∈ D.outNbrs v, ∑ x : Fin n, (if D.adj y x = true ∧ D.adj v x = true then 1 else 0) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
              by_cases h1 : D.adj v x = true <;> by_cases h2 : D.adj y x = true <;> simp [h1, h2]
      _ = ∑ y : Fin n, (if D.adj v y = true then
            ∑ x : Fin n, (if D.adj y x = true ∧ D.adj v x = true then 1 else 0) else 0) := by
            rw [← Finset.sum_filter]; rfl
      _ = ∑ y : Fin n, ∑ x : Fin n,
            (if D.adj v y = true ∧ D.adj y x = true ∧ D.adj v x = true then 1 else 0) :=
            Finset.sum_congr rfl fun y _ => by
              by_cases hy : D.adj v y = true <;> simp [hy]
  have htot := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hper v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htri] at htot
  exact htot

/-- On any Eulerian digraph `D`, reversing all arcs preserves `M = ∑_v M_v`. -/
theorem eulerian_outNbrNonadjSum_rev {n : ℕ} (D : OrientedDigraph n) (hEul : D.IsEulerian) :
    outNbrNonadjSum D.rev = outNbrNonadjSum D := by
  have h1 := two_mul_outNbrNonadjSum_add_two_transTri D
  have h2 := two_mul_outNbrNonadjSum_add_two_transTri D.rev
  have hdeg : ∀ v : Fin n, D.rev.outDeg v = D.outDeg v := fun v => by
    change D.inDeg v = D.outDeg v; exact (hEul v).symm
  have htri : transTriCount D.rev = transTriCount D := by
    unfold transTriCount
    calc ∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
            (if D.adj y u = true ∧ D.adj x y = true ∧ D.adj x u = true then 1 else 0)
        = ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
            (if D.adj y u = true ∧ D.adj x y = true ∧ D.adj x u = true then 1 else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ u : Fin n, ∑ y : Fin n,
            (if D.adj y u = true ∧ D.adj x y = true ∧ D.adj x u = true then 1 else 0) := Finset.sum_comm
      _ = ∑ x : Fin n, ∑ y : Fin n, ∑ u : Fin n,
            (if D.adj x y = true ∧ D.adj y u = true ∧ D.adj x u = true then 1 else 0) :=
              Finset.sum_congr rfl fun x _ => by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => by
                  by_cases h1 : D.adj x y = true <;> by_cases h2 : D.adj y u = true <;>
                    by_cases h3 : D.adj x u = true <;> simp [h1, h2, h3]
  have hdsum : ∑ v : Fin n, D.rev.outDeg v * (D.rev.outDeg v - 1) =
      ∑ v : Fin n, D.outDeg v * (D.outDeg v - 1) :=
    Finset.sum_congr rfl fun v _ => by rw [hdeg v]
  omega

/-- **Marked-Neighborhood Count on Eulerian `QFree(4)` Digraphs (`V49` §1.1, Eq. 1):**
    For any Eulerian `QFree(4)` oriented digraph `D` on `n` vertices,
    `12 * (∑ d_v² + ∑ d_v + 2 M) ≤ n (n² - 1)`. -/
theorem eulerian_qfree4_marked_neighborhood_count {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hEul : D.IsEulerian) :
    12 * ((∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) + (arcCount D : ℝ) + 2 * (outNbrNonadjSum D : ℝ)) ≤
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [arcCount, outNbrNonadjSum]
  obtain ⟨T, hM⟩ := qfree4_exists_host_tournament D hfree
  -- Count `H = ∑_{u →_D x} transHypCount T u x` via inclusion-exclusion on `S1 ∪ S2`.
  let S1 : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => D.adj t.1 t.2.2 = true ∧ D.adj t.1 t.2.1 = true ∧ T.adj t.2.1 t.2.2 = true
  let S2 : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => D.adj t.1 t.2.2 = true ∧ D.adj t.2.1 t.2.2 = true ∧ T.adj t.1 t.2.1 = true
  let Hset : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => D.adj t.1 t.2.2 = true ∧ T.adj t.1 t.2.1 = true ∧ T.adj t.2.1 t.2.2 = true
  have hsub : S1 ∪ S2 ⊆ Hset := by
    intro t ht
    simp only [Finset.mem_union, S1, S2, Hset, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h1, hM.2.1 _ _ h2, h3⟩
    · exact ⟨h1, h3, hM.2.1 _ _ h2⟩
  have hS1_card : 2 * S1.card = ∑ u : Fin n, D.outDeg u * (D.outDeg u - 1) := by
    have h1 : S1.card = ∑ u : Fin n, ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u,
        if T.adj y x = true then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type]
      calc ∑ y : Fin n, ∑ x : Fin n, (if D.adj u x = true ∧ D.adj u y = true ∧ T.adj y x = true then 1 else 0)
          = ∑ y : Fin n, if D.adj u y = true then
              ∑ x : Fin n, (if D.adj u x = true ∧ T.adj y x = true then 1 else 0) else 0 :=
                Finset.sum_congr rfl fun y _ => by
                  by_cases hy : D.adj u y = true <;> simp [hy]
        _ = ∑ y ∈ D.outNbrs u, ∑ x : Fin n, (if D.adj u x = true ∧ T.adj y x = true then 1 else 0) := by
              rw [← Finset.sum_filter]; rfl
        _ = ∑ y ∈ D.outNbrs u, ∑ x : Fin n, if D.adj u x = true then (if T.adj y x = true then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
                by_cases hx : D.adj u x = true <;> simp [hx]
        _ = ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, (if T.adj y x = true then 1 else 0) :=
              Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_filter]; rfl
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsw : (∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if T.adj y x = true then 1 else 0) =
        ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if T.adj x y = true then 1 else 0 := Finset.sum_comm
    have hsum : (∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if T.adj y x = true then 1 else 0) +
        (∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if T.adj x y = true then 1 else 0) =
        ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if y ≠ x then 1 else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hyx : y = x
      · subst hyx; simp [T.irrefl]
      · rcases hM.1 y x hyx with h | h
        · simp [hyx, h, T.antisymm y x h]
        · simp [hyx, h, T.antisymm x y h]
    have hneq : ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, (if y ≠ x then 1 else 0) =
        D.outDeg u * (D.outDeg u - 1) := by
      calc _ = ∑ y ∈ D.outNbrs u, ((D.outNbrs u).erase y).card :=
              Finset.sum_congr rfl fun y _ => sum_ne_eq_card_erase (D.outNbrs u) y
        _ = ∑ _y ∈ D.outNbrs u, (D.outDeg u - 1) :=
              Finset.sum_congr rfl fun y hy => Finset.card_erase_of_mem hy
        _ = D.outDeg u * (D.outDeg u - 1) := by rw [Finset.sum_const, smul_eq_mul]; rfl
    omega
  have hS2_card : 2 * S2.card = ∑ x : Fin n, D.outDeg x * (D.outDeg x - 1) := by
    have h1 : S2.card = ∑ x : Fin n, ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x,
        if T.adj u y = true then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      calc ∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
              (if D.adj u x = true ∧ D.adj y x = true ∧ T.adj u y = true then 1 else 0)
          = ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
              (if D.adj u x = true ∧ D.adj y x = true ∧ T.adj u y = true then 1 else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : Fin n, ∑ u : Fin n, ∑ y : Fin n,
              (if D.adj u x = true ∧ D.adj y x = true ∧ T.adj u y = true then 1 else 0) := Finset.sum_comm
        _ = ∑ x : Fin n, ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, (if T.adj u y = true then 1 else 0) :=
              Finset.sum_congr rfl fun x _ => by
                calc ∑ u : Fin n, ∑ y : Fin n, (if D.adj u x = true ∧ D.adj y x = true ∧ T.adj u y = true then 1 else 0)
                    = ∑ u : Fin n, if D.adj u x = true then
                        ∑ y : Fin n, (if D.adj y x = true ∧ T.adj u y = true then 1 else 0) else 0 :=
                          Finset.sum_congr rfl fun u _ => by
                            by_cases hu : D.adj u x = true <;> simp [hu]
                  _ = ∑ u ∈ D.inNbrs x, ∑ y : Fin n, (if D.adj y x = true ∧ T.adj u y = true then 1 else 0) := by
                        rw [← Finset.sum_filter]; rfl
                  _ = ∑ u ∈ D.inNbrs x, ∑ y : Fin n, if D.adj y x = true then (if T.adj u y = true then 1 else 0) else 0 :=
                        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by
                          by_cases hy : D.adj y x = true <;> simp [hy]
                  _ = ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, (if T.adj u y = true then 1 else 0) :=
                        Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_filter]; rfl
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsw : (∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if T.adj u y = true then 1 else 0) =
        ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if T.adj y u = true then 1 else 0 := Finset.sum_comm
    have hsum : (∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if T.adj u y = true then 1 else 0) +
        (∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if T.adj y u = true then 1 else 0) =
        ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if u ≠ y then 1 else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases huy : u = y
      · subst huy; simp [T.irrefl]
      · rcases hM.1 u y huy with h | h
        · simp [huy, h, T.antisymm u y h]
        · simp [huy, h, T.antisymm y u h]
    have hneq : ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, (if u ≠ y then 1 else 0) =
        D.inDeg x * (D.inDeg x - 1) := by
      calc _ = ∑ u ∈ D.inNbrs x, ((D.inNbrs x).erase u).card :=
              Finset.sum_congr rfl fun u _ => sum_ne_eq_card_erase (D.inNbrs x) u
        _ = ∑ _u ∈ D.inNbrs x, (D.inDeg x - 1) :=
              Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
        _ = D.inDeg x * (D.inDeg x - 1) := by rw [Finset.sum_const, smul_eq_mul]; rfl
    have he := hEul x
    change D.outDeg x = D.inDeg x at he
    rw [← he] at hneq
    omega
  have hInter_card : (S1 ∩ S2).card = transTriCount D := by
    have hfilt : S1 ∩ S2 = Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
        D.adj t.1 t.2.1 = true ∧ D.adj t.2.1 t.2.2 = true ∧ D.adj t.1 t.2.2 = true := by
      ext ⟨u, y, x⟩
      simp only [Finset.mem_inter, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hux, huy, _⟩, ⟨_, hyx, _⟩⟩; exact ⟨huy, hyx, hux⟩
      · rintro ⟨huy, hyx, hux⟩; exact ⟨⟨hux, huy, hM.2.1 y x hyx⟩, ⟨hux, hyx, hM.2.1 u y huy⟩⟩
    rw [hfilt, Finset.card_filter, Fintype.sum_prod_type]
    unfold transTriCount
    exact Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
  have hH_card : Hset.card = ∑ u : Fin n, ∑ x : Fin n,
      if D.adj u x = true then transHypCount T u x else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hux : D.adj u x = true
    · simp only [hux, true_and, ↓reduceIte, transHypCount_eq_sum]
    · simp [hux]
  have hH_ge : 2 * (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then transHypCount T u x else 0) ≥
      (∑ v : Fin n, D.outDeg v * (D.outDeg v - 1)) + 2 * outNbrNonadjSum D := by
    have hiu := Finset.card_union_add_card_inter S1 S2
    have hle := Finset.card_le_card hsub
    have htri := two_mul_outNbrNonadjSum_add_two_transTri D
    omega
  -- Circulation conservation on `x = 1_D` gives `∑_{u→_D x} c_3(u, x) = H + |A|`.
  let xD : Fin n → Fin n → ℝ := fun u v => if D.adj u v = true then 1 else 0
  have hcons := tournament_circulation_conservation T hM.1 xD
    (fun u v hf => by
      dsimp [xD]; split_ifs with ha
      · rw [hM.2.1 u v ha] at hf; cases hf
      · rfl)
    (fun v => by
      have hL : ∑ u : Fin n, xD u v = (D.inDeg v : ℝ) := by
        simp only [xD, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      have hR : ∑ w : Fin n, xD v w = (D.outDeg v : ℝ) := by
        simp only [xD, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [hL, hR]; exact_mod_cast (hEul v).symm)
  -- At most 1 marked arc per directed 3-cycle of `T` gives `3 * ∑_{u→_D x} c_3 ≤ ∑_{u→_T x} c_3`.
  have hc3_le : 3 * (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then cyc3Count T u x else 0) ≤
      ∑ u : Fin n, ∑ x ∈ T.outNbrs u, cyc3Count T u x := by
    have hL : ∑ u : Fin n, ∑ x : Fin n, (if D.adj u x = true then cyc3Count T u x else 0) =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
          if D.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hux : D.adj u x = true
      · simp only [hux, true_and, ↓reduceIte, cyc3Count_eq_sum]
      · simp [hux]
    have hR : ∑ u : Fin n, ∑ x ∈ T.outNbrs u, cyc3Count T u x =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
          if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      calc ∑ x ∈ T.outNbrs u, cyc3Count T u x
          = ∑ x : Fin n, if T.adj u x = true then cyc3Count T u x else 0 := by
              rw [← Finset.sum_filter]; rfl
        _ = ∑ x : Fin n, ∑ y : Fin n,
              if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by
                by_cases hTux : T.adj u x = true
                · simp only [hTux, true_and, ↓reduceIte, cyc3Count_eq_sum]
                · simp [hTux]
    rw [hL, hR]
    let f : Fin n → Fin n → Fin n → ℕ := fun u x y =>
      if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧ D.adj u x = true then 1 else 0
    have hL' : ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
          (if D.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0) =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f u x y :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        dsimp [f]; by_cases h : D.adj u x = true
        · simp [h, hM.2.1 u x h]
        · simp [h]
    have hrot1 : ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f u x y =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f x y u := by
      calc ∑ u, ∑ x, ∑ y, f u x y = ∑ u, ∑ y, ∑ x, f u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ u, ∑ x, f u x y := Finset.sum_comm
    have hrot2 : ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f u x y =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f y u x := by
      calc ∑ u, ∑ x, ∑ y, f u x y = ∑ x, ∑ u, ∑ y, f u x y := Finset.sum_comm
        _ = ∑ x, ∑ y, ∑ u, f u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h3 : 3 * ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f u x y =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, (f u x y + f x y u + f y u x) := by
      simp_rw [Finset.sum_add_distrib]
      rw [← hrot1, ← hrot2]; omega
    rw [hL', h3]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    dsimp [f]
    by_cases hC : T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true
    · rcases hC with ⟨h1, h2, h3⟩
      simp only [h1, h2, h3, true_and, ↓reduceIte]
      by_cases d1 : D.adj u x = true <;> by_cases d2 : D.adj x y = true <;> by_cases d3 : D.adj y u = true
      · exact absurd ⟨d1, d2⟩ (hM.2.2 u x y h1 h2 h3)
      · exact absurd ⟨d1, d2⟩ (hM.2.2 u x y h1 h2 h3)
      · exact absurd ⟨d3, d1⟩ (hM.2.2 y u x h3 h1 h2)
      · simp [d1, d2, d3]
      · exact absurd ⟨d2, d3⟩ (hM.2.2 x y u h2 h3 h1)
      · simp [d1, d2, d3]
      · simp [d1, d2, d3]
      · simp [d1, d2, d3]
    · have hf1 : ¬(T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧ D.adj u x = true) :=
        fun h => hC ⟨h.1, h.2.1, h.2.2.1⟩
      have hf2 : ¬(T.adj x y = true ∧ T.adj y u = true ∧ T.adj u x = true ∧ D.adj x y = true) :=
        fun h => hC ⟨h.2.2.1, h.1, h.2.1⟩
      have hf3 : ¬(T.adj y u = true ∧ T.adj u x = true ∧ T.adj x y = true ∧ D.adj y u = true) :=
        fun h => hC ⟨h.2.1, h.2.2.1, h.1⟩
      simp [hC, hf1, hf2, hf3]
  have hmoon := tournament_c3Total_le T hM.1
  have hcons' : (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (cyc3Count T u x : ℝ) else 0) =
      (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (transHypCount T u x : ℝ) else 0) +
      (arcCount D : ℝ) := by
    have hL : ∑ u : Fin n, ∑ x : Fin n, xD u x * (cyc3Count T u x : ℝ) =
        ∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (cyc3Count T u x : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by dsimp [xD]; split_ifs <;> ring
    have hR1 : ∑ u : Fin n, ∑ x : Fin n, xD u x * (transHypCount T u x : ℝ) =
        ∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (transHypCount T u x : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by dsimp [xD]; split_ifs <;> ring
    have hR2 : ∑ u : Fin n, ∑ x : Fin n, xD u x = (arcCount D : ℝ) := by
      rw [arcCount_eq_sum_ite]; push_cast; rfl
    linarith
  have hc3_R : 3 * (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (cyc3Count T u x : ℝ) else 0) ≤
      ∑ u : Fin n, ∑ x ∈ T.outNbrs u, (cyc3Count T u x : ℝ) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hc3_le
    push_cast at h1; exact h1
  have hH_R : (∑ v : Fin n, (D.outDeg v : ℝ) * ((D.outDeg v : ℝ) - 1)) + 2 * (outNbrNonadjSum D : ℝ) ≤
      2 * (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (transHypCount T u x : ℝ) else 0) := by
    have hcast : ∀ v : Fin n, ((D.outDeg v * (D.outDeg v - 1) : ℕ) : ℝ) =
        (D.outDeg v : ℝ) * ((D.outDeg v : ℝ) - 1) := fun v => by
      by_cases hv : D.outDeg v = 0
      · simp [hv]
      · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D.outDeg v), Nat.cast_one]
    have h1 := (Nat.cast_le (α := ℝ)).mpr hH_ge
    rw [Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl (fun v _ => hcast v)] at h1
    push_cast at h1; exact h1
  have harc_sum : ∑ v : Fin n, (D.outDeg v : ℝ) = (arcCount D : ℝ) := by
    rw [arcCount_eq_sum_outDeg]; push_cast; rfl
  have hD_expand : ∑ v : Fin n, (D.outDeg v : ℝ) * ((D.outDeg v : ℝ) - 1) =
      (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) - (arcCount D : ℝ) := by
    rw [← harc_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  nlinarith [hmoon, hcons', hc3_R, hH_R, hD_expand]

/-! ### Part 3 — Selected-Arc Double Counting (`V49` §1.2, Eqs. 2–5) -/

/-- Helper 1D suffix-weight identities for `α i = max 0 (min 1 (p - i))` on `Fin d` (`0 ≤ p ≤ d`). -/
private lemma suffix_weight_sum_and_rank_bound (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hpd : p ≤ d) :
    (∑ i : Fin d, max (0 : ℝ) (min 1 (p - (i.val : ℝ)))) = p ∧
    (∑ i : Fin d, (i.val : ℝ) * max (0 : ℝ) (min 1 (p - (i.val : ℝ)))) ≤ p ^ 2 / 2 := by
  let j : ℕ := Nat.floor p
  have hj_le : (j : ℝ) ≤ p := Nat.floor_le hp0
  have hj_lt : p < (j : ℝ) + 1 := Nat.lt_floor_add_one p
  have hj_le_d : j ≤ d := by
    have : (j : ℝ) ≤ (d : ℝ) := hj_le.trans hpd
    exact_mod_cast this
  let δ : ℝ := p - (j : ℝ)
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hval : ∀ i : Fin d, max (0 : ℝ) (min 1 (p - (i.val : ℝ))) =
      if i.val < j then 1 else if i.val = j then δ else 0 := fun i => by
    by_cases h1 : i.val < j
    · have : (i.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
      simp only [h1, ↓reduceIte]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · by_cases h2 : i.val = j
      · have hnot : ¬j < j := Nat.lt_irrefl j
        simp only [h2, hnot, ↓reduceIte]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      · have : (j : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i.val)
        simp only [h1, h2, ↓reduceIte]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hlt_card : (Finset.univ.filter fun i : Fin d => i.val < j).card = j := by
    have hbij : (Finset.univ.filter fun i : Fin d => i.val < j).card = (Finset.univ : Finset (Fin j)).card :=
      Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    rw [hbij, Finset.card_fin]
  have hlt_sum : ∑ i : Fin d, (if i.val < j then (i.val : ℝ) else 0) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
    rw [← Finset.sum_filter]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), (i.val : ℝ) =
        ∑ k : Fin j, (k.val : ℝ) :=
      Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hnat : 2 * ∑ k : Fin j, k.val = j * (j - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) j]
      have := Finset.sum_range_id_mul_two j; linarith
    have hR : 2 * ∑ k : Fin j, (k.val : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
      have h' : (2 * ∑ k : Fin j, k.val : ℕ) = j * (j - 1) := hnat
      have hcast := congrArg (Nat.cast (R := ℝ)) h'
      push_cast at hcast
      by_cases hj0 : j = 0
      · rw [hj0]; simp
      · rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at hcast; exact hcast
    linarith
  by_cases hjd : j = d
  · have hδ_zero : δ = 0 := by dsimp [δ]; rw [hjd] at hj_le ⊢; linarith
    have hsum1 : ∑ i : Fin d, max (0 : ℝ) (min 1 (p - (i.val : ℝ))) = p := by
      simp_rw [hval]
      calc ∑ i : Fin d, (if i.val < j then (1 : ℝ) else if i.val = j then δ else 0)
          = ∑ _i : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by simp [show i.val < j by omega]
        _ = (d : ℝ) := by simp
        _ = p := by rw [← hjd]; linarith
    have hsum2 : ∑ i : Fin d, (i.val : ℝ) * max (0 : ℝ) (min 1 (p - (i.val : ℝ))) ≤ p ^ 2 / 2 := by
      simp_rw [hval]
      have heq : ∑ i : Fin d, (i.val : ℝ) * (if i.val < j then (1 : ℝ) else if i.val = j then δ else 0) =
          ∑ i : Fin d, if i.val < j then (i.val : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ => by simp [show i.val < j by omega]
      rw [heq, hlt_sum]
      have hpj : p = (j : ℝ) := by linarith
      rw [hpj]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨hsum1, hsum2⟩
  · have hj_lt_d : j < d := by omega
    let jFin : Fin d := ⟨j, hj_lt_d⟩
    have hsum1 : ∑ i : Fin d, max (0 : ℝ) (min 1 (p - (i.val : ℝ))) = p := by
      simp_rw [hval]
      have hpt : ∀ i : Fin d,
          (if i.val < j then (1 : ℝ) else if i.val = j then δ else 0) =
          (if i.val < j then 1 else 0) + (if i = jFin then δ else 0) := fun i => by
        by_cases h1 : i.val < j
        · have hne : i ≠ jFin := fun h => by rw [h] at h1; dsimp [jFin] at h1; omega
          simp [h1, hne]
        · by_cases h2 : i.val = j
          · have heq : i = jFin := Fin.ext h2
            subst heq; simp [jFin]
          · have hne : i ≠ jFin := fun h => h2 (congrArg Fin.val h)
            simp [h1, h2, hne]
      simp_rw [hpt, Finset.sum_add_distrib]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hlt_card,
        Finset.sum_ite_eq' Finset.univ jFin]
      simp only [Finset.mem_univ, ↓reduceIte]
      dsimp [δ]; ring
    have hsum2 : ∑ i : Fin d, (i.val : ℝ) * max (0 : ℝ) (min 1 (p - (i.val : ℝ))) ≤ p ^ 2 / 2 := by
      simp_rw [hval]
      have hpt : ∀ i : Fin d,
          (i.val : ℝ) * (if i.val < j then (1 : ℝ) else if i.val = j then δ else 0) =
          (if i.val < j then (i.val : ℝ) else 0) + (if i = jFin then (j : ℝ) * δ else 0) := fun i => by
        by_cases h1 : i.val < j
        · have hne : i ≠ jFin := fun h => by rw [h] at h1; dsimp [jFin] at h1; omega
          simp [h1, hne]
        · by_cases h2 : i.val = j
          · have heq : i = jFin := Fin.ext h2
            subst heq; simp [jFin]
          · have hne : i ≠ jFin := fun h => h2 (congrArg Fin.val h)
            simp [h1, h2, hne]
      simp_rw [hpt, Finset.sum_add_distrib, hlt_sum, Finset.sum_ite_eq' Finset.univ jFin]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hp_eq : p = (j : ℝ) + δ := by dsimp [δ]; ring
      rw [hp_eq]
      nlinarith [sq_nonneg δ, Nat.cast_nonneg (α := ℝ) j]
    exact ⟨hsum1, hsum2⟩

/-- Helper concave quadratic bound on weighted outdegrees inside an oriented digraph on `d` vertices:
    if `0 ≤ α_v ≤ 1` and `∑ α_v = w`, then `∑_v α_v * outDeg_H(v) ≤ w * (d - 1/2) - w² / 2`. -/
private lemma weighted_outDeg_concave_bound {d : ℕ} (H : OrientedDigraph d)
    (α : Fin d → ℝ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1) :
    let w : ℝ := ∑ i : Fin d, α i
    ∑ i : Fin d, α i * (H.outDeg i : ℝ) ≤ w * ((d : ℝ) - 1 / 2) - w ^ 2 / 2 := by
  intro w
  -- Any subset `U` of `Fin d` has `∑_{u ∈ U} outDeg_H(u) ≤ |U|(|U|-1)/2 + |U|(d - |U|)`.
  have hsub_deg : ∀ U : Finset (Fin d),
      ∑ u ∈ U, (H.outDeg u : ℝ) ≤ (U.card : ℝ) * ((d : ℝ) - 1 / 2) - (U.card : ℝ) ^ 2 / 2 := by
    intro U
    have hsplit : ∀ u ∈ U, H.outDeg u =
        (H.outNbrs u ∩ U).card + (H.outNbrs u ∩ Uᶜ).card := fun u _ => by
      have hdj : Disjoint (H.outNbrs u ∩ U) (H.outNbrs u ∩ Uᶜ) :=
        Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdj, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ]; rfl
    have h1 : 2 * ∑ u ∈ U, (H.outNbrs u ∩ U).card ≤ U.card * (U.card - 1) := by
      have hsw : ∑ u ∈ U, (H.outNbrs u ∩ U).card =
          ∑ u ∈ U, ∑ v ∈ U, if H.adj u v = true then 1 else 0 :=
        Finset.sum_congr rfl fun u _ => by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          have : (H.outNbrs u ∩ U) = U.filter fun v => H.adj u v = true := by
            ext v; simp [OrientedDigraph.outNbrs, and_comm]
          rw [this, Finset.sum_filter]
      have hsw2 : ∑ u ∈ U, ∑ v ∈ U, (if H.adj u v = true then 1 else 0) =
          ∑ u ∈ U, ∑ v ∈ U, (if H.adj v u = true then 1 else 0) := Finset.sum_comm
      have hle : (∑ u ∈ U, ∑ v ∈ U, if H.adj u v = true then 1 else 0) +
          (∑ u ∈ U, ∑ v ∈ U, if H.adj v u = true then 1 else 0) ≤
          ∑ u ∈ U, ∑ v ∈ U, if u ≠ v then 1 else 0 := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        by_cases huv : u = v
        · subst huv; simp [H.irrefl]
        · cases h : H.adj u v
          · cases h' : H.adj v u <;> simp [huv]
          · simp [huv, H.antisymm u v h]
      have hneq : ∑ u ∈ U, ∑ v ∈ U, (if u ≠ v then 1 else 0) = U.card * (U.card - 1) := by
        calc _ = ∑ u ∈ U, (U.erase u).card := Finset.sum_congr rfl fun u _ => sum_ne_eq_card_erase U u
          _ = ∑ _u ∈ U, (U.card - 1) := Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
          _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
      omega
    have h2 : ∑ u ∈ U, (H.outNbrs u ∩ Uᶜ).card ≤ U.card * (d - U.card) := by
      calc ∑ u ∈ U, (H.outNbrs u ∩ Uᶜ).card
          ≤ ∑ _u ∈ U, Uᶜ.card := Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
        _ = U.card * Uᶜ.card := by rw [Finset.sum_const, smul_eq_mul]
        _ = U.card * (d - U.card) := by
            have := Finset.card_add_card_compl U; simp only [Fintype.card_fin] at this; congr 1; omega
    have hnat : 2 * ∑ u ∈ U, H.outDeg u ≤ U.card * (U.card - 1) + 2 * (U.card * (d - U.card)) := by
      have hs : ∑ u ∈ U, H.outDeg u =
          (∑ u ∈ U, (H.outNbrs u ∩ U).card) + ∑ u ∈ U, (H.outNbrs u ∩ Uᶜ).card := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
      omega
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    have hUle : U.card ≤ d := by
      have := Finset.card_le_univ U; simpa using this
    by_cases hU0 : U.card = 0
    · simp [Finset.card_eq_zero.mp hU0]
    · push_cast at hR
      rw [Nat.cast_sub (by omega : 1 ≤ U.card), Nat.cast_sub hUle, Nat.cast_one] at hR
      linarith
  -- Sort `Fin d` in descending order of `H.outDeg`.
  let perm : Equiv.Perm (Fin d) := Tuple.sort (fun i : Fin d => OrderDual.toDual (H.outDeg i))
  have hanti : ∀ i j : Fin d, i.val ≤ j.val → H.outDeg (perm j) ≤ H.outDeg (perm i) := fun i j hij => by
    have hmono := Tuple.monotone_sort (fun k : Fin d => OrderDual.toDual (H.outDeg k))
    exact hmono (Fin.mk_le_mk.mpr hij)
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun i _ => hα0 i
  have hwd : w ≤ (d : ℝ) := by
    calc w = ∑ i : Fin d, α i := rfl
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hα1 i
      _ = (d : ℝ) := by simp
  let j : ℕ := Nat.floor w
  have hj_le : (j : ℝ) ≤ w := Nat.floor_le hw0
  have hj_lt : w < (j : ℝ) + 1 := Nat.lt_floor_add_one w
  have hj_le_d : j ≤ d := by exact_mod_cast hj_le.trans hwd
  let δ : ℝ := w - (j : ℝ)
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ < 1 := by linarith
  by_cases hjd : j = d
  · have hw_eq : w = (d : ℝ) := by linarith [show (j : ℝ) = (d : ℝ) by exact_mod_cast hjd]
    have hα_one : ∀ i : Fin d, α i = 1 := fun i => by
      by_contra hne
      have hlt : α i < 1 := lt_of_le_of_ne (hα1 i) hne
      have : ∑ k : Fin d, α k < ∑ _k : Fin d, (1 : ℝ) :=
        Finset.sum_lt_sum (fun k _ => hα1 k) ⟨i, Finset.mem_univ _, hlt⟩
      simp at this; linarith
    have heq : ∑ i : Fin d, α i * (H.outDeg i : ℝ) = ∑ i ∈ (Finset.univ : Finset (Fin d)), (H.outDeg i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by rw [hα_one i, one_mul]
    rw [heq, hw_eq]
    simpa [Finset.card_univ] using hsub_deg Finset.univ
  · have hj_lt_d : j < d := by omega
    let β : Fin d → ℝ := fun k => if k.val < j then 1 else if k.val = j then δ else 0
    have hβ_sum : ∑ k : Fin d, β k = w := by
      have h := (suffix_weight_sum_and_rank_bound d w hw0 hwd).1
      have hpt : ∀ k : Fin d, max (0 : ℝ) (min 1 (w - (k.val : ℝ))) = β k := fun k => by
        dsimp [β]
        by_cases h1 : k.val < j
        · have : (k.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
          simp only [h1, ↓reduceIte]
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        · by_cases h2 : k.val = j
          · have hnot : ¬j < j := Nat.lt_irrefl j
            simp only [h2, hnot, ↓reduceIte]
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          · have : (j : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k.val)
            simp only [h1, h2, ↓reduceIte]
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      simp_rw [← hpt]; exact h
    let jFin : Fin d := ⟨j, hj_lt_d⟩
    -- 2-line majorization: `∑ α(perm k) * l_k ≤ ∑ β k * l_k`.
    have hmaj : ∑ i : Fin d, α i * (H.outDeg i : ℝ) ≤
        ∑ k : Fin d, β k * (H.outDeg (perm k) : ℝ) := by
      have hre : ∑ i : Fin d, α i * (H.outDeg i : ℝ) =
          ∑ k : Fin d, α (perm k) * (H.outDeg (perm k) : ℝ) :=
        (Equiv.sum_comp perm (fun i => α i * (H.outDeg i : ℝ))).symm
      rw [hre]
      have hdiff_nn : 0 ≤ ∑ k : Fin d, (β k - α (perm k)) *
          ((H.outDeg (perm k) : ℝ) - (H.outDeg (perm jFin) : ℝ)) :=
        Finset.sum_nonneg fun k _ => by
          dsimp [β]
          by_cases h1 : k.val < j
          · simp only [h1, ↓reduceIte]
            exact mul_nonneg (by linarith [hα1 (perm k)])
              (by have := hanti k jFin (by dsimp [jFin]; omega); exact_mod_cast (by omega : 0 ≤ (H.outDeg (perm k) : ℤ) - (H.outDeg (perm jFin) : ℤ)))
          · by_cases h2 : k.val = j
            · have heq : k = jFin := Fin.ext h2; subst heq; simp
            · simp only [h1, h2, ↓reduceIte]
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hα0 (perm k)])
                (by have := hanti jFin k (by dsimp [jFin]; omega); exact_mod_cast (by omega : (H.outDeg (perm k) : ℤ) - (H.outDeg (perm jFin) : ℤ) ≤ 0))
      have hexp : ∑ k : Fin d, (β k - α (perm k)) *
            ((H.outDeg (perm k) : ℝ) - (H.outDeg (perm jFin) : ℝ)) =
          (∑ k : Fin d, β k * (H.outDeg (perm k) : ℝ)) -
          (∑ k : Fin d, α (perm k) * (H.outDeg (perm k) : ℝ)) -
          ((∑ k : Fin d, β k) - (∑ k : Fin d, α (perm k))) * (H.outDeg (perm jFin) : ℝ) := by
        simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      have hα_perm : ∑ k : Fin d, α (perm k) = w := Equiv.sum_comp perm α
      rw [hβ_sum, hα_perm, sub_self, zero_mul, sub_zero] at hexp
      linarith
    -- Express `∑ β k * l_k` as convex combination `(1 - δ) S_j + δ S_{j+1}`.
    let Uj : Finset (Fin d) := (Finset.univ.filter fun k : Fin d => k.val < j).image perm
    let Uj1 : Finset (Fin d) := (Finset.univ.filter fun k : Fin d => k.val < j + 1).image perm
    have hUj_card : Uj.card = j := by
      rw [Finset.card_image_of_injective _ perm.injective]
      have hbij : (Finset.univ.filter fun k : Fin d => k.val < j).card = (Finset.univ : Finset (Fin j)).card :=
        Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    have hUj1_card : Uj1.card = j + 1 := by
      rw [Finset.card_image_of_injective _ perm.injective]
      have hbij : (Finset.univ.filter fun k : Fin d => k.val < j + 1).card = (Finset.univ : Finset (Fin (j + 1))).card :=
        Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    have hβ_comb : ∑ k : Fin d, β k * (H.outDeg (perm k) : ℝ) =
        (1 - δ) * (∑ u ∈ Uj, (H.outDeg u : ℝ)) + δ * (∑ u ∈ Uj1, (H.outDeg u : ℝ)) := by
      have hSj : ∑ u ∈ Uj, (H.outDeg u : ℝ) = ∑ k : Fin d, if k.val < j then (H.outDeg (perm k) : ℝ) else 0 := by
        rw [Finset.sum_image (fun a _ b _ h => perm.injective h), Finset.sum_filter]
      have hSj1 : ∑ u ∈ Uj1, (H.outDeg u : ℝ) = ∑ k : Fin d, if k.val < j + 1 then (H.outDeg (perm k) : ℝ) else 0 := by
        rw [Finset.sum_image (fun a _ b _ h => perm.injective h), Finset.sum_filter]
      rw [hSj, hSj1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [β]
      by_cases h1 : k.val < j
      · simp [h1, show k.val < j + 1 by omega]; ring
      · by_cases h2 : k.val = j
        · simp [h2]
        · simp [h1, h2, show ¬k.val < j + 1 by omega]
    have h1 := hsub_deg Uj
    have h2 := hsub_deg Uj1
    rw [hUj_card] at h1
    rw [hUj1_card] at h2; push_cast at h2
    have hw_eq : w = (j : ℝ) + δ := by dsimp [δ]; ring
    have hconc : (1 - δ) * ((j : ℝ) * ((d : ℝ) - 1 / 2) - (j : ℝ) ^ 2 / 2) +
        δ * (((j : ℝ) + 1) * ((d : ℝ) - 1 / 2) - ((j : ℝ) + 1) ^ 2 / 2) ≤
        w * ((d : ℝ) - 1 / 2) - w ^ 2 / 2 := by
      rw [hw_eq]; nlinarith [mul_nonneg hδ0 (by linarith : 0 ≤ 1 - δ)]
    nlinarith

/-- **Selected-Arc Double Counting in One Orientation (`V49` §1.2, Eqs. 2, 3, 5):**
    Given an Eulerian binary DTM `(T, D)` and real parameters `0 ≤ p_v ≤ d_v`, there exist
    selected incoming totals `w : Fin n → ℝ` with `0 ≤ w_x ≤ d_x`, `∑ w_x = ∑ p_v`, and
    writing `E = ∑ x, d_x * (p_x - w_x)`:
    1. `∑ v, p_v * (2 * d_v - t_v) - E ≤ (1/2) * ∑ v, p_v² + M / 2` (Eq. 2),
    2. `E + (1/2) * ∑ x, (w_x² - p_x²) ≤ (3 * M + ∑ p_v) / 2` (Eq. 5). -/
theorem eulerian_qfree4_orientation_selection_bounds {n : ℕ} (T D : OrientedDigraph n)
    (hM : IsTriangleFreeMarking T D) (hEul : D.IsEulerian)
    (p : Fin n → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hpd : ∀ v, p v ≤ (D.outDeg v : ℝ)) :
    ∃ w : Fin n → ℝ,
      (∀ x, 0 ≤ w x ∧ w x ≤ (D.outDeg x : ℝ)) ∧
      (∑ x : Fin n, w x = ∑ v : Fin n, p v) ∧
      (let E : ℝ := ∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w x)
       (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) - E ≤
         (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + (outNbrNonadjSum D : ℝ) / 2 ∧
       E + (1 / 2 : ℝ) * (∑ x : Fin n, ((w x) ^ 2 - (p x) ^ 2)) ≤
         (3 * (outNbrNonadjSum D : ℝ) + ∑ v : Fin n, p v) / 2) := by
  classical
  have hfree : ¬D.hasDirectedCycleLe 4 := triangleFreeMarking_not_hasDirectedCycleLe_four hM
  -- Choose the Liang–Xu reverse-ranked order `ord v : Fin (D.outDeg v) ≃ D.outNbrs v` for each `v`.
  have hords : ∀ v : Fin n, ∃ ord : Fin (D.outNbrs v).card ≃ D.outNbrs v,
      2 * (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0) ≤
        nonadjPairCount D (D.outNbrs v) :=
    fun v => qfree4_subset_exists_liang_xu_order D hfree (D.outNbrs v)
  choose ord hord_cost using hords
  let α : Fin n → Fin n → ℝ := fun v x =>
    if hx : x ∈ D.outNbrs v then
      max (0 : ℝ) (min 1 (p v - ((ord v).symm ⟨x, hx⟩).val))
    else 0
  have hα_bounds : ∀ v x, 0 ≤ α v x ∧ α v x ≤ 1 := fun v x => by
    dsimp [α]; split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hα_row_sum : ∀ v, ∑ x ∈ D.outNbrs v, α v x = p v := fun v => by
    calc ∑ x ∈ D.outNbrs v, α v x
        = ∑ x : D.outNbrs v, max (0 : ℝ) (min 1 (p v - ((ord v).symm x).val)) := by
            rw [← Finset.sum_coe_sort (D.outNbrs v)]
            exact Finset.sum_congr rfl fun x _ => by dsimp [α]; simp [x.2]
      _ = ∑ i : Fin (D.outNbrs v).card, max (0 : ℝ) (min 1 (p v - (i.val : ℝ))) := by
            rw [← Equiv.sum_comp (ord v)]
            exact Finset.sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]
      _ = p v := (suffix_weight_sum_and_rank_bound (D.outNbrs v).card (p v) (hp0 v) (hpd v)).1
  have hα_rank_bound : ∀ v,
      ∑ i : Fin (D.outNbrs v).card, (i.val : ℝ) * α v (ord v i).1 ≤ (p v) ^ 2 / 2 := fun v => by
    have heq : ∀ i : Fin (D.outNbrs v).card,
        α v (ord v i).1 = max (0 : ℝ) (min 1 (p v - (i.val : ℝ))) := fun i => by
      simp [α, (ord v i).2]
    simp_rw [heq]
    exact (suffix_weight_sum_and_rank_bound (D.outNbrs v).card (p v) (hp0 v) (hpd v)).2
  let w : Fin n → ℝ := fun x => ∑ v ∈ D.inNbrs x, α v x
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ (D.outDeg x : ℝ) := fun x => by
    refine ⟨Finset.sum_nonneg fun v _ => (hα_bounds v x).1, ?_⟩
    calc w x ≤ ∑ _v ∈ D.inNbrs x, (1 : ℝ) := Finset.sum_le_sum fun v _ => (hα_bounds v x).2
      _ = (D.inDeg x : ℝ) := by simp [OrientedDigraph.inDeg]
      _ = (D.outDeg x : ℝ) := by exact_mod_cast (hEul x).symm
  have hw_sum : ∑ x : Fin n, w x = ∑ v : Fin n, p v := by
    calc ∑ x : Fin n, w x
        = ∑ x : Fin n, ∑ v : Fin n, if D.adj v x = true then α v x else 0 :=
            Finset.sum_congr rfl fun x _ => by
              dsimp [w]; rw [← Finset.sum_filter]; rfl
      _ = ∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then α v x else 0 := Finset.sum_comm
      _ = ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
      _ = ∑ v : Fin n, p v := Finset.sum_congr rfl fun v _ => hα_row_sum v
  -- Define `s_{vx}, l_{vx}, g_{vx}` and their α-weighted sums `S, L, G`.
  let s_cnt (v x : Fin n) : ℕ := (D.outNbrs v ∩ D.outNbrs x).card
  let l_cnt (v x : Fin n) : ℕ := (D.outNbrs v ∩ D.inNbrs x).card
  let g_cnt (v x : Fin n) : ℕ :=
    ((D.outNbrs v).filter fun y => y ≠ x ∧ D.adj x y = false ∧ D.adj y x = false).card
  have hslg_id : ∀ v, ∀ x ∈ D.outNbrs v, s_cnt v x + l_cnt v x + g_cnt v x = D.outDeg v - 1 := fun v x hx => by
    have hdisj1 : Disjoint (D.outNbrs v ∩ D.outNbrs x) (D.outNbrs v ∩ D.inNbrs x) :=
      Finset.disjoint_left.mpr fun y h1 h2 => by
        have hxy := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have hyx := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        rw [D.antisymm x y hxy] at hyx; cases hyx
    have hdisj2 : Disjoint ((D.outNbrs v ∩ D.outNbrs x) ∪ (D.outNbrs v ∩ D.inNbrs x))
        ((D.outNbrs v).filter fun y => y ≠ x ∧ D.adj x y = false ∧ D.adj y x = false) :=
      Finset.disjoint_left.mpr fun y h1 h2 => by
        have hg := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with ha | hb
        · have := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2; rw [hg.2.1] at this; cases this
        · have := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2; rw [hg.2.2] at this; cases this
    have hunion : ((D.outNbrs v ∩ D.outNbrs x) ∪ (D.outNbrs v ∩ D.inNbrs x)) ∪
        ((D.outNbrs v).filter fun y => y ≠ x ∧ D.adj x y = false ∧ D.adj y x = false) =
        (D.outNbrs v).erase x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ((⟨hvy, hxy⟩ | ⟨hvy, hyx⟩) | ⟨hvy, hne, _, _⟩)
        · exact ⟨(fun h => by subst h; rw [D.irrefl] at hxy; cases hxy), hvy⟩
        · exact ⟨(fun h => by subst h; rw [D.irrefl] at hyx; cases hyx), hvy⟩
        · exact ⟨hne, hvy⟩
      · rintro ⟨hne, hvy⟩
        cases h1 : D.adj x y
        · cases h2 : D.adj y x
          · exact Or.inr ⟨hvy, hne, rfl, rfl⟩
          · exact Or.inl (Or.inr ⟨hvy, rfl⟩)
        · exact Or.inl (Or.inl ⟨hvy, rfl⟩)
    dsimp [s_cnt, l_cnt, g_cnt]
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
      Finset.card_erase_of_mem hx]; rfl
  let S : ℝ := ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (s_cnt v x : ℝ)
  let L : ℝ := ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (l_cnt v x : ℝ)
  let G : ℝ := ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (g_cnt v x : ℝ)
  let E : ℝ := ∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w x)
  -- (A) `S ≥ ∑ p_v (2 d_v - t_v) - E`.
  have hS_lower : (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) - E ≤ S := by
    have hpt : ∀ v, ∀ x ∈ D.outNbrs v,
        (D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ) ≤ (s_cnt v x : ℝ) := fun v x hx => by
      have hvx : D.adj v x = true := (Finset.mem_filter.mp hx).2
      have h2 := (triangleFreeMarking_iff_twoBall_subset T D hM.1 hM.2.1).mp hM
      have hsub : D.outNbrs v ∪ D.outNbrs x ⊆ T.outNbrs v := by
        intro y hy
        simp only [Finset.mem_union, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ,
          true_and] at hy ⊢
        rcases hy with hvy | hxy
        · exact hM.2.1 v y hvy
        · exact h2 v y ((D.cumBall_two_eq_true_iff v y).mpr (Or.inr ⟨x, hvx, y, hxy, rfl⟩))
      have hcu := Finset.card_union_add_card_inter (D.outNbrs v) (D.outNbrs x)
      have hle := Finset.card_le_card hsub
      have hnat : D.outDeg v + D.outDeg x ≤ T.outDeg v + s_cnt v x := by
        dsimp [s_cnt]
        change (D.outNbrs v).card + (D.outNbrs x).card ≤ (T.outNbrs v).card + _
        omega
      have hR := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at hR; linarith
    have hsum_le : ∑ v : Fin n, ∑ x ∈ D.outNbrs v,
          α v x * ((D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ)) ≤ S :=
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hpt v x hx) (hα_bounds v x).1
    have hexp : ∑ v : Fin n, ∑ x ∈ D.outNbrs v,
          α v x * ((D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ)) =
        (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) - E := by
      have h1 : ∀ v, ∑ x ∈ D.outNbrs v, α v x * ((D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ)) =
          p v * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ)) + ∑ x ∈ D.outNbrs v, α v x * (D.outDeg x : ℝ) := fun v => by
        have : ∀ x, α v x * ((D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ)) =
            α v x * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ)) + α v x * (D.outDeg x : ℝ) := fun x => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, hα_row_sum v]
      simp_rw [h1, Finset.sum_add_distrib]
      have hsw : ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (D.outDeg x : ℝ) =
          ∑ x : Fin n, (D.outDeg x : ℝ) * w x := by
        calc ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (D.outDeg x : ℝ)
            = ∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then α v x * (D.outDeg x : ℝ) else 0 :=
                Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
          _ = ∑ x : Fin n, ∑ v : Fin n, if D.adj v x = true then α v x * (D.outDeg x : ℝ) else 0 :=
                Finset.sum_comm
          _ = ∑ x : Fin n, ∑ v ∈ D.inNbrs x, α v x * (D.outDeg x : ℝ) :=
                Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter]; rfl
          _ = ∑ x : Fin n, (D.outDeg x : ℝ) * w x :=
                Finset.sum_congr rfl fun x _ => by dsimp [w]; rw [← Finset.sum_mul, mul_comm]
      rw [hsw]
      dsimp [E]
      rw [← Finset.sum_sub_distrib]
      have h2 : ∑ v : Fin n, p v * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ)) +
          ∑ x : Fin n, (D.outDeg x : ℝ) * w x =
          ∑ v : Fin n, (p v * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ)) + (D.outDeg v : ℝ) * w v) :=
        (Finset.sum_add_distrib).symm
      rw [h2]
      exact Finset.sum_congr rfl fun v _ => by ring
    linarith
  -- (B) `S ≤ (1/2) ∑ p_v² + M/2` and (C) `S + G ≤ (1/2) ∑ p_v² + 3 M/2`.
  have hS_upper : S ≤ (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + (outNbrNonadjSum D : ℝ) / 2 := by
    have hper : ∀ v : Fin n,
        ∑ x ∈ D.outNbrs v, α v x * (s_cnt v x : ℝ) ≤
          (p v) ^ 2 / 2 + (nonadjPairCount D (D.outNbrs v) : ℝ) / 2 := fun v => by
      have hre : ∑ x ∈ D.outNbrs v, α v x * (s_cnt v x : ℝ) =
          ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * (s_cnt v (ord v i).1 : ℝ) := by
        rw [← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
      rw [hre]
      have hcnt_le : ∀ i : Fin (D.outNbrs v).card,
          (s_cnt v (ord v i).1 : ℝ) ≤ (i.val : ℝ) +
            ∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0 := fun i => by
        have hnat : s_cnt v (ord v i).1 ≤ i.val +
            ∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0 := by
          have hs_eq : s_cnt v (ord v i).1 =
              ∑ j : Fin (D.outNbrs v).card, if D.adj (ord v i).1 (ord v j).1 = true then 1 else 0 := by
            dsimp [s_cnt]
            have hf : D.outNbrs v ∩ D.outNbrs (ord v i).1 =
                (D.outNbrs v).filter fun y => D.adj (ord v i).1 y = true := by
              ext y; simp [OrientedDigraph.outNbrs]
            rw [hf, Finset.card_filter, ← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
          rw [hs_eq]
          have hsplit : ∀ j : Fin (D.outNbrs v).card,
              (if D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) ≤
              (if j.val < i.val then 1 else 0) +
              (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) := fun j => by
            rcases lt_trichotomy j.val i.val with h1 | h2 | h3
            · by_cases ha : D.adj (ord v i).1 (ord v j).1 = true <;> simp [h1, show ¬i.val < j.val by omega, ha]
            · have : j = i := Fin.ext h2; subst this; simp [D.irrefl]
            · by_cases ha : D.adj (ord v i).1 (ord v j).1 = true <;> simp [h3, show ¬j.val < i.val by omega, ha]
          have hlt_card : ∑ j : Fin (D.outNbrs v).card, (if j.val < i.val then 1 else 0) = i.val := by
            rw [← Finset.card_filter]
            have hbij : (Finset.univ.filter fun j : Fin (D.outNbrs v).card => j.val < i.val).card =
                (Finset.univ : Finset (Fin i.val)).card :=
              Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
            rw [hbij, Finset.card_fin]
          calc ∑ j, (if D.adj (ord v i).1 (ord v j).1 = true then 1 else 0)
              ≤ ∑ j, ((if j.val < i.val then 1 else 0) +
                  (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0)) :=
                Finset.sum_le_sum fun j _ => hsplit j
            _ = _ := by rw [Finset.sum_add_distrib, hlt_card]
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR
        exact hR
      calc ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * (s_cnt v (ord v i).1 : ℝ)
          ≤ ∑ i : Fin (D.outNbrs v).card,
              α v (ord v i).1 * ((i.val : ℝ) +
                ∑ j : Fin (D.outNbrs v).card,
                  if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcnt_le i) (hα_bounds v _).1
        _ = (∑ i : Fin (D.outNbrs v).card, (i.val : ℝ) * α v (ord v i).1) +
            (∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 *
              ∑ j : Fin (D.outNbrs v).card,
                if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ ≤ (p v) ^ 2 / 2 +
            (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) := by
              refine add_le_add (hα_rank_bound v) (Finset.sum_le_sum fun i _ => ?_)
              have hnn : 0 ≤ ∑ j : Fin (D.outNbrs v).card,
                  if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
              calc α v (ord v i).1 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hα_bounds v _).2 hnn
                _ = _ := one_mul _
        _ ≤ (p v) ^ 2 / 2 + (nonadjPairCount D (D.outNbrs v) : ℝ) / 2 := by
              have hcR := (Nat.cast_le (α := ℝ)).mpr (hord_cost v)
              push_cast at hcR
              linarith
    calc S ≤ ∑ v : Fin n, ((p v) ^ 2 / 2 + (nonadjPairCount D (D.outNbrs v) : ℝ) / 2) :=
          Finset.sum_le_sum fun v _ => hper v
      _ = (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + (outNbrNonadjSum D : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
          unfold outNbrNonadjSum; push_cast; ring
  have hSG_upper : S + G ≤ (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + 3 * (outNbrNonadjSum D : ℝ) / 2 := by
    have hper : ∀ v : Fin n,
        ∑ x ∈ D.outNbrs v, α v x * ((s_cnt v x : ℝ) + (g_cnt v x : ℝ)) ≤
          (p v) ^ 2 / 2 + 3 * (nonadjPairCount D (D.outNbrs v) : ℝ) / 2 := fun v => by
      have hre : ∑ x ∈ D.outNbrs v, α v x * ((s_cnt v x : ℝ) + (g_cnt v x : ℝ)) =
          ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * ((s_cnt v (ord v i).1 : ℝ) + (g_cnt v (ord v i).1 : ℝ)) := by
        rw [← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
      rw [hre]
      have hcnt_le : ∀ i : Fin (D.outNbrs v).card,
          (s_cnt v (ord v i).1 : ℝ) + (g_cnt v (ord v i).1 : ℝ) ≤ (i.val : ℝ) +
            (∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) +
            (∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0) := fun i => by
        have hnat : s_cnt v (ord v i).1 + g_cnt v (ord v i).1 ≤ i.val +
            (∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) +
            (∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) := by
          have hsg_eq : s_cnt v (ord v i).1 + g_cnt v (ord v i).1 =
              ∑ j : Fin (D.outNbrs v).card,
                if j ≠ i ∧ D.adj (ord v j).1 (ord v i).1 = false then 1 else 0 := by
            have hdj : Disjoint (D.outNbrs v ∩ D.outNbrs (ord v i).1)
                ((D.outNbrs v).filter fun y => y ≠ (ord v i).1 ∧ D.adj (ord v i).1 y = false ∧
                  D.adj y (ord v i).1 = false) :=
              Finset.disjoint_left.mpr fun y h1 h2 => by
                have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
                rw [(Finset.mem_filter.mp h2).2.2.1] at this; cases this
            have hun : (D.outNbrs v ∩ D.outNbrs (ord v i).1) ∪
                ((D.outNbrs v).filter fun y => y ≠ (ord v i).1 ∧ D.adj (ord v i).1 y = false ∧
                  D.adj y (ord v i).1 = false) =
                (D.outNbrs v).filter fun y => y ≠ (ord v i).1 ∧ D.adj y (ord v i).1 = false := by
              ext y
              simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.outNbrs,
                Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨hvy, hxy⟩ | ⟨hvy, hne, _, hyx⟩)
                · exact ⟨hvy, (fun h => by subst h; rw [D.irrefl] at hxy; cases hxy), D.antisymm _ _ hxy⟩
                · exact ⟨hvy, hne, hyx⟩
              · rintro ⟨hvy, hne, hyx⟩
                cases hxy : D.adj (ord v i).1 y
                · exact Or.inr ⟨hvy, hne, rfl, hyx⟩
                · exact Or.inl ⟨hvy, rfl⟩
            dsimp [s_cnt, g_cnt]
            rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_filter,
              ← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
            refine Finset.sum_congr rfl fun j _ => by
              have hne : (ord v j).1 ≠ (ord v i).1 ↔ j ≠ i :=
                ⟨fun h heq => h (congrArg (fun k => (ord v k).1) heq),
                 fun h heq => h ((ord v).injective (Subtype.ext heq))⟩
              simp [hne]
          rw [hsg_eq]
          have hsplit : ∀ j : Fin (D.outNbrs v).card,
              (if j ≠ i ∧ D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) ≤
              (if j.val < i.val then 1 else 0) +
              (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) +
              (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) := fun j => by
            rcases lt_trichotomy j.val i.val with h1 | h2 | h3
            · by_cases ha : j ≠ i ∧ D.adj (ord v j).1 (ord v i).1 = false <;>
                simp [h1, show ¬i.val < j.val by omega, ha]
            · have : j = i := Fin.ext h2; subst this; simp
            · cases hxy : D.adj (ord v i).1 (ord v j).1 <;>
              cases hyx : D.adj (ord v j).1 (ord v i).1 <;>
                simp [h3, show ¬j.val < i.val by omega, show j ≠ i by intro h; rw [h] at h3; omega]
          have hlt_card : ∑ j : Fin (D.outNbrs v).card, (if j.val < i.val then 1 else 0) = i.val := by
            rw [← Finset.card_filter]
            have hbij : (Finset.univ.filter fun j : Fin (D.outNbrs v).card => j.val < i.val).card =
                (Finset.univ : Finset (Fin i.val)).card :=
              Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
            rw [hbij, Finset.card_fin]
          calc _ ≤ ∑ j, ((if j.val < i.val then 1 else 0) +
                    (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) +
                    (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                      D.adj (ord v j).1 (ord v i).1 = false then 1 else 0)) :=
                Finset.sum_le_sum fun j _ => hsplit j
            _ = _ := by simp_rw [Finset.sum_add_distrib, hlt_card]
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR
        exact hR
      -- Sum of unordered nonadjacent pairs with `i < j` equals `nonadjPairCount D (D.outNbrs v)`!
      have hgap_ord : (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
          if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
            D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
          nonadjPairCount D (D.outNbrs v) := by
        have h2 : 2 * (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
              D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
            2 * nonadjPairCount D (D.outNbrs v) := by
          rw [two_mul_nonadjPairCount]
          unfold orderedNonadjCount
          have hsw : (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
                if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
              ∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
                if j.val < i.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              by_cases h1 : j.val < i.val <;>
                by_cases h2 : D.adj (ord v i).1 (ord v j).1 = false <;>
                by_cases h3 : D.adj (ord v j).1 (ord v i).1 = false <;>
                simp [h1, h2, h3]
          have hsum : (∑ i, ∑ j, if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) +
              (∑ i, ∑ j, if j.val < i.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
              ∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
                if i ≠ j ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0 := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rcases lt_trichotomy i.val j.val with h1 | h2 | h3
            · have hne : i ≠ j := fun h => by rw [h] at h1; omega
              by_cases ha : D.adj (ord v i).1 (ord v j).1 = false ∧ D.adj (ord v j).1 (ord v i).1 = false <;>
                simp [h1, hne, show ¬j.val < i.val by omega, ha]
            · have : i = j := Fin.ext h2; subst this; simp
            · have hne : i ≠ j := fun h => by rw [h] at h3; omega
              by_cases ha : D.adj (ord v i).1 (ord v j).1 = false ∧ D.adj (ord v j).1 (ord v i).1 = false <;>
                simp [h3, hne, show ¬i.val < j.val by omega, ha]
          have heq_ord : ∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
                (if i ≠ j ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
              ∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v,
                (if u ≠ x ∧ D.adj u x = false ∧ D.adj x u = false then 1 else 0) := by
            calc _ = ∑ i, ∑ j, (if (ord v i).1 ≠ (ord v j).1 ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                    D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                    by_cases hij : i = j
                    · subst hij; simp
                    · have hne : (ord v i).1 ≠ (ord v j).1 := fun h => hij ((ord v).injective (Subtype.ext h))
                      simp [hij, hne]
              _ = ∑ u : D.outNbrs v, ∑ x : D.outNbrs v,
                    (if u.1 ≠ x.1 ∧ D.adj u.1 x.1 = false ∧ D.adj x.1 u.1 = false then 1 else 0) := by
                  rw [Equiv.sum_comp (ord v) (fun u : D.outNbrs v => ∑ j : Fin (D.outNbrs v).card,
                    if u.1 ≠ (ord v j).1 ∧ D.adj u.1 (ord v j).1 = false ∧
                      D.adj (ord v j).1 u.1 = false then 1 else 0)]
                  exact Finset.sum_congr rfl fun u _ =>
                    Equiv.sum_comp (ord v) (fun x : D.outNbrs v =>
                      if u.1 ≠ x.1 ∧ D.adj u.1 x.1 = false ∧ D.adj x.1 u.1 = false then 1 else 0)
              _ = _ := by
                  rw [Finset.sum_coe_sort (D.outNbrs v) (fun u => ∑ x : D.outNbrs v,
                    if u ≠ x.1 ∧ D.adj u x.1 = false ∧ D.adj x.1 u = false then 1 else 0)]
                  exact Finset.sum_congr rfl fun u _ =>
                    Finset.sum_coe_sort (D.outNbrs v) (fun x =>
                      if u ≠ x ∧ D.adj u x = false ∧ D.adj x u = false then 1 else 0)
          omega
        omega
      calc ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * ((s_cnt v (ord v i).1 : ℝ) + (g_cnt v (ord v i).1 : ℝ))
          ≤ ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * ((i.val : ℝ) +
              (∑ j : Fin (D.outNbrs v).card,
                if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) +
              (∑ j : Fin (D.outNbrs v).card,
                if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcnt_le i) (hα_bounds v _).1
        _ = (∑ i, (i.val : ℝ) * α v (ord v i).1) +
            (∑ i, α v (ord v i).1 * ∑ j,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) +
            (∑ i, α v (ord v i).1 * ∑ j,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 2; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ ≤ (p v) ^ 2 / 2 +
            (∑ i, ∑ j, if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) +
            (∑ i, ∑ j, if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
              D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0) := by
              refine add_le_add (add_le_add (hα_rank_bound v) (Finset.sum_le_sum fun i _ => ?_))
                (Finset.sum_le_sum fun i _ => ?_)
              · have hnn : 0 ≤ ∑ j : Fin (D.outNbrs v).card,
                    if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0 :=
                  Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
                calc α v (ord v i).1 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hα_bounds v _).2 hnn
                  _ = _ := one_mul _
              · have hnn : 0 ≤ ∑ j : Fin (D.outNbrs v).card,
                    if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                      D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0 :=
                  Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
                calc α v (ord v i).1 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hα_bounds v _).2 hnn
                  _ = _ := one_mul _
        _ ≤ (p v) ^ 2 / 2 + 3 * (nonadjPairCount D (D.outNbrs v) : ℝ) / 2 := by
              have hcR := (Nat.cast_le (α := ℝ)).mpr (hord_cost v)
              push_cast at hcR
              have hgR := congrArg (Nat.cast (R := ℝ)) hgap_ord
              push_cast at hgR
              linarith
    have hSG_eq : S + G = ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * ((s_cnt v x : ℝ) + (g_cnt v x : ℝ)) := by
      dsimp [S, G]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hSG_eq]
    calc _ ≤ ∑ v : Fin n, ((p v) ^ 2 / 2 + 3 * (nonadjPairCount D (D.outNbrs v) : ℝ) / 2) :=
          Finset.sum_le_sum fun v _ => hper v
      _ = (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + 3 * (outNbrNonadjSum D : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
          unfold outNbrNonadjSum; push_cast; ring
  -- (D) `L ≤ ∑_x (w_x (d_x - 1/2) - w_x² / 2)`.
  have hL_upper : L ≤ ∑ x : Fin n, (w x * ((D.outDeg x : ℝ) - 1 / 2) - (w x) ^ 2 / 2) := by
    have hL_sw : L = ∑ x : Fin n, ∑ v ∈ D.inNbrs x, α v x * (l_cnt v x : ℝ) := by
      dsimp [L]
      calc ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (l_cnt v x : ℝ)
          = ∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then α v x * (l_cnt v x : ℝ) else 0 :=
              Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
        _ = ∑ x : Fin n, ∑ v : Fin n, if D.adj v x = true then α v x * (l_cnt v x : ℝ) else 0 := Finset.sum_comm
        _ = ∑ x : Fin n, ∑ v ∈ D.inNbrs x, α v x * (l_cnt v x : ℝ) :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter]; rfl
    rw [hL_sw]
    refine Finset.sum_le_sum fun x _ => ?_
    let eI : Fin (D.inNbrs x).card ≃ D.inNbrs x := (D.inNbrs x).equivFin.symm
    let Hx : OrientedDigraph (D.inNbrs x).card := inducedDigraph D fun i => (eI i).1
    let αx : Fin (D.inNbrs x).card → ℝ := fun i => α (eI i).1 x
    have hbd := weighted_outDeg_concave_bound Hx αx
      (fun i => (hα_bounds _ _).1) (fun i => (hα_bounds _ _).2)
    have hwx_eq : ∑ i : Fin (D.inNbrs x).card, αx i = w x := by
      dsimp [αx, w]
      rw [Equiv.sum_comp eI (fun u : D.inNbrs x => α u.1 x),
        Finset.sum_coe_sort (D.inNbrs x) (fun v => α v x)]
    have hdeg_eq : ∀ i : Fin (D.inNbrs x).card, Hx.outDeg i = l_cnt (eI i).1 x := fun i => by
      dsimp [Hx, l_cnt, OrientedDigraph.outDeg, OrientedDigraph.outNbrs, inducedDigraph]
      exact Finset.card_bij (fun j _ => (eI j).1)
        (fun j hj => Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (eI j).2⟩)
        (fun a _ b _ h => eI.injective (Subtype.ext h))
        (fun y hy => ⟨eI.symm ⟨y, (Finset.mem_inter.mp hy).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2⟩,
          by simp⟩)
    have hsum_eq : ∑ v ∈ D.inNbrs x, α v x * (l_cnt v x : ℝ) =
        ∑ i : Fin (D.inNbrs x).card, αx i * (Hx.outDeg i : ℝ) := by
      rw [← Finset.sum_coe_sort (D.inNbrs x), ← Equiv.sum_comp eI]
      exact Finset.sum_congr rfl fun i _ => by rw [hdeg_eq i]
    have hcard_eq : ((D.inNbrs x).card : ℝ) = (D.outDeg x : ℝ) := by exact_mod_cast (hEul x).symm
    rw [hsum_eq, ← hcard_eq, ← hwx_eq]; exact hbd
  -- (E) `S + G + L = ∑ p_v (d_v - 1)` -> Eq. (5)!
  have hSGL : S + G + L = ∑ v : Fin n, p v * ((D.outDeg v : ℝ) - 1) := by
    dsimp [S, G, L]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hv : D.outDeg v = 0
    · have hemp : D.outNbrs v = ∅ := Finset.card_eq_zero.mp hv
      have hpv0 : p v = 0 := le_antisymm (by simpa [hv] using hpd v) (hp0 v)
      simp [hemp, hpv0]
    · calc ∑ x ∈ D.outNbrs v, (α v x * (s_cnt v x : ℝ) + α v x * (g_cnt v x : ℝ) + α v x * (l_cnt v x : ℝ))
          = ∑ x ∈ D.outNbrs v, α v x * ((D.outDeg v : ℝ) - 1) :=
              Finset.sum_congr rfl fun x hx => by
                have hid := hslg_id v x hx
                have hR : (s_cnt v x : ℝ) + (l_cnt v x : ℝ) + (g_cnt v x : ℝ) = (D.outDeg v : ℝ) - 1 := by
                  have h1 := congrArg (Nat.cast (R := ℝ)) hid
                  push_cast at h1; rw [Nat.cast_sub (by omega : 1 ≤ D.outDeg v), Nat.cast_one] at h1
                  exact h1
                linear_combination α v x * hR
        _ = p v * ((D.outDeg v : ℝ) - 1) := by rw [← Finset.sum_mul, hα_row_sum v]
  have hEq5 : E + (1 / 2 : ℝ) * (∑ x : Fin n, ((w x) ^ 2 - (p x) ^ 2)) ≤
      (3 * (outNbrNonadjSum D : ℝ) + ∑ v : Fin n, p v) / 2 := by
    have hL_exp : ∑ x : Fin n, (w x * ((D.outDeg x : ℝ) - 1 / 2) - (w x) ^ 2 / 2) =
        (∑ x : Fin n, (D.outDeg x : ℝ) * w x) - (1 / 2 : ℝ) * (∑ x : Fin n, w x) -
          (1 / 2 : ℝ) * (∑ x : Fin n, (w x) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hSGL_exp : ∑ v : Fin n, p v * ((D.outDeg v : ℝ) - 1) =
        (∑ v : Fin n, (D.outDeg v : ℝ) * p v) - ∑ v : Fin n, p v := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun v _ => by ring
    have hE_exp : E = (∑ x : Fin n, (D.outDeg x : ℝ) * p x) - ∑ x : Fin n, (D.outDeg x : ℝ) * w x := by
      dsimp [E]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hsq_exp : ∑ x : Fin n, ((w x) ^ 2 - (p x) ^ 2) =
        (∑ x : Fin n, (w x) ^ 2) - ∑ x : Fin n, (p x) ^ 2 := Finset.sum_sub_distrib _ _
    linarith [hSG_upper, hL_upper, hSGL, hL_exp, hSGL_exp, hE_exp, hsq_exp, hw_sum]
  exact ⟨w, hw_bounds, hw_sum, by linarith, hEq5⟩

/-- **Averaged Two-Orientation Selection Bound (`V49` §1.2, Eq. 4):**
    Averaging `eulerian_qfree4_orientation_selection_bounds` over `(T, D)` and `(T.rev, D.rev)`
    cancels tournament degrees via `t_v(T) + t_v(T.rev) = n - 1 < n`. -/
theorem eulerian_qfree4_averaged_selection_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hEul : D.IsEulerian)
    (p : Fin n → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hpd : ∀ v, p v ≤ (D.outDeg v : ℝ)) :
    ∃ (w₁ w₂ : Fin n → ℝ),
      (∀ x, 0 ≤ w₁ x ∧ w₁ x ≤ (D.outDeg x : ℝ)) ∧
      (∀ x, 0 ≤ w₂ x ∧ w₂ x ≤ (D.outDeg x : ℝ)) ∧
      (∑ x : Fin n, w₁ x = ∑ v : Fin n, p v) ∧
      (∑ x : Fin n, w₂ x = ∑ v : Fin n, p v) ∧
      (let E₁ : ℝ := ∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₁ x)
       let E₂ : ℝ := ∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₂ x)
       (∑ v : Fin n, (p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - (p v) ^ 2 / 2)) ≤
         (outNbrNonadjSum D : ℝ) / 2 + (E₁ + E₂) / 2 ∧
       E₁ + (1 / 2 : ℝ) * (∑ x : Fin n, ((w₁ x) ^ 2 - (p x) ^ 2)) ≤
         (3 * (outNbrNonadjSum D : ℝ) + ∑ v : Fin n, p v) / 2 ∧
       E₂ + (1 / 2 : ℝ) * (∑ x : Fin n, ((w₂ x) ^ 2 - (p x) ^ 2)) ≤
         (3 * (outNbrNonadjSum D : ℝ) + ∑ v : Fin n, p v) / 2) := by
  obtain ⟨T, hM⟩ := qfree4_exists_host_tournament D hfree
  have hM_rev : IsTriangleFreeMarking T.rev D.rev :=
    ⟨fun u v huv => (hM.1 v u huv.symm),
     fun u v h => hM.2.1 v u h,
     fun u v w h1 h2 h3 ⟨ha1, ha2⟩ => hM.2.2 w v u h2 h1 h3 ⟨ha2, ha1⟩⟩
  have hEul_rev : D.rev.IsEulerian := fun v => (hEul v).symm
  have hdeg_rev : ∀ v : Fin n, D.rev.outDeg v = D.outDeg v := fun v => (hEul v).symm
  obtain ⟨w₁, hw1_b, hw1_s, h1_eq2, h1_eq5⟩ :=
    eulerian_qfree4_orientation_selection_bounds T D hM hEul p hp0 hpd
  obtain ⟨w₂, hw2_b, hw2_s, h2_eq2, h2_eq5⟩ :=
    eulerian_qfree4_orientation_selection_bounds T.rev D.rev hM_rev hEul_rev p hp0
      (fun v => by rw [hdeg_rev v]; exact hpd v)
  simp_rw [hdeg_rev, eulerian_outNbrNonadjSum_rev D hEul] at hw2_b h2_eq2 h2_eq5
  have ht_sum : ∀ v : Fin n, (T.outDeg v : ℝ) + (T.rev.outDeg v : ℝ) ≤ (n : ℝ) := fun v => by
    have hdj : Disjoint (T.outNbrs v) (T.inNbrs v) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have := T.antisymm v u (Finset.mem_filter.mp h1).2
        rw [(Finset.mem_filter.mp h2).2] at this; cases this
    have hle : T.outDeg v + T.inDeg v ≤ n := by
      change (T.outNbrs v).card + (T.inNbrs v).card ≤ n
      rw [← Finset.card_union_of_disjoint hdj]
      exact (Finset.card_le_univ _).trans (by simp)
    have hR := (Nat.cast_le (α := ℝ)).mpr hle
    push_cast at hR; exact hR
  have havg : (∑ v : Fin n, (p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - (p v) ^ 2 / 2)) ≤
      (outNbrNonadjSum D : ℝ) / 2 +
        ((∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₁ x)) +
         (∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₂ x))) / 2 := by
    have hstep : 2 * (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2)) ≤
        (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) +
        (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.rev.outDeg v : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => by nlinarith [ht_sum v, hp0 v]
    have hsub : ∑ v : Fin n, (p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - (p v) ^ 2 / 2) =
        (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2)) -
          (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]; ring
    linarith [hstep, h1_eq2, h2_eq2, hsub]
  exact ⟨w₁, w₂, hw1_b, hw2_b, hw1_s, hw2_s, havg, h1_eq5, h2_eq5⟩

/-! ### Part 4 — Low-Degree Correction, Regular `< 5 / 18`, and Weighted-Eulerian `< 9 / 8` -/

/-- Exact quadratic-root density constant `ρ = (120 + √3935) / 650 ≈ 0.281122428`. -/
noncomputable def eulerianNineEighthsRho : ℝ :=
  (120 + Real.sqrt 3935) / 650

lemma eulerianNineEighthsRho_gt_seven_twentyfifths : (7 / 25 : ℝ) < eulerianNineEighthsRho := by
  unfold eulerianNineEighthsRho
  have hs : (62 : ℝ) < Real.sqrt 3935 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 62)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma eulerianNineEighthsRho_lt : eulerianNineEighthsRho < 9 / 32 := by
  unfold eulerianNineEighthsRho
  have hs : Real.sqrt 3935 < 1005 / 16 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1005 / 16)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma four_mul_eulerianNineEighthsRho_eq :
    4 * eulerianNineEighthsRho = 2 * (120 + Real.sqrt 3935) / 325 := by
  unfold eulerianNineEighthsRho; ring

lemma four_mul_eulerianNineEighthsRho_lt_nine_eighths :
    4 * eulerianNineEighthsRho < 9 / 8 := by
  linarith [eulerianNineEighthsRho_lt]

/-- **Unconditional Doubly `d`-Regular `QFree(4)` Bound (`V49` §1.3):**
    Every nonempty doubly `d`-regular `4`-cycle-free oriented digraph on `n` vertices satisfies
    `18 * d < 5 * n` (i.e. `d < 5n / 18 ≈ 0.277778 n`). -/
theorem doublyRegular_qfree4_lt_five_eighteenths {n d : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (hregOut : ∀ v : Fin n, D.outDeg v = d) (hregIn : ∀ v : Fin n, D.inDeg v = d) :
    18 * d < 5 * n := by
  have hEul : D.IsEulerian := fun v => by
    change D.outDeg v = D.inDeg v; rw [hregOut v, hregIn v]
  have hd_half : (d : ℝ) ≤ (n : ℝ) / 2 := by
    have h0 : D.outDeg ⟨0, hn⟩ + D.inDeg ⟨0, hn⟩ ≤ n - 1 := by
      have hdj : Disjoint (D.outNbrs ⟨0, hn⟩) (D.inNbrs ⟨0, hn⟩) :=
        Finset.disjoint_left.mpr fun u h1 h2 => by
          have := D.antisymm _ _ (Finset.mem_filter.mp h1).2
          rw [(Finset.mem_filter.mp h2).2] at this; cases this
      have hsub : D.outNbrs ⟨0, hn⟩ ∪ D.inNbrs ⟨0, hn⟩ ⊆ Finset.univ.erase ⟨0, hn⟩ := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_union.mp hu with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; cases this
        · have := (Finset.mem_filter.mp h2).2; rw [D.irrefl] at this; cases this
      change (D.outNbrs ⟨0, hn⟩).card + (D.inNbrs ⟨0, hn⟩).card ≤ n - 1
      rw [← Finset.card_union_of_disjoint hdj]
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
    rw [hregOut ⟨0, hn⟩, hregIn ⟨0, hn⟩] at h0
    have hR : (2 * d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ n)
    linarith
  let p0 : ℝ := max (0 : ℝ) (2 * (d : ℝ) - (n : ℝ) / 2)
  have hp0_nn : 0 ≤ p0 := le_max_left _ _
  have hp0_le : p0 ≤ (d : ℝ) := max_le (Nat.cast_nonneg d) (by linarith)
  obtain ⟨w₁, w₂, _, _, hw1_s, hw2_s, havg, _, _⟩ :=
    eulerian_qfree4_averaged_selection_bound D hfree hEul (fun _ => p0) (fun _ => hp0_nn)
      (fun v => by rw [hregOut v]; exact hp0_le)
  have hE1 : ∑ x : Fin n, (D.outDeg x : ℝ) * (p0 - w₁ x) = 0 := by
    simp_rw [hregOut, ← Finset.mul_sum, Finset.sum_sub_distrib, hw1_s, sub_self, mul_zero]
  have hE2 : ∑ x : Fin n, (D.outDeg x : ℝ) * (p0 - w₂ x) = 0 := by
    simp_rw [hregOut, ← Finset.mul_sum, Finset.sum_sub_distrib, hw2_s, sub_self, mul_zero]
  have hM_ge : (n : ℝ) * p0 ^ 2 ≤ (outNbrNonadjSum D : ℝ) := by
    have hphi : ∑ v : Fin n, (p0 * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - p0 ^ 2 / 2) =
        (n : ℝ) * p0 ^ 2 / 2 := by
      have hterm : p0 * (2 * (d : ℝ) - (n : ℝ) / 2) - p0 ^ 2 / 2 = p0 ^ 2 / 2 := by
        dsimp [p0]; by_cases h : 0 ≤ 2 * (d : ℝ) - (n : ℝ) / 2
        · rw [max_eq_right h]; ring
        · rw [max_eq_left (le_of_not_ge h)]; ring
      calc ∑ v : Fin n, (p0 * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - p0 ^ 2 / 2)
          = ∑ _v : Fin n, (p0 ^ 2 / 2) := Finset.sum_congr rfl fun v _ => by rw [hregOut v]; exact hterm
        _ = (n : ℝ) * p0 ^ 2 / 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    linarith [havg, hE1, hE2, hphi]
  have hcnt := eulerian_qfree4_marked_neighborhood_count D hfree hEul
  have hD_eq : ∑ v : Fin n, (D.outDeg v : ℝ) ^ 2 = (n : ℝ) * (d : ℝ) ^ 2 := by
    simp [hregOut]
  have harc_eq : (arcCount D : ℝ) = (n : ℝ) * (d : ℝ) := by
    rw [arcCount_eq_sum_outDeg]; simp [hregOut]
  rw [hD_eq, harc_eq] at hcnt
  by_contra hge
  have hd_ge : (5 : ℝ) * (n : ℝ) ≤ 18 * (d : ℝ) := by exact_mod_cast (by omega : 5 * n ≤ 18 * d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0_eq : p0 = 2 * (d : ℝ) - (n : ℝ) / 2 := max_eq_right (by linarith)
  have hquad : (n : ℝ) ^ 2 / 12 ≤ (d : ℝ) ^ 2 + 2 * p0 ^ 2 := by
    rw [hp0_eq]
    have h1 : (5 * (n : ℝ) / 18) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    have h2 : ((n : ℝ) / 18) ^ 2 ≤ (2 * (d : ℝ) - (n : ℝ) / 2) ^ 2 := by nlinarith
    nlinarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith [hcnt, hM_ge, hquad, hn_pos, hd_nn]

/-- Pointwise low-degree correction inequality (`V49` §1.3, Eq. 7) isolated for fast elaboration. -/
private lemma low_degree_correction_pt (dv d n wv : ℝ)
    (hn0 : 0 ≤ n) (hd_ge : 7 * n / 25 ≤ d) (hw0 : 0 ≤ wv) (hw_le : wv ≤ dv) :
    let h : ℝ := 11 * n / 50
    let b : ℝ := 15 / 4
    let m : ℝ := n / 2
    let pv : ℝ := max 0 (dv - h)
    let tpv : ℝ := max 0 (h - dv)
    let phi : ℝ → ℝ := fun x => x * (2 * dv - m) - x ^ 2 / 2
    phi (dv - h) - phi pv ≤ (wv - pv - b * (d - dv)) ^ 2 / (2 * b) + tpv * wv / b := by
  intro h b m pv tpv phi
  by_cases hdv : h ≤ dv
  · have hpv : pv = dv - h := max_eq_right (by linarith)
    rw [hpv, sub_self]
    have htp0 : 0 ≤ tpv := le_max_left _ _
    have hb_pos : (0 : ℝ) < b := by dsimp [b]; norm_num
    exact add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg htp0 hw0) hb_pos.le)
  · let t : ℝ := h - dv
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have hpv : pv = 0 := max_eq_left (by linarith)
    have htpv : tpv = t := max_eq_right ht_pos.le
    let g : ℝ := d - h
    have hg_ge : m - 2 * h ≤ g := by dsimp [g, m, h]; linarith
    have hbg_ge : h ≤ b * g := by dsimp [g, b, h]; linarith
    have hR_id : (wv - pv - b * (d - dv)) ^ 2 / (2 * b) + tpv * wv / b =
        t * g + (1 - 1 / (2 * b)) * t ^ 2 + (wv - b * (g + t) + t) ^ 2 / (2 * b) := by
      rw [hpv, htpv]; dsimp [g, t, b]; ring
    have hneg : wv - b * (g + t) + t ≤ -(b * t) := by
      have hw_t : wv ≤ h - t := by dsimp [t]; linarith
      linarith
    have hbt_pos : 0 < b * t := by dsimp [b]; linarith
    have hsq_ge : (b * t) ^ 2 ≤ (wv - b * (g + t) + t) ^ 2 := by nlinarith
    have hdiv : (b * t) ^ 2 / (2 * b) ≤ (wv - b * (g + t) + t) ^ 2 / (2 * b) :=
      div_le_div_of_nonneg_right hsq_ge (by dsimp [b]; norm_num)
    have hphi_eq : phi (dv - h) - phi pv = t * (m - 2 * h) + (3 / 2 : ℝ) * t ^ 2 := by
      rw [hpv]; dsimp [phi, t]; ring
    have hcoeff : (3 / 2 : ℝ) * t ^ 2 ≤ (1 - 1 / (2 * b)) * t ^ 2 + (b * t) ^ 2 / (2 * b) := by
      have hid : (1 - 1 / (2 * b)) * t ^ 2 + (b * t) ^ 2 / (2 * b) - (3 / 2 : ℝ) * t ^ 2 =
          (149 / 120 : ℝ) * t ^ 2 := by dsimp [b]; ring
      nlinarith [sq_nonneg t]
    have htg : t * (m - 2 * h) ≤ t * g := mul_le_mul_of_nonneg_left hg_ge ht_pos.le
    rw [hphi_eq, hR_id]; linarith

/-- Pure quadratic root inequality isolated for fast elaboration. -/
private lemma rho_quad_root_lt (z : ℝ) (hz : 7 / 25 ≤ z)
    (hpoly : (13 / 3 : ℝ) * z ^ 2 - (8 / 5 : ℝ) * z + 161 / 1500 < 0) :
    z < eulerianNineEighthsRho := by
  unfold eulerianNineEighthsRho
  have hsq : (650 * z - 120) ^ 2 < 3935 := by
    have hfac : (650 * z - 120) ^ 2 - 3935 =
        97500 * ((13 / 3 : ℝ) * z ^ 2 - (8 / 5 : ℝ) * z + 161 / 1500) := by ring
    linarith
  have hpos : 0 ≤ 650 * z - 120 := by linarith
  have hrt : 650 * z - 120 < Real.sqrt 3935 := by
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

/-- **Unconditional Unweighted Eulerian `QFree(4)` Density Bound (`V49` §1.3, Eq. 8):**
    Every nonempty Eulerian `4`-cycle-free oriented digraph on `n` vertices satisfies
    `|A(D)| < ((120 + √3935) / 650) * n² < (9 / 32) * n²`. -/
theorem unweighted_eulerian_qfree4_arcs_lt_rho {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4) (hEul : D.IsEulerian) :
    (arcCount D : ℝ) < eulerianNineEighthsRho * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let d : ℝ := (arcCount D : ℝ) / (n : ℝ)
  have hnd : (n : ℝ) * d = (arcCount D : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have hsum_deg : ∑ v : Fin n, (D.outDeg v : ℝ) = (n : ℝ) * d := by
    rw [hnd, arcCount_eq_sum_outDeg]; push_cast; rfl
  by_cases hd_small : d < 7 * (n : ℝ) / 25
  · have hlt := eulerianNineEighthsRho_gt_seven_twentyfifths
    have hmul : (n : ℝ) * d < eulerianNineEighthsRho * (n : ℝ) ^ 2 := by nlinarith
    rwa [hnd] at hmul
  · push Not at hd_small
    -- Set `h = 11n/50, b = 15/4, m = n/2, p_v = (d_v - h)_+, t'_v = (h - d_v)_+`.
    let h : ℝ := 11 * (n : ℝ) / 50
    let b : ℝ := 15 / 4
    let m : ℝ := (n : ℝ) / 2
    let p : Fin n → ℝ := fun v => max (0 : ℝ) ((D.outDeg v : ℝ) - h)
    let tp : Fin n → ℝ := fun v => max (0 : ℝ) (h - (D.outDeg v : ℝ))
    have hp0 : ∀ v, 0 ≤ p v := fun v => le_max_left _ _
    have hpd : ∀ v, p v ≤ (D.outDeg v : ℝ) := fun v =>
      max_le (Nat.cast_nonneg _) (by dsimp [h]; linarith)
    obtain ⟨w₁, w₂, hw1_b, hw2_b, hw1_s, hw2_s, havg, h1_eq5, h2_eq5⟩ :=
      eulerian_qfree4_averaged_selection_bound D hfree hEul p hp0 hpd
    let Dsq : ℝ := ∑ v : Fin n, (D.outDeg v : ℝ) ^ 2
    let V : ℝ := Dsq - (n : ℝ) * d ^ 2
    have hV_eq : V = ∑ v : Fin n, ((D.outDeg v : ℝ) - d) ^ 2 := by
      have hexp : ∑ v : Fin n, ((D.outDeg v : ℝ) - d) ^ 2 =
          Dsq - 2 * d * (∑ v : Fin n, (D.outDeg v : ℝ)) + (n : ℝ) * d ^ 2 := by
        dsimp [Dsq]; simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          show ∀ v : Fin n, 2 * (D.outDeg v : ℝ) * d = 2 * d * (D.outDeg v : ℝ) from fun _ => by ring,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hexp, hsum_deg]; dsimp [V]; ring
    have hV_nn : 0 ≤ V := by rw [hV_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    let M : ℝ := (outNbrNonadjSum D : ℝ)
    let P : ℝ := ∑ v : Fin n, p v
    have hP_le : P ≤ (n : ℝ) * d := by
      dsimp [P]; rw [← hsum_deg]; exact Finset.sum_le_sum fun v _ => hpd v
    let phi (v : Fin n) (x : ℝ) : ℝ := x * (2 * (D.outDeg v : ℝ) - m) - x ^ 2 / 2
    -- Pointwise completing-the-square + low-degree correction for any `w` satisfying `Eq. (5)`.
    have hcorr : ∀ (w : Fin n → ℝ),
        (∀ v, 0 ≤ w v ∧ w v ≤ (D.outDeg v : ℝ)) →
        (∑ v : Fin n, w v = P) →
        (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) +
          (1 / 2 : ℝ) * (∑ v : Fin n, ((w v) ^ 2 - (p v) ^ 2)) ≤ (3 * M + P) / 2 →
        (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) +
          (∑ v : Fin n, (phi v ((D.outDeg v : ℝ) - h) - phi v (p v))) ≤
          b * V / 2 + (3 * M + P) / (2 * b) := by
      intro w hw_b hw_s heq5
      let u : Fin n → ℝ := fun v => w v - p v
      let R : Fin n → ℝ := fun v => (u v - b * (d - (D.outDeg v : ℝ))) ^ 2 / (2 * b) + tp v * w v / b
      have hu_sum : ∑ v : Fin n, u v = 0 := by
        dsimp [u]; rw [Finset.sum_sub_distrib, hw_s]; exact sub_self P
      -- Identity (5) rewritten in terms of `u_v` and `tp_v`:
      have h5' : ∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v) ≤ (3 * M + P) / 2 := by
        have hrew : ∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v) =
            (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) +
            (1 / 2 : ℝ) * (∑ v : Fin n, ((w v) ^ 2 - (p v) ^ 2)) := by
          have hzero : h * ∑ v : Fin n, (p v - w v) = 0 := by
            rw [Finset.sum_sub_distrib, hw_s, sub_self, mul_zero]
          have hpt : ∀ v : Fin n,
              ((u v) ^ 2 / 2 + tp v * w v) =
              (D.outDeg v : ℝ) * (p v - w v) + (1 / 2 : ℝ) * ((w v) ^ 2 - (p v) ^ 2) -
                h * (p v - w v) := fun v => by
            dsimp [u, p, tp]
            by_cases hdv : h ≤ (D.outDeg v : ℝ)
            · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
            · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          calc ∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v)
              = ∑ v : Fin n, ((D.outDeg v : ℝ) * (p v - w v) + (1 / 2 : ℝ) * ((w v) ^ 2 - (p v) ^ 2) -
                  h * (p v - w v)) := Finset.sum_congr rfl fun v _ => hpt v
            _ = (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) +
                (1 / 2 : ℝ) * (∑ v : Fin n, ((w v) ^ 2 - (p v) ^ 2)) -
                h * ∑ v : Fin n, (p v - w v) := by
                  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = _ := by rw [hzero, sub_zero]
        linarith
      -- Completing the square in `E = ∑ (d - d_v) u_v` gives Eq. (6):
      have h6 : (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) + ∑ v : Fin n, R v ≤
          b * V / 2 + (3 * M + P) / (2 * b) := by
        have hE_eq : ∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v) =
            ∑ v : Fin n, (d - (D.outDeg v : ℝ)) * u v := by
          have hdu : d * ∑ v : Fin n, u v = 0 := by rw [hu_sum, mul_zero]
          calc ∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)
              = ∑ v : Fin n, ((d - (D.outDeg v : ℝ)) * u v - d * u v) :=
                  Finset.sum_congr rfl fun v _ => by dsimp [u]; ring
            _ = (∑ v : Fin n, (d - (D.outDeg v : ℝ)) * u v) - d * ∑ v : Fin n, u v := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = ∑ v : Fin n, (d - (D.outDeg v : ℝ)) * u v := by rw [hdu, sub_zero]
        have hcomp : (∑ v : Fin n, (d - (D.outDeg v : ℝ)) * u v) + ∑ v : Fin n, R v =
            b * V / 2 + (∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v)) / b := by
          rw [hV_eq, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp [R, b]; ring
        have hb_pos : (0 : ℝ) < b := by dsimp [b]; norm_num
        have hdiv : (∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v)) / b ≤ (3 * M + P) / (2 * b) := by
          rw [show (3 * M + P) / (2 * b) = ((3 * M + P) / 2) / b by ring]
          exact div_le_div_of_nonneg_right h5' hb_pos.le
        linarith
      -- Pointwise low-degree correction (Eq. 7): `phi_v(d_v - h) - phi_v(p_v) ≤ R_v`.
      have h7 : ∀ v : Fin n, phi v ((D.outDeg v : ℝ) - h) - phi v (p v) ≤ R v := fun v =>
        low_degree_correction_pt (D.outDeg v : ℝ) d (n : ℝ) (w v) hn_pos.le hd_small (hw_b v).1 (hw_b v).2
      have h7_sum : ∑ v : Fin n, (phi v ((D.outDeg v : ℝ) - h) - phi v (p v)) ≤ ∑ v : Fin n, R v :=
        Finset.sum_le_sum fun v _ => h7 v
      linarith
    have hc1 := hcorr w₁ hw1_b hw1_s h1_eq5
    have hc2 := hcorr w₂ hw2_b hw2_s h2_eq5
    have hphi_sum : ∑ v : Fin n, phi v ((D.outDeg v : ℝ) - h) =
        (3 / 2 : ℝ) * Dsq - (m + h) * ((n : ℝ) * d) + (n : ℝ) * (m * h - h ^ 2 / 2) := by
      have hpt : ∀ v : Fin n, phi v ((D.outDeg v : ℝ) - h) =
          (3 / 2 : ℝ) * (D.outDeg v : ℝ) ^ 2 - (m + h) * (D.outDeg v : ℝ) + (m * h - h ^ 2 / 2) :=
        fun v => by dsimp [phi]; ring
      calc ∑ v : Fin n, phi v ((D.outDeg v : ℝ) - h)
          = ∑ v : Fin n, ((3 / 2 : ℝ) * (D.outDeg v : ℝ) ^ 2 - (m + h) * (D.outDeg v : ℝ) + (m * h - h ^ 2 / 2)) :=
              Finset.sum_congr rfl fun v _ => hpt v
        _ = (3 / 2 : ℝ) * Dsq - (m + h) * ((n : ℝ) * d) + (n : ℝ) * (m * h - h ^ 2 / 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_deg]
    have hsub_phi : (∑ v : Fin n, phi v (p v)) +
        ∑ v : Fin n, (phi v ((D.outDeg v : ℝ) - h) - phi v (p v)) =
        ∑ v : Fin n, phi v ((D.outDeg v : ℝ) - h) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    -- Combine Eq. (4) with averaged `hc1, hc2`:
    have hcomb : (3 / 2 : ℝ) * Dsq - (m + h) * ((n : ℝ) * d) + (n : ℝ) * (m * h - h ^ 2 / 2) ≤
        (9 / 10 : ℝ) * M + (15 / 8 : ℝ) * V + (2 / 15 : ℝ) * ((n : ℝ) * d) := by
      have havg' : ∑ v : Fin n, phi v (p v) ≤ M / 2 +
          ((∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₁ x)) +
           (∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₂ x))) / 2 := havg
      have hnum : b * V / 2 + (3 * M + P) / (2 * b) = 15 / 8 * V + 2 / 5 * M + 2 / 15 * P := by
        dsimp [b]; ring
      rw [hnum] at hc1 hc2
      linarith [havg', hc1, hc2, hsub_phi, hphi_sum, hP_le]
    -- Eliminate `2 M` using Eq. (1) (`eulerian_qfree4_marked_neighborhood_count`)!
    have hcnt := eulerian_qfree4_marked_neighborhood_count D hfree hEul
    have hcnt' : 12 * (Dsq + (n : ℝ) * d + 2 * M) ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
      rw [← hnd] at hcnt; exact hcnt
    -- Exact polynomial inequality Eq. (8):
    let z : ℝ := d / (n : ℝ)
    have hd_eq : d = (n : ℝ) * z := (mul_div_cancel₀ d hn_pos.ne').symm
    have hpoly_le : (n : ℝ) ^ 3 * ((13 / 3 : ℝ) * z ^ 2 - (8 / 5 : ℝ) * z + 161 / 1500) +
        V / 6 + (19 / 27 : ℝ) * ((n : ℝ) * d) + (n : ℝ) / 12 ≤ 0 := by
      have hDsq_eq : Dsq = V + (n : ℝ) * d ^ 2 := by dsimp [V]; ring
      have h1 : (20 / 9 : ℝ) * ((3 / 2 : ℝ) * Dsq - (m + h) * ((n : ℝ) * d) + (n : ℝ) * (m * h - h ^ 2 / 2)) ≤
          (20 / 9 : ℝ) * ((9 / 10 : ℝ) * M + (15 / 8 : ℝ) * V + (2 / 15 : ℝ) * ((n : ℝ) * d)) := by
        linarith [hcomb]
      have h2 : (1 / 12 : ℝ) * (12 * (Dsq + (n : ℝ) * d + 2 * M)) ≤ (1 / 12 : ℝ) * ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
        linarith [hcnt']
      have hid : (20 / 9 : ℝ) * ((3 / 2 : ℝ) * (V + (n : ℝ) * ((n : ℝ) * z) ^ 2) -
            ((n : ℝ) / 2 + 11 * (n : ℝ) / 50) * ((n : ℝ) * ((n : ℝ) * z)) +
            (n : ℝ) * ((n : ℝ) / 2 * (11 * (n : ℝ) / 50) - (11 * (n : ℝ) / 50) ^ 2 / 2)) -
          (20 / 9 : ℝ) * ((9 / 10 : ℝ) * M + (15 / 8 : ℝ) * V + (2 / 15 : ℝ) * ((n : ℝ) * ((n : ℝ) * z))) +
          ((1 / 12 : ℝ) * (12 * (V + (n : ℝ) * ((n : ℝ) * z) ^ 2 + (n : ℝ) * ((n : ℝ) * z) + 2 * M)) -
            (1 / 12 : ℝ) * ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) =
          (n : ℝ) ^ 3 * ((13 / 3 : ℝ) * z ^ 2 - (8 / 5 : ℝ) * z + 161 / 1500) +
          V / 6 + (19 / 27 : ℝ) * ((n : ℝ) * ((n : ℝ) * z)) + (n : ℝ) / 12 := by ring
      dsimp only [m, h] at h1
      rw [hDsq_eq] at h1 h2
      rw [hd_eq] at h1 h2 ⊢
      linarith
    have hnd_nn : 0 ≤ (n : ℝ) * d := by rw [hnd]; exact Nat.cast_nonneg _
    have hpoly_neg : (13 / 3 : ℝ) * z ^ 2 - (8 / 5 : ℝ) * z + 161 / 1500 < 0 := by
      have hlt : (n : ℝ) ^ 3 * ((13 / 3 : ℝ) * z ^ 2 - (8 / 5 : ℝ) * z + 161 / 1500) < 0 := by
        linarith [hpoly_le, hV_nn, hnd_nn, hn_pos]
      have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      nlinarith
    have hz_ge : (7 / 25 : ℝ) ≤ z := by
      change (7 / 25 : ℝ) ≤ d / (n : ℝ)
      rw [le_div_iff₀ hn_pos]; linarith
    have hz_lt : z < eulerianNineEighthsRho := rho_quad_root_lt z hz_ge hpoly_neg
    have hmul : (n : ℝ) ^ 2 * z < eulerianNineEighthsRho * (n : ℝ) ^ 2 := by
      rw [mul_comm ((n : ℝ) ^ 2) z]
      exact mul_lt_mul_of_pos_right hz_lt (sq_pos_of_pos hn_pos)
    have hEq : (n : ℝ) ^ 2 * z = (arcCount D : ℝ) := by
      rw [← hnd, hd_eq]; ring
    rwa [hEq] at hmul

/-- **Step 1 of Weighted Lift (`V49` §1.4):**
    Every weighted-Eulerian `QFree(4)` oriented digraph satisfies `wᵀ A w ≤ ρ = (120 + √3935) / 650`. -/
theorem weightedEulerian_qfree4_quad_le_rho {n : ℕ} (_hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (w : Fin n → ℝ) (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) :
    ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j ≤ eulerianNineEighthsRho := by
  by_contra hgt
  push Not at hgt
  have heul' : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * w j = ∑ j : Fin n, D.adjMat j i * w j :=
    fun i => by rw [D.adjMat_mulVec_eq_sum_outNbrs, D.adjMat_transpose_mulVec_eq_sum_inNbrs, heul i]
  let gap : ℝ := (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) - eulerianNineEighthsRho
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  let ε : ℝ := gap / (4 * (n : ℝ) ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
  obtain ⟨q, hq_nn, hq_sum, hq_eul, hq_close⟩ :=
    rat_eulerian_dense_in_real_eulerian D w hw_nn hw_sum heul' hε_pos
  have hdiff_adj : |(∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) -
      (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ))| ≤ 2 * (n : ℝ) ^ 2 * ε := by
    simp_rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : Fin n, |∑ j : Fin n, (w i * D.adjMat i j * w j - (q i : ℝ) * D.adjMat i j * (q j : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * ε) := Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
              have hwi1 : w i ≤ 1 := by
                rw [← hw_sum]; exact Finset.single_le_sum (fun r _ => hw_nn r) (Finset.mem_univ i)
              have hqR : ∑ r : Fin n, (q r : ℝ) = 1 := by exact_mod_cast hq_sum
              have hqj1 : (q j : ℝ) ≤ 1 := by
                rw [← hqR]; exact Finset.single_le_sum (fun r _ => Rat.cast_nonneg.mpr (hq_nn r)) (Finset.mem_univ j)
              have hqj0 : 0 ≤ (q j : ℝ) := by exact_mod_cast hq_nn j
              have hci : |w i - (q i : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close i)
              have hcj : |w j - (q j : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close j)
              calc |w i * D.adjMat i j * w j - (q i : ℝ) * D.adjMat i j * (q j : ℝ)|
                  = |D.adjMat i j| * |(w i - (q i : ℝ)) * (q j : ℝ) + w i * (w j - (q j : ℝ))| := by
                      rw [← abs_mul]; congr 1; ring
                _ ≤ 1 * (|(w i - (q i : ℝ)) * (q j : ℝ)| + |w i * (w j - (q j : ℝ))|) :=
                      mul_le_mul (by rw [abs_of_nonneg (D.adjMat_nonneg i j)]; exact D.adjMat_le_one i j)
                        (abs_add_le _ _) (abs_nonneg _) zero_le_one
                _ = |w i - (q i : ℝ)| * (q j : ℝ) + w i * |w j - (q j : ℝ)| := by
                      rw [one_mul, abs_mul, abs_mul, abs_of_nonneg hqj0, abs_of_nonneg (hw_nn i)]
                _ ≤ ε * 1 + 1 * ε := add_le_add
                      (mul_le_mul hci hqj1 hqj0 hε_pos.le)
                      (mul_le_mul hwi1 hcj (abs_nonneg _) zero_le_one)
                _ = 2 * ε := by ring)
      _ = 2 * (n : ℝ) ^ 2 * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hq_gt : eulerianNineEighthsRho < ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := by
    have h2 : 2 * (n : ℝ) ^ 2 * ε < gap := by
      have hden_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 + 1 := by positivity
      calc 2 * (n : ℝ) ^ 2 * ε = (2 * (n : ℝ) ^ 2) * (gap / (4 * (n : ℝ) ^ 2 + 1)) := rfl
        _ < (4 * (n : ℝ) ^ 2 + 1) * (gap / (4 * (n : ℝ) ^ 2 + 1)) :=
            mul_lt_mul_of_pos_right (by nlinarith) hε_pos
        _ = gap := mul_div_cancel₀ gap hden_pos.ne'
    linarith [(abs_le.mp hdiff_adj).2]
  -- Restrict to positive support `S`, clear denominators, and apply `indepBlowup`.
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < q i
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ i : Fin n, q i = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm (not_lt.mp fun hlt => by
        have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [hemp] at hm; exact Finset.notMem_empty _ hm) (hq_nn i)
    linarith
  let s : ℕ := S.card
  let eS : Fin s ≃ S := S.equivFin.symm
  let emb : Fin s → Fin n := fun i => (eS i).val
  let DS : OrientedDigraph s := inducedDigraph D emb
  have hDS_free : ¬DS.hasDirectedCycleLe 4 := inducedDigraph_not_hasDirectedCycleLe D emb hfree
  have hq_out : ∀ i : Fin n, i ∉ S → q i = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (hq_nn i)
  have hq_pos : ∀ i : Fin s, 0 < q (emb i) := fun i => (Finset.mem_filter.mp (eS i).property).2
  let M : ℕ := ∏ i : Fin s, (q (emb i)).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => (q (emb i)).den_pos
  let a : Fin s → ℕ := fun i => (q (emb i) * (M : ℚ)).num.toNat
  have ha_eq : ∀ i : Fin s, (a i : ℚ) = q (emb i) * (M : ℚ) := fun i => by
    have hdvd : ((q (emb i)).den : ℤ) ∣ (M : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem (fun j : Fin s => (q (emb j)).den) (Finset.mem_univ i)
    have hmul_int : q (emb i) * (M : ℚ) =
        ((q (emb i)).num * ((M : ℤ) / ((q (emb i)).den : ℤ)) : ℤ) := by
      have hM_split : (M : ℤ) = ((q (emb i)).den : ℤ) * ((M : ℤ) / ((q (emb i)).den : ℤ)) :=
        (Int.mul_ediv_cancel' hdvd).symm
      have hM_q : (M : ℚ) = ((q (emb i)).den : ℚ) * (((M : ℤ) / ((q (emb i)).den : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hM_split
      conv_lhs => rw [← Rat.num_div_den (q (emb i))]
      rw [hM_q]
      have hdn : ((q (emb i)).den : ℚ) ≠ 0 := by exact_mod_cast (q (emb i)).den_ne_zero
      field_simp [hdn]; push_cast; ring
    have hnn_int : 0 ≤ (q (emb i)).num * ((M : ℤ) / ((q (emb i)).den : ℤ)) := by
      have : 0 ≤ q (emb i) * (M : ℚ) := mul_nonneg (hq_pos i).le (by exact_mod_cast Nat.zero_le M)
      rw [hmul_int] at this; exact_mod_cast this
    simp only [a, hmul_int, Rat.num_intCast]
    exact_mod_cast Int.toNat_of_nonneg hnn_int
  have hsum_a : ∑ i : Fin s, a i = M := by
    have hQ_sum : ∑ i : Fin s, q (emb i) = 1 := by
      calc ∑ i : Fin s, q (emb i) = ∑ u : S, q u.val := Equiv.sum_comp eS (fun u : S => q u.val)
        _ = ∑ i ∈ S, q i := Finset.sum_coe_sort S q
        _ = ∑ i : Fin n, q i := Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hq_out i hi
        _ = 1 := hq_sum
    have hQ : ((∑ i : Fin s, a i : ℕ) : ℚ) = (M : ℚ) := by
      push_cast; simp_rw [ha_eq, ← Finset.sum_mul, hQ_sum, one_mul]
    exact_mod_cast hQ
  have ha_eul : ∀ i : Fin s,
      (∑ j : Fin s, if DS.adj i j = true then a j else 0) =
        ∑ j : Fin s, if DS.adj j i = true then a j else 0 := fun i => by
    have hi := hq_eul (emb i)
    have hL : (∑ j : Fin s, if DS.adj i j = true then (a j : ℚ) else 0) =
        (∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
      calc _ = ∑ j : Fin s, (if D.adj (emb i) (emb j) = true then (1 : ℚ) else 0) * (q (emb j) * (M : ℚ)) :=
              Finset.sum_congr rfl fun j _ => by rw [ha_eq j]; change (if D.adj (emb i) (emb j) = true then _ else _) = _; split_ifs <;> ring
        _ = (∑ j : Fin s, (if D.adj (emb i) (emb j) = true then (1 : ℚ) else 0) * q (emb j)) * (M : ℚ) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
              congr 1
              calc _ = ∑ u : S, (if D.adj (emb i) u.val = true then (1 : ℚ) else 0) * q u.val :=
                      Equiv.sum_comp eS (fun u : S => (if D.adj (emb i) u.val = true then (1 : ℚ) else 0) * q u.val)
                _ = ∑ j ∈ S, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_coe_sort S (fun j => (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j)
                _ = _ := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
    have hR : (∑ j : Fin s, if DS.adj j i = true then (a j : ℚ) else 0) =
        (∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
      calc _ = ∑ j : Fin s, (if D.adj (emb j) (emb i) = true then (1 : ℚ) else 0) * (q (emb j) * (M : ℚ)) :=
              Finset.sum_congr rfl fun j _ => by rw [ha_eq j]; change (if D.adj (emb j) (emb i) = true then _ else _) = _; split_ifs <;> ring
        _ = (∑ j : Fin s, (if D.adj (emb j) (emb i) = true then (1 : ℚ) else 0) * q (emb j)) * (M : ℚ) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
              congr 1
              calc _ = ∑ u : S, (if D.adj u.val (emb i) = true then (1 : ℚ) else 0) * q u.val :=
                      Equiv.sum_comp eS (fun u : S => (if D.adj u.val (emb i) = true then (1 : ℚ) else 0) * q u.val)
                _ = ∑ j ∈ S, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_coe_sort S (fun j => (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j)
                _ = _ := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
    have hQ : ((∑ j : Fin s, if DS.adj i j = true then a j else 0 : ℕ) : ℚ) =
        ((∑ j : Fin s, if DS.adj j i = true then a j else 0 : ℕ) : ℚ) := by
      push_cast; rw [hL, hR, hi]
    exact_mod_cast hQ
  let B0 := indepBlowup DS a
  let eB : Fin (∑ i : Fin s, a i) ≃ Σ i : Fin s, Fin (a i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  have hB0_free : ¬B0.hasDirectedCycleLe 4 := indepBlowup_not_hasDirectedCycleLe DS a hDS_free
  have hB0_adj : ∀ x y : Fin (∑ i : Fin s, a i), B0.adj x y = DS.adj (eB x).1 (eB y).1 := fun _ _ => rfl
  have hB0_eul : B0.IsEulerian := fun u => by
    have hOut : B0.outDeg u = ∑ j : Fin s, if DS.adj (eB u).1 j = true then a j else 0 := by
      unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
      rw [Finset.card_filter]; simp_rw [hB0_adj]
      rw [Equiv.sum_comp eB (fun p : Σ j : Fin s, Fin (a j) =>
        if DS.adj (eB u).1 p.1 = true then 1 else 0), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hIn : B0.inDeg u = ∑ j : Fin s, if DS.adj j (eB u).1 = true then a j else 0 := by
      unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs
      rw [Finset.card_filter]; simp_rw [hB0_adj]
      rw [Equiv.sum_comp eB (fun p : Σ j : Fin s, Fin (a j) =>
        if DS.adj p.1 (eB u).1 = true then 1 else 0), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    change B0.outDeg u = B0.inDeg u; rw [hOut, hIn, ha_eul]
  have hB0_arcs : (arcCount B0 : ℝ) =
      (M : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := by
    have hnat : arcCount B0 = ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then a i * a j else 0 := by
      rw [arcCount_eq_sum_ite]
      dsimp only [B0, indepBlowup]
      calc ∑ u : Fin (∑ i, a i), ∑ v : Fin (∑ i, a i), (if DS.adj (eB u).1 (eB v).1 = true then 1 else 0)
          = ∑ p : Σ i : Fin s, Fin (a i), ∑ r : Σ j : Fin s, Fin (a j),
              (if DS.adj p.1 r.1 = true then 1 else 0) := by
              rw [Equiv.sum_comp eB (fun p => ∑ v, if DS.adj p.1 (eB v).1 = true then 1 else 0)]
              exact Finset.sum_congr rfl fun p _ =>
                Equiv.sum_comp eB (fun r => if DS.adj p.1 r.1 = true then 1 else 0)
        _ = ∑ i : Fin s, ∑ _x : Fin (a i), ∑ j : Fin s, ∑ _y : Fin (a j),
              (if DS.adj i j = true then 1 else 0) := by
              rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun _ _ => Fintype.sum_sigma _
        _ = ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then a i * a j else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hnat]; push_cast
    have haR : ∀ i : Fin s, (a i : ℝ) = (q (emb i) : ℝ) * (M : ℝ) := fun i => by exact_mod_cast ha_eq i
    have hterm : ∀ i j : Fin s,
        (if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
        (M : ℝ) ^ 2 * ((q (emb i) : ℝ) * D.adjMat (emb i) (emb j) * (q (emb j) : ℝ)) := fun i j => by
      rw [haR i, haR j]; change (if D.adj (emb i) (emb j) = true then _ else _) = _
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc ∑ i : Fin s, ∑ j : Fin s, (q (emb i) : ℝ) * D.adjMat (emb i) (emb j) * (q (emb j) : ℝ)
        = ∑ i : Fin s, ∑ j : Fin n, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
            Finset.sum_congr rfl fun i _ => by
              calc _ = ∑ u : S, (q (emb i) : ℝ) * D.adjMat (emb i) u.val * (q u.val : ℝ) :=
                      Equiv.sum_comp eS (fun u : S => (q (emb i) : ℝ) * D.adjMat (emb i) u.val * (q u.val : ℝ))
                _ = ∑ j ∈ S, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
                      Finset.sum_coe_sort S (fun j => (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ))
                _ = _ := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
      _ = ∑ j : Fin n, ∑ i : Fin s, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
            Finset.sum_congr rfl fun j _ => by
              calc _ = ∑ u : S, (q u.val : ℝ) * D.adjMat u.val j * (q j : ℝ) :=
                      Equiv.sum_comp eS (fun u : S => (q u.val : ℝ) * D.adjMat u.val j * (q j : ℝ))
                _ = ∑ i ∈ S, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
                      Finset.sum_coe_sort S (fun i => (q i : ℝ) * D.adjMat i j * (q j : ℝ))
                _ = _ := Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hq_out i hi]
      _ = ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := Finset.sum_comm
  have hB0_lt := unweighted_eulerian_qfree4_arcs_lt_rho (by rw [hsum_a]; exact hM_pos) B0 hB0_free hB0_eul
  rw [hB0_arcs, hsum_a] at hB0_lt
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  nlinarith

/-- Lexicographic product of two oriented digraphs `D₁ ∘ D₂` on `Fin (n₁ * n₂)`. -/
private def lexProdDigraph {n₁ n₂ : ℕ} (D₁ : OrientedDigraph n₁) (D₂ : OrientedDigraph n₂) :
    OrientedDigraph (n₁ * n₂) where
  adj := fun x y =>
    let p := finProdFinEquiv.symm x
    let r := finProdFinEquiv.symm y
    if p.1 = r.1 then D₂.adj p.2 r.2 else D₁.adj p.1 r.1
  irrefl := fun x => by simp [D₂.irrefl]
  antisymm := fun x y hxy => by
    by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · simp only [h, ↓reduceIte] at hxy
      simp only [h.symm, ↓reduceIte]
      exact D₂.antisymm _ _ hxy
    · simp only [h, ↓reduceIte] at hxy
      simp only [Ne.symm h, ↓reduceIte]
      exact D₁.antisymm _ _ hxy

private lemma lexProdDigraph_not_hasDirectedCycleLe {n₁ n₂ q : ℕ}
    (D₁ : OrientedDigraph n₁) (D₂ : OrientedDigraph n₂)
    (h1 : ¬D₁.hasDirectedCycleLe q) (h2 : ¬D₂.hasDirectedCycleLe q) :
    ¬(lexProdDigraph D₁ D₂).hasDirectedCycleLe q := by
  have hdich : ∀ (k : ℕ) (x y : Fin (n₁ * n₂)), (lexProdDigraph D₁ D₂).hasWalk k x y →
      ((finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 ∧
        D₂.hasWalk k (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
        D₁.hasWalk r (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1) := by
    intro k
    induction k with
    | zero => intro x y h; change x = y at h; subst h; exact Or.inl ⟨rfl, rfl⟩
    | succ k ih =>
        intro x y ⟨z, hxz, hzy⟩
        have ih' := ih z y hzy
        by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm z).1
        · simp only [lexProdDigraph, h, ↓reduceIte] at hxz
          rcases ih' with ⟨hzy_eq, hzy_w⟩ | ⟨r, hr1, hrk, hw⟩
          · exact Or.inl ⟨h.trans hzy_eq, (finProdFinEquiv.symm z).2, hxz, hzy_w⟩
          · exact Or.inr ⟨r, hr1, by omega, h ▸ hw⟩
        · simp only [lexProdDigraph, h, ↓reduceIte] at hxz
          rcases ih' with ⟨hzy_eq, _⟩ | ⟨r, hr1, hrk, hw⟩
          · exact Or.inr ⟨1, le_rfl, by omega, (finProdFinEquiv.symm y).1, hzy_eq ▸ hxz, rfl⟩
          · exact Or.inr ⟨r + 1, by omega, by omega, (finProdFinEquiv.symm z).1, hxz, hw⟩
  rintro ⟨k, hk1, hkq, x, hx⟩
  rcases hdich k x x hx with ⟨_, hw2⟩ | ⟨r, hr1, hrk, hw1⟩
  · exact h2 ⟨k, hk1, hkq, (finProdFinEquiv.symm x).2, hw2⟩
  · exact h1 ⟨r, hr1, by omega, (finProdFinEquiv.symm x).1, hw1⟩

/-- **Unconditional All-`n` Weighted-Eulerian `CH(4)` `< 9 / 8` Bound (`V49` §1.4, Eq. 9):**
    For every nonempty finite `4`-cycle-free oriented digraph `D` and every probability law
    `w ∈ Δ_n` satisfying `A w = Aᵀ w`:
    `4 * wᵀ A w ≤ (2 * (120 + √3935) / 325) * (1 - ‖w‖₂²)`. -/
theorem weightedEulerian_qfree4_nine_eighths_bound {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (w : Fin n → ℝ) (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) :
    4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) ≤
      (2 * (120 + Real.sqrt 3935) / 325) * (1 - ∑ i : Fin n, (w i) ^ 2) := by
  let a : ℝ := ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j
  let s : ℝ := ∑ i : Fin n, (w i) ^ 2
  have hs_le : s ≤ 1 := by
    have hpt : ∀ i : Fin n, (w i) ^ 2 ≤ w i := fun i => by
      have hle1 : w i ≤ 1 := by
        rw [← hw_sum]; exact Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)
      nlinarith [hw_nn i]
    calc s ≤ ∑ i : Fin n, w i := Finset.sum_le_sum fun i _ => hpt i
      _ = 1 := hw_sum
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw_nn i) (D.adjMat_nonneg i j)) (hw_nn j)
  by_cases hs1 : s = 1
  · -- Point mass: `w_i ∈ {0, 1}`, hence `a = 0` since `A_{ii} = 0`.
    have hzero : ∑ i : Fin n, w i * (1 - w i) = 0 := by
      have : ∑ i : Fin n, w i * (1 - w i) = (∑ i : Fin n, w i) - ∑ i : Fin n, (w i) ^ 2 := by
        simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
      linarith
    have h01 : ∀ i : Fin n, w i = 0 ∨ w i = 1 := fun i => by
      have hterm : w i * (1 - w i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
          have hj1 : w j ≤ 1 := by
            rw [← hw_sum]; exact Finset.single_le_sum (fun k _ => hw_nn k) (Finset.mem_univ j)
          nlinarith [hw_nn j]).mp hzero i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hterm with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have ha0 : a = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases hij : i = j
      · subst hij; simp [D.adjMat_diag]
      · rcases h01 i with hi0 | hi1
        · simp [hi0]
        · rcases h01 j with hj0 | hj1
          · simp [hj0]
          · exfalso
            have hge2 : w i + w j ≤ ∑ k : Fin n, w k := by
              have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw_nn k
              rw [Finset.sum_pair hij] at hle; exact hle
            linarith
    change 4 * a ≤ (2 * (120 + Real.sqrt 3935) / 325) * (1 - s)
    rw [ha0, hs1]; simp
  · have hs_lt : s < 1 := lt_of_le_of_ne hs_le hs1
    -- Iterated lexicographic self-substitution gives `a * ∑_{k < r+1} s^k ≤ ρ` for every `r`.
    have hiter : ∀ r : ℕ, ∃ (m : ℕ), 0 < m ∧ ∃ (E : OrientedDigraph m) (v : Fin m → ℝ),
        ¬E.hasDirectedCycleLe 4 ∧
        (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
        (∀ i, ∑ j ∈ E.outNbrs i, v j = ∑ j ∈ E.inNbrs i, v j) ∧
        (∑ i, ∑ j, v i * E.adjMat i j * v j = a * ∑ k ∈ Finset.range (r + 1), s ^ k) := by
      intro r
      induction r with
      | zero =>
          exact ⟨n, hn, D, w, hfree, hw_nn, hw_sum, heul, by simp [a]⟩
      | succ r ih =>
          obtain ⟨m, hm, E, v, hE_free, hv_nn, hv_sum, hv_eul, hv_quad⟩ := ih
          let P := lexProdDigraph D E
          let pv : Fin (n * m) → ℝ := fun x => w (finProdFinEquiv.symm x).1 * v (finProdFinEquiv.symm x).2
          have hpv_nn : ∀ x, 0 ≤ pv x := fun x => mul_nonneg (hw_nn _) (hv_nn _)
          have hpv_sum : ∑ x : Fin (n * m), pv x = 1 := by
            dsimp [pv]
            rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin m => w p.1 * v p.2),
              Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, hv_sum, mul_one]; exact hw_sum
          have hpv_eul : ∀ x : Fin (n * m), ∑ y ∈ P.outNbrs x, pv y = ∑ y ∈ P.inNbrs x, pv y := fun x => by
            let p := finProdFinEquiv.symm x
            have hOut : ∑ y ∈ P.outNbrs x, pv y =
                w p.1 * (∑ b ∈ E.outNbrs p.2, v b) + ∑ a1 ∈ D.outNbrs p.1, w a1 := by
              calc ∑ y ∈ P.outNbrs x, pv y
                  = ∑ y : Fin (n * m), if P.adj x y = true then pv y else 0 := by rw [← Finset.sum_filter]; rfl
                _ = ∑ r : Fin n × Fin m,
                      if (if p.1 = r.1 then E.adj p.2 r.2 else D.adj p.1 r.1) = true then w r.1 * v r.2 else 0 := by
                      dsimp only [P, lexProdDigraph, pv]
                      exact Equiv.sum_comp finProdFinEquiv.symm
                        (fun r : Fin n × Fin m =>
                          if (if p.1 = r.1 then E.adj p.2 r.2 else D.adj p.1 r.1) = true then w r.1 * v r.2 else 0)
                _ = ∑ a1 : Fin n, ∑ b : Fin m,
                      if (if p.1 = a1 then E.adj p.2 b else D.adj p.1 a1) = true then w a1 * v b else 0 :=
                      Fintype.sum_prod_type _
                _ = ∑ a1 : Fin n, (if a1 = p.1 then w p.1 * ∑ b ∈ E.outNbrs p.2, v b
                      else if D.adj p.1 a1 = true then w a1 else 0) :=
                      Finset.sum_congr rfl fun a1 _ => by
                        by_cases ha1 : a1 = p.1
                        · subst ha1; simp only [↓reduceIte, Finset.mul_sum]
                          rw [← Finset.sum_filter]; rfl
                        · have hne : p.1 ≠ a1 := Ne.symm ha1
                          simp only [ha1, hne, ↓reduceIte]
                          by_cases hd : D.adj p.1 a1 = true
                          · simp only [hd, ↓reduceIte, ← Finset.mul_sum, hv_sum, mul_one]
                          · simp [hd]
                _ = w p.1 * (∑ b ∈ E.outNbrs p.2, v b) + ∑ a1 ∈ D.outNbrs p.1, w a1 := by
                      have hsplit : ∀ a1 : Fin n,
                          (if a1 = p.1 then w p.1 * ∑ b ∈ E.outNbrs p.2, v b
                           else if D.adj p.1 a1 = true then w a1 else 0) =
                          (if a1 = p.1 then w p.1 * ∑ b ∈ E.outNbrs p.2, v b else 0) +
                          (if D.adj p.1 a1 = true then w a1 else 0) := fun a1 => by
                        by_cases ha1 : a1 = p.1
                        · subst ha1; simp [D.irrefl]
                        · simp [ha1]
                      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p.1]
                      simp only [Finset.mem_univ, ↓reduceIte]
                      congr 1; rw [← Finset.sum_filter]; rfl
            have hIn : ∑ y ∈ P.inNbrs x, pv y =
                w p.1 * (∑ b ∈ E.inNbrs p.2, v b) + ∑ a1 ∈ D.inNbrs p.1, w a1 := by
              calc ∑ y ∈ P.inNbrs x, pv y
                  = ∑ y : Fin (n * m), if P.adj y x = true then pv y else 0 := by rw [← Finset.sum_filter]; rfl
                _ = ∑ r : Fin n × Fin m,
                      if (if r.1 = p.1 then E.adj r.2 p.2 else D.adj r.1 p.1) = true then w r.1 * v r.2 else 0 := by
                      dsimp only [P, lexProdDigraph, pv]
                      exact Equiv.sum_comp finProdFinEquiv.symm
                        (fun r : Fin n × Fin m =>
                          if (if r.1 = p.1 then E.adj r.2 p.2 else D.adj r.1 p.1) = true then w r.1 * v r.2 else 0)
                _ = ∑ a1 : Fin n, ∑ b : Fin m,
                      if (if a1 = p.1 then E.adj b p.2 else D.adj a1 p.1) = true then w a1 * v b else 0 :=
                      Fintype.sum_prod_type _
                _ = ∑ a1 : Fin n, (if a1 = p.1 then w p.1 * ∑ b ∈ E.inNbrs p.2, v b
                      else if D.adj a1 p.1 = true then w a1 else 0) :=
                      Finset.sum_congr rfl fun a1 _ => by
                        by_cases ha1 : a1 = p.1
                        · subst ha1; simp only [↓reduceIte, Finset.mul_sum]
                          rw [← Finset.sum_filter]; rfl
                        · simp only [ha1, ↓reduceIte]
                          by_cases hd : D.adj a1 p.1 = true
                          · simp only [hd, ↓reduceIte, ← Finset.mul_sum, hv_sum, mul_one]
                          · simp [hd]
                _ = w p.1 * (∑ b ∈ E.inNbrs p.2, v b) + ∑ a1 ∈ D.inNbrs p.1, w a1 := by
                      have hsplit : ∀ a1 : Fin n,
                          (if a1 = p.1 then w p.1 * ∑ b ∈ E.inNbrs p.2, v b
                           else if D.adj a1 p.1 = true then w a1 else 0) =
                          (if a1 = p.1 then w p.1 * ∑ b ∈ E.inNbrs p.2, v b else 0) +
                          (if D.adj a1 p.1 = true then w a1 else 0) := fun a1 => by
                        by_cases ha1 : a1 = p.1
                        · subst ha1; simp [D.irrefl]
                        · simp [ha1]
                      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p.1]
                      simp only [Finset.mem_univ, ↓reduceIte]
                      congr 1; rw [← Finset.sum_filter]; rfl
            rw [hOut, hIn, hv_eul p.2, heul p.1]
          have hpv_quad : ∑ x : Fin (n * m), ∑ y : Fin (n * m), pv x * P.adjMat x y * pv y =
              a * ∑ k ∈ Finset.range (r + 2), s ^ k := by
            have hstep : ∑ x : Fin (n * m), ∑ y : Fin (n * m), pv x * P.adjMat x y * pv y =
                a + s * ∑ i : Fin m, ∑ j : Fin m, v i * E.adjMat i j * v j := by
              calc _ = ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
                    (w p.1 * v p.2) * (if (if p.1 = q.1 then E.adj p.2 q.2 else D.adj p.1 q.1) = true then (1 : ℝ) else 0) *
                      (w q.1 * v q.2) := by
                    dsimp only [pv, P, lexProdDigraph, OrientedDigraph.adjMat, Matrix.of_apply]
                    rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin m =>
                      ∑ y : Fin (n * m), (w p.1 * v p.2) *
                        (if (if p.1 = (finProdFinEquiv.symm y).1 then E.adj p.2 (finProdFinEquiv.symm y).2
                          else D.adj p.1 (finProdFinEquiv.symm y).1) = true then (1 : ℝ) else 0) *
                        (w (finProdFinEquiv.symm y).1 * v (finProdFinEquiv.symm y).2))]
                    exact Finset.sum_congr rfl fun p _ =>
                      Equiv.sum_comp finProdFinEquiv.symm (fun q : Fin n × Fin m =>
                        (w p.1 * v p.2) * (if (if p.1 = q.1 then E.adj p.2 q.2 else D.adj p.1 q.1) = true then (1 : ℝ) else 0) *
                          (w q.1 * v q.2))
                _ = ∑ i1 : Fin n, ∑ i2 : Fin m, ∑ j1 : Fin n, ∑ j2 : Fin m,
                    (w i1 * v i2) * (if (if i1 = j1 then E.adj i2 j2 else D.adj i1 j1) = true then (1 : ℝ) else 0) *
                      (w j1 * v j2) := by
                    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
                _ = ∑ i1 : Fin n, ∑ j1 : Fin n, ∑ i2 : Fin m, ∑ j2 : Fin m,
                    (w i1 * v i2) * (if (if i1 = j1 then E.adj i2 j2 else D.adj i1 j1) = true then (1 : ℝ) else 0) *
                      (w j1 * v j2) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ i1 : Fin n, ∑ j1 : Fin n,
                    ((if i1 = j1 then (w i1) ^ 2 * ∑ i2 : Fin m, ∑ j2 : Fin m, v i2 * E.adjMat i2 j2 * v j2 else 0) +
                     w i1 * D.adjMat i1 j1 * w j1) :=
                    Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun j1 _ => by
                      by_cases h1 : i1 = j1
                      · subst h1
                        simp only [↓reduceIte, D.adjMat_diag, mul_zero, zero_mul, add_zero]
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ => ?_
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j2 _ => ?_
                        simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
                      · simp only [h1, ↓reduceIte, zero_add]
                        have hf : ∀ i2 j2 : Fin m,
                            (w i1 * v i2) * (if D.adj i1 j1 = true then (1 : ℝ) else 0) * (w j1 * v j2) =
                            (w i1 * D.adjMat i1 j1 * w j1) * (v i2 * v j2) := fun i2 j2 => by
                          simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
                        simp_rw [hf, ← Finset.mul_sum, hv_sum, mul_one]
                        rw [hv_sum, mul_one]
                _ = s * (∑ i2 : Fin m, ∑ j2 : Fin m, v i2 * E.adjMat i2 j2 * v j2) + a := by
                    simp_rw [Finset.sum_add_distrib]
                    congr 1
                    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]; rfl
                _ = a + s * (∑ i2 : Fin m, ∑ j2 : Fin m, v i2 * E.adjMat i2 j2 * v j2) := add_comm _ _
            rw [hstep, hv_quad]
            have hgeom : ∑ k ∈ Finset.range (r + 2), s ^ k = 1 + s * ∑ k ∈ Finset.range (r + 1), s ^ k := by
              rw [Finset.sum_range_succ', pow_zero, add_comm]
              congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => pow_succ' s k
            rw [hgeom]; ring
          exact ⟨n * m, Nat.mul_pos hn hm, P, pv,
            lexProdDigraph_not_hasDirectedCycleLe D E hfree hE_free,
            hpv_nn, hpv_sum, hpv_eul, hpv_quad⟩
    have hbound_r : ∀ r : ℕ, a * (1 - s ^ (r + 1)) / (1 - s) ≤ eulerianNineEighthsRho := fun r => by
      obtain ⟨m, hm, E, v, hEf, hv_nn, hv_sum, hv_eul, hv_quad⟩ := hiter r
      have hle := weightedEulerian_qfree4_quad_le_rho hm E hEf v hv_nn hv_sum hv_eul
      rw [hv_quad] at hle
      have hgeom : (∑ k ∈ Finset.range (r + 1), s ^ k) = (1 - s ^ (r + 1)) / (1 - s) := by
        have h := geom_sum_mul s (r + 1)
        have h1 : (∑ k ∈ Finset.range (r + 1), s ^ k) * (1 - s) = 1 - s ^ (r + 1) := by linarith
        exact eq_div_of_mul_eq (by linarith) h1
      rw [hgeom, ← mul_div_assoc] at hle; exact hle
    have hlim : a / (1 - s) ≤ eulerianNineEighthsRho := by
      have htend : Filter.Tendsto (fun r : ℕ => a * (1 - s ^ (r + 1)) / (1 - s))
          Filter.atTop (nhds (a / (1 - s))) := by
        have hpow : Filter.Tendsto (fun r : ℕ => s ^ (r + 1)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hs_nn hs_lt).comp (Filter.tendsto_add_atTop_nat 1)
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul a |>.div_const (1 - s)
        simpa using h1
      exact le_of_tendsto htend (Filter.Eventually.of_forall hbound_r)
    have hmul : a ≤ eulerianNineEighthsRho * (1 - s) := (div_le_iff₀ (by linarith)).mp hlim
    have h4 := four_mul_eulerianNineEighthsRho_eq
    change 4 * a ≤ (2 * (120 + Real.sqrt 3935) / 325) * (1 - s)
    rw [← h4]; linarith

/-- **Strict `< 9 / 8` and Diagonal-Sum Corollaries (`V49` §1.4, Eq. 9):**
    For every nonempty finite `4`-cycle-free oriented digraph `D` and every weighted-Eulerian
    probability law `w ∈ Δ_n`:
    1. `4 wᵀ A w ≤ (9 / 8) * (1 - ‖w‖₂²)` (and strictly `<` whenever `‖w‖₂² < 1`),
    2. `4 wᵀ A w + ‖w‖₂² < 9 / 8` unconditionally (improving `2 / √3 ≈ 1.1547` down to `< 1.125`)! -/
theorem weightedEulerian_qfree4_nine_eighths_strict_and_diag {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (w : Fin n → ℝ) (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) :
    (4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) ≤
      (9 / 8 : ℝ) * (1 - ∑ i : Fin n, (w i) ^ 2)) ∧
    ((∑ i : Fin n, (w i) ^ 2) < 1 →
      4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) <
        (9 / 8 : ℝ) * (1 - ∑ i : Fin n, (w i) ^ 2)) ∧
    ((∑ i : Fin n, (w i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) < 9 / 8) := by
  have hbd := weightedEulerian_qfree4_nine_eighths_bound hn D hfree w hw_nn hw_sum heul
  have hlt := four_mul_eulerianNineEighthsRho_lt_nine_eighths
  have heq := four_mul_eulerianNineEighthsRho_eq
  have hgt1 : (1 : ℝ) < 4 * eulerianNineEighthsRho := by
    linarith [eulerianNineEighthsRho_gt_seven_twentyfifths]
  have hs_le : ∑ i : Fin n, (w i) ^ 2 ≤ 1 := by
    calc ∑ i : Fin n, (w i) ^ 2 ≤ ∑ i : Fin n, w i := Finset.sum_le_sum fun i _ => by
          have h1 : w i ≤ 1 := by
            rw [← hw_sum]; exact Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)
          nlinarith [hw_nn i]
      _ = 1 := hw_sum
  have hs_nn : 0 ≤ ∑ i : Fin n, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨by nlinarith, fun hs_lt => by nlinarith, by nlinarith⟩

end DATG.Capstone
