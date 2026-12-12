import checkpoints.direct_capstone.DirectCH.ArcBalls

/-! # Small internal degrees among common successors force a short cycle

For each arc i → j, look at the minimum outdegree inside the common
successors of i and j. An empty intersection contributes zero. At
cutoff three an average at most one suffices, at arbitrary minimum
outdegree and without any requirement on indegrees.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.ArcBalls
open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r k : ℕ}

/-- A loss of one per arc still suffices when some indegree is below r.
At cutoff three the Seymour degree theorem supplies a larger loss. -/
theorem order_of_growth [Nonempty V] (free : IsQFree D (k + 2)) (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card)
    (good : k * r * size D ≤ expansion D k ∨
      (k * r * size D ≤ expansion D k + size D ∧ 0 < shortfall D r)) :
    (k + 2) * r < Fintype.card V := by
  have pos := (Nat.mul_pos (Fintype.card_pos (α := V)) hr).trans_le (size_ge D ho)
  by_contra! bad
  have b := count free ho
  have c := Nat.mul_le_mul_right (size D) bad
  rcases good with left | ⟨right, low⟩
  · nlinarith only [b, c, left, pos, Nat.zero_le (shortfall D r)]
  nlinarith only [b, c, right, low]

/-- At the literal cutoff the count has to pay for every arc and at
least two units per unit of missing indegree. -/
theorem three_cost [Nonempty V] (free : IsQFree D 3) (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (small : Fintype.card V ≤ 3 * r) :
    expansion D 1 + (1 + (3 * r - Fintype.card V)) * size D +
      (8 + 4 * (3 * r - Fintype.card V)) ≤ r * size D := by
  have h : 4 + 2 * (3 * r - Fintype.card V) ≤ shortfall D r :=
    SeymourDeletion.total_deficit_bound free hr ho small
  have ht := congrArg (· * size D) (Nat.sub_add_cancel small)
  nlinarith only [h, ht, count (k := 1) free ho]

/-- A minimum taken only over successors of both endpoints. -/
def localMin (D : V → V → Prop) [DecidableRel D] (i j : V) : ℕ :=
  if h : (common D i j).Nonempty then
    ((common D i j).image fun v => (outN D v ∩ common D i j).card).min'
      (h.image _)
  else 0

def totalMin (D : V → V → Prop) [DecidableRel D] : ℕ := arcSum D (localMin D)

lemma localMin_le {i j v} (hv : v ∈ common D i j) :
    localMin D i j ≤ (outN D v ∩ common D i j).card := by
  rw [localMin, dite_eq_left (show (common D i j).Nonempty from ⟨v, hv⟩)]
  exact min'_le _ _ (mem_image_of_mem _ hv)

lemma choose_min (free : IsQFree D 3) (i j : V) :
    ∃ v ∈ seed D i j, (outN D v ∩ seed D i j).card = localMin D i j := by
  by_cases h : (common D i j).Nonempty
  · have hh := min'_mem ((common D i j).image fun v => (outN D v ∩ common D i j).card)
      (h.image _)
    obtain ⟨v, hv, e⟩ := mem_image.mp hh
    refine ⟨v, mem_insert_of_mem hv, ?_⟩
    have vj := isQFree_asym (by decide) free (mem_outN.mp (mem_inter.mp hv).2)
    have same : outN D v ∩ seed D i j = outN D v ∩ common D i j := by
      ext t
      simp only [mem_inter, seed, mem_insert, mem_outN]
      exact ⟨fun ⟨vt, ct⟩ => ⟨vt, ct.resolve_left fun eq => vj (eq ▸ vt)⟩,
        fun ⟨vt, ct⟩ => ⟨vt, .inr ct⟩⟩
    rw [same, localMin, dite_eq_left h]
    exact e
  refine ⟨j, mem_insert_self _ _, ?_⟩
  rw [localMin, dite_eq_right h]
  simp [seed, not_nonempty_iff_eq_empty.mp h, mem_outN, isQFree_irrefl (by decide) free j]

/-- One minimum-degree vertex of the seed supplies the rest of the
required degree outside the seed. -/
lemma pays (free : IsQFree D 3) (ho : ∀ i, r ≤ (outN D i).card) (i j : V) :
    r ≤ (growth D 1 i j).card + localMin D i j := by
  classical
  obtain ⟨v, hv, he⟩ := choose_min free i j
  have sub : outN D v \ seed D i j ⊆ growth D 1 i j := by
    intro t ht
    obtain ⟨vt, miss⟩ := mem_sdiff.mp ht
    have b : t ∈ outBall D 1 v :=
      mem_filter.mpr ⟨mem_univ _, 1, le_rfl, le_rfl, t, mem_outN.mp vt, rfl⟩
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v, hv, b⟩, miss⟩
  have hc := card_inter_add_card_sdiff (outN D v) (seed D i j)
  have := card_le_card sub
  have := ho v
  omega

theorem three_min [Nonempty V] (free : IsQFree D 3) (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (small : Fintype.card V ≤ 3 * r) :
    (1 + (3 * r - Fintype.card V)) * size D + (8 + 4 * (3 * r - Fintype.card V)) ≤
      totalMin D := by
  have h := arcSum_mono D (f := fun _ _ => r)
    (g := fun i j => (growth D 1 i j).card + localMin D i j)
    (fun i j _ => pays free ho i j)
  rw [arcSum_const, arcSum_add, Nat.mul_comm] at h
  change r * size D ≤ expansion D 1 + totalMin D at h
  have := three_cost free hr ho small
  omega

end
end LeanCH.DirectCapstone.ArcBalls

namespace LeanCH.DirectCapstone
open ArcBalls

/-- A sufficient test at the literal ceiling, using the mean number
of new vertices reached from the seeds over the first q − 2 steps. -/
theorem literal_CH_of_arc_growth {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (growth : let D := chAdj G n
              let k := CH.ceilDiv n r - 2
              k * r * size D ≤ expansion D k ∨
               (k * r * size D ≤ expansion D k + size D ∧ 0 < shortfall D r)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have eq := Nat.sub_add_cancel (show 2 ≤ CH.ceilDiv n r by omega)
  have free : IsQFree (chAdj G n) (CH.ceilDiv n r - 2 + 2) := by
    rw [eq]
    exact ch_noCycle_to_isQFree hloop bad
  have h := order_of_growth free hr (ch_minOutdeg_to_finset_card hmin) growth
  rw [Fintype.card_fin, eq, CH.ceilDiv] at h
  have hd := Nat.div_add_mod (n + r - 1) r
  rw [mul_comm] at hd
  have := Nat.mod_lt (n + r - 1) hr
  omega

/-- A disjunction of two tests at cutoff three. The first uses exact
one-step expansion, the second only the induced common successors. -/
theorem literal_CH3_of_arc_boundaries {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (small : n ≤ 3 * r)
    (good : let D := chAdj G n
            let b := (1 + (3 * r - n)) * size D + (8 + 4 * (3 * r - n))
            r * size D < expansion D 1 + b ∨ totalMin D < b) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases tiny : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin tiny
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk le => ch_noCycle_to_isQFree hloop bad k hk (le.trans hq)
  have hs : Fintype.card (Fin n) ≤ 3 * r := by simpa using small
  have ho := ch_minOutdeg_to_finset_card hmin
  rcases good with high | low
  · have h := three_cost free hr ho hs
    rw [Fintype.card_fin, add_assoc] at h
    exact high.not_ge h
  have h := three_min free hr ho hs
  rw [Fintype.card_fin] at h
  exact low.not_ge h

/-- An average of at most one over all arcs always suffices. There is
no assumption on the indegrees. -/
theorem literal_CH3_of_common_exits {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (small : n ≤ 3 * r)
    (low : totalMin (chAdj G n) ≤ size (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_arc_boundaries hn hr hloop hmin small
  right
  rw [Nat.add_mul, one_mul]
  omega

end LeanCH.DirectCapstone
