import checkpoints.direct_capstone.DirectCH.WheelMeet

/-! # Two disjoint rims are required for a counterexample at cutoff three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

/-- A set inside one outgoing neighborhood containing a positive
closed walk. Two such sets need not have the same center. -/
def HasRim (D : V → V → Prop) [DecidableRel D] (T : Finset V) : Prop :=
  ∃ i, T ⊆ outN D i ∧ ∃ l, 0 < l ∧
    ∃ x : T, hasWalk (fun u v : T => D u v) l x x

omit [DecidableRel D] [Fintype V] in
private lemma support {B : Finset V} {x y : B} {l : ℕ}
    (walk : hasWalk (fun u v : B => D u v) l x y) :
    ∃ S ⊆ B, S.card ≤ l ∧ x.val ∈ insert y.val S ∧ (0 < l → x.val ∈ S) ∧
      ∀ T : Finset V, S ⊆ T → ∀ (hx : x.val ∈ T) (hy : y.val ∈ T),
        hasWalk (fun u v : T => D u v) l ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  induction l generalizing x with
  | zero =>
    have e : x = y := walk
    subst x
    exact ⟨∅, empty_subset _, le_rfl, mem_insert_self _ _, (by omega), fun _ _ _ _ => rfl⟩
  | succ l ih =>
    obtain ⟨z, xz, rest⟩ := walk
    obtain ⟨S, sub, small, hz, _, step⟩ := ih rest
    refine ⟨insert x.val S, insert_subset x.property sub, ?_, mem_insert_of_mem
      (mem_insert_self _ _), fun _ => mem_insert_self _ _, ?_⟩
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ small)
    intro T st hx hy
    have inc : S ⊆ T := (insert_subset_iff.mp st).2
    have zt := (insert_subset hy inc) hz
    exact ⟨⟨z.val,zt⟩, xz, step T inc zt hy⟩

theorem extract (no : ¬ Hits D H q) :
    ∃ S : Finset V, HasRim D S ∧ S.card ≤ q ∧ Disjoint H S := by
  unfold Hits IsQFree at no
  push Not at no
  obtain ⟨i, l, pos, le, x, walk⟩ := no
  obtain ⟨S, sub, small, _, tailMem, step⟩ := support walk
  have xs := tailMem pos
  exact ⟨S, ⟨i, sub.trans sdiff_subset, l, pos, ⟨x.val,xs⟩, step S (by exact le_rfl) xs xs⟩,
    small.trans le, disjoint_left.mpr fun _ h e => (mem_sdiff.mp (sub e)).2 h⟩

theorem Hits.smaller_set [Nonempty V] (hit : Hits D H (Fintype.card V + 10))
    (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) :
    ∃ S : Finset V, HasRim D S ∧ S.card < H.card := by
  obtain ⟨S, rim, le, _⟩ := extract (hit.smaller hf deg size)
  have bound := hit.many hf deg size
  have hn := Fintype.card_pos (α := V)
  have nz : H.card ≠ 0 := by intro z; rw [z] at bound; simp at bound
  exact ⟨S, rim, by omega⟩

/-- Any smallest set supporting a rim has a disjoint partner. -/
theorem two [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) :
    ∃ S T, HasRim D S ∧ HasRim D T ∧ Disjoint S T := by
  classical
  have any : ∃ S : Finset V, HasRim D S := by
    by_cases h : Hits D ∅ (Fintype.card V + 10)
    · obtain ⟨S, rim, _⟩ := h.smaller_set hf deg size
      exact ⟨S, rim⟩
    obtain ⟨S, rim, _⟩ := extract h
    exact ⟨S, rim⟩
  let P := (univ : Finset (Finset V)).filter (HasRim D)
  obtain ⟨U, hU⟩ := any
  obtain ⟨S, hs, lo⟩ := exists_min_image P Finset.card
    ⟨U, mem_filter.mpr ⟨mem_univ _, hU⟩⟩
  have miss : ¬ Hits D S (Fintype.card V + 10) := by
    intro hit
    obtain ⟨T, hT, small⟩ := hit.smaller_set hf deg size
    exact small.not_ge (lo T (mem_filter.mpr ⟨mem_univ _, hT⟩))
  obtain ⟨T, hT, _, dis⟩ := extract miss
  exact ⟨S, T, (mem_filter.mp hs).2, hT, dis⟩

end
end LeanCH.DirectCapstone.Wheel

namespace LeanCH.DirectCapstone
open Finset

/-- A common vertex for the entire family is not required. It suffices
that every two directed cycles inside outgoing neighborhoods intersect. -/
theorem literal_CH3_of_intersecting_rims {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (meet : ∀ S T, Wheel.HasRim (chAdj G n) S → Wheel.HasRim (chAdj G n) T →
      ¬Disjoint S T) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  obtain ⟨S, T, s, t, dis⟩ := Wheel.two hf deg
    (by simpa only [Fintype.card_fin] using size)
  exact meet S T s t dis

end LeanCH.DirectCapstone
