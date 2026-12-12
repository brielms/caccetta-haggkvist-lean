import checkpoints.direct_capstone.DirectCH.TiedSpread
import checkpoints.direct_capstone.DirectCH.TiedClosure

/-! # A recursive near-regular CH theorem

The two local hypotheses on the tied vertices can be used as leaves.
At each internal node use a tight interval quotient. The number of
levels and the fork sizes are arbitrary. Only the tied set needs a
description, even at the first level.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section
universe u v

/-- Starting from the two local criteria, allow repeated substitution
into any tight interval. Empty cells are excluded at a split. -/
inductive Nested {V : Type u} (D : V → V → Prop) [DecidableRel D] : Finset V → Prop
  | leaf {T : Finset V}
    (simple : (∀ i ∈ T, Clique D (children D T i)) ∨
              (∀ i ∈ T, AcyclicOn D (parents D T i))) : Nested D T
  | split {T : Finset V} {d : ℕ} (hd : 0 < d) (c : V → Label d)
    (labels : IntervalOn D T c)
    (child : ∀ a, Nested D (T.filter fun i => c i = a)) : Nested D T

variable {V : Type u} [DecidableEq V] {D : V → V → Prop} [DecidableRel D] {T : Finset V}

private lemma leaf_pull {U : Type v} [Fintype U] [DecidableEq U]
    {G : U → U → Prop} [DecidableRel G] {r : ℕ} {e : U → V}
    (inj : Function.Injective e) (iso : ∀ i j, G i j ↔ D (e i) (e j))
    (incl : ∀ i ∈ tied G r, e i ∈ T)
    (simple : (∀ i ∈ T, Clique D (children D T i)) ∨
              (∀ i ∈ T, AcyclicOn D (parents D T i))) :
    (∀ i ∈ tied G r, Clique G (children G (tied G r) i)) ∨
    (∀ i ∈ tied G r, AcyclicOn G (parents G (tied G r) i)) := by
  rcases simple with forward | reverse
  · left
    intro i hi a ha b hb ne
    have push {z} (hz : z ∈ children G (tied G r) i) :
        e z ∈ children D T (e i) := by
      obtain ⟨zt, g⟩ := mem_children.mp hz
      exact mem_children.mpr ⟨incl z zt, (iso _ _).mp g⟩
    exact (forward _ (incl i hi) (push ha) (push hb) (fun h => ne (inj h))).imp
      (iso _ _).mpr (iso _ _).mpr
  right
  intro i hi S sub ne
  have push : S.image e ⊆ parents D T (e i) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨jt, g⟩ := mem_parents.mp (sub hj)
    exact mem_parents.mpr ⟨incl j jt, (iso _ _).mp g⟩
  obtain ⟨x, hx, no⟩ := reverse _ (incl i hi) _ push (ne.image e)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  exact ⟨j, hj, fun k hk h => no _ (mem_image_of_mem e hk) ((iso k j).mp h)⟩

/-- Keep the original labels during descent. The chosen class may
contain vertices outside T. Its new tied vertices all belonged to T. -/
theorem Nested.order_inside (tree : Nested D T) :
    ∀ (U : Type v) [Fintype U] [DecidableEq U] [Nonempty U]
      (G : U → U → Prop) [DecidableRel G] (r : ℕ) (e : U → V),
      Function.Injective e → (∀ i j, G i j ↔ D (e i) (e j)) →
      (∀ t ∈ T, ∃ i, e i = t) → (∀ i ∈ tied G r, e i ∈ T) →
      IsQFree G 3 → 0 < r → (∀ i, r ≤ (outN G i).card) →
      (∀ i, r ≤ (inN G i).card + 1) → 3 * r < Fintype.card U := by
  induction tree with
  | leaf simple =>
    intro U _ _ _ G _ r e inj iso _ incl free hr ho hi
    exact order_of_tied_neighborhoods free hr ho hi (leaf_pull inj iso incl simple)
  | @split T d hd c labels _ ih =>
    intro U _ _ _ G _ r e inj iso onto incl free hr ho hi
    by_contra! small
    obtain ⟨p, C⟩ := data_exists free hr ho hi small
    let R := univ.filter fun i => e i ∈ T
    let l := fun i => c (e i)
    have M : IntervalOn G R l := by
      constructor
      · intro a
        obtain ⟨t, ht, eq⟩ := labels.onto a
        obtain ⟨i, rfl⟩ := onto t ht
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, ht⟩, eq⟩
      exact fun i a j b ne => (iso i j).trans (labels.join _ (mem_filter.mp a).2
        _ (mem_filter.mp b).2 ne)
    have sub : active p ⊆ R := fun i h =>
      mem_filter.mpr ⟨mem_univ _, incl i (C.exactRows h)⟩
    obtain ⟨f, surj, fixed, proj⟩ := IntervalOn.extend C M hd sub
    obtain ⟨a, s, ne, _, hs, bound, out, inc, tiedParent⟩ :=
      partition_descent free ho hi small hd f surj proj
    let W := {i : U // f i = a}
    let _ : Nonempty W := ne
    let E := fun i j : W => G i j
    let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (G i j))
    have cover (t) (ht : t ∈ T.filter fun z => c z = a) :
        ∃ i : W, e i = t := by
      obtain ⟨h, eq⟩ := mem_filter.mp ht
      obtain ⟨i, rfl⟩ := onto t h
      exact ⟨⟨i, (fixed i (mem_filter.mpr ⟨mem_univ _, h⟩)).trans eq⟩, rfl⟩
    have stay (i : W) (hit : i ∈ tied E s) : e i ∈ T.filter (fun t => c t = a) := by
      obtain ⟨o, h⟩ := (mem_filter.mp hit).2
      have mem := incl i (mem_filter.mpr ⟨mem_univ _, tiedParent i o h⟩)
      have eq := fixed _ (mem_filter.mpr ⟨mem_univ _, mem⟩)
      exact mem_filter.mpr ⟨mem, eq.symm.trans i.property⟩
    exact bound.not_gt (ih a W E s (fun i => e i)
      (fun _ _ h => Subtype.ext (inj h)) (fun _ _ => iso _ _) cover stay
      (isQFree_subtype free (fun i => f i = a)) hs out inc)

theorem order_of_nested [Fintype V] [Nonempty V] {r : ℕ}
    (free : IsQFree D 3) (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hi : ∀ i, r ≤ (inN D i).card + 1)
    (tree : Nested D (tied D r)) : 3 * r < Fintype.card V :=
  tree.order_inside V D r id Function.injective_id (fun _ _ => Iff.rfl)
    (fun t _ => ⟨t, rfl⟩) (fun _ h => h) free hr ho hi

end
end LeanCH.DirectCapstone.TiedNeighborhoods

namespace LeanCH.DirectCapstone
open TiedNeighborhoods

/-- Literal CH at cutoff three for the recursive class of tied
neighborhoods. There are no conditions on arcs outside the tied set. -/
theorem literal_CH3_of_nested_ties {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (hi : ∀ i, r ≤ (inN (chAdj G n) i).card + 1)
    (tree : Nested (chAdj G n) (tied (chAdj G n) r)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk le => ch_noCycle_to_isQFree hloop bad k hk (le.trans hq)
  have h := order_of_nested free hr (ch_minOutdeg_to_finset_card hmin) hi tree
  rw [Fintype.card_fin] at h
  exact h.not_ge hnr

end LeanCH.DirectCapstone
