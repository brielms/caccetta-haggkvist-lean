import checkpoints.direct_capstone.DirectCH.GapMultiplier

/-! # Restricting a minimum to a smaller graph

A vertex with no nonneighbor cannot send a length-two walk outside
its successor set. If a vertex has zero weight, restrict to all
positive weights instead. In either case the outgoing floor survives.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h z p : V → ℝ}

private lemma induced_row (D : V → V → Prop) [DecidableRel D] (T : Finset V)
    (i : T) (w : V → ℝ) :
    (∑ j ∈ outN (fun x y : T => D x.1 y.1) i, w j.1) =
      ∑ j ∈ outN D i.1 ∩ T, w j := by
  refine sum_bij (fun j _ => j.1) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_ (fun _ _ => rfl)
  · intro j hj
    have ij := mem_outN.mp hj
    exact mem_inter.mpr ⟨mem_outN.mpr ij, j.2⟩
  intro j hj
  obtain ⟨ij, jt⟩ := mem_inter.mp hj
  have edge := mem_outN.mp ij
  exact ⟨⟨j, jt⟩, mem_outN.mpr edge, rfl⟩

theorem induced_price (D : V → V → Prop) [DecidableRel D] (nn : ∀ i, 0 ≤ w i)
    (T : Finset V) :
    pairMass (fun j : T => w j.1) (gaps (fun x y : T => D x.1 y.1)) ≤
      pairMass w (gaps D) := by
  let R := fun x y : T => D x.1 y.1
  let u : T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let e := Function.Embedding.prodMap u u
  have sub : (gaps R).map e ⊆ gaps D := by
    intro k hk
    obtain ⟨⟨i, j⟩, pair, rfl⟩ := mem_map.mp hk
    obtain ⟨d, a, b⟩ := mem_gaps.mp pair
    exact mem_gaps.mpr ⟨fun h => d (Subtype.ext h), a, b⟩
  have le := sum_le_sum_of_subset_of_nonneg (f := fun i : V × V => w i.1 * w i.2)
    sub (fun i _ _ => mul_nonneg (nn i.1) (nn i.2))
  rw [sum_map] at le
  exact le

theorem induced_linked (D : V → V → Prop) [DecidableRel D] (nn : ∀ i, 0 ≤ w i)
    (T : Finset V) :
    pairMass (fun j : T => w j.1) (linked (fun x y : T => D x.1 y.1)) ≤
      pairMass w (linked D) := by
  let R := fun x y : T => D x.1 y.1
  let u : T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let e := Function.Embedding.prodMap u u
  have lift (i j : T) (h : (i, j) ∈ second R (arrows R)) :
      (i.1, j.1) ∈ second D (arrows D) := by
    obtain ⟨g, k, edge, kj⟩ := mem_second.mp h
    obtain ⟨d, a, b⟩ := mem_gaps.mp g
    have step := mem_arrows.mp edge
    exact mem_second.mpr ⟨mem_gaps.mpr ⟨fun q => d (Subtype.ext q), a, b⟩,
      k.1, mem_arrows.mpr step, kj⟩
  have sub : (linked R).map e ⊆ linked D := by
    intro k hk
    obtain ⟨⟨i, j⟩, pair, rfl⟩ := mem_map.mp hk
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp pair).2.imp (lift i j) (lift j i)⟩
  have le := sum_le_sum_of_subset_of_nonneg (f := fun i : V × V => w i.1 * w i.2)
    sub (fun i _ _ => mul_nonneg (nn i.1) (nn i.2))
  rw [sum_map] at le
  exact le

theorem restrict_or_linked (hf : IsQFree D 3) (f : Feasible D 1 w) :
    ((∀ i, 0 < w i) ∧ ∀ i, 0 < ∑ j ∈ rowSet (linked D) i, w j) ∨
      ∃ T : Finset V, T.card < Fintype.card V ∧
        Feasible (fun i j : T => D i.1 j.1) 1 (fun i => w i.1) := by
  by_cases pos : ∀ i, 0 < w i
  · by_cases paid : ∀ i, 0 < ∑ j ∈ rowSet (linked D) i, w j
    · exact Or.inl ⟨pos, paid⟩
    push Not at paid
    obtain ⟨i, small⟩ := paid
    have closed (j : V) (hj : j ∈ outN D i) : outN D j ⊆ outN D i := by
      intro k hk
      by_contra miss
      have ij := mem_outN.mp hj
      have jk := mem_outN.mp hk
      have gap : k ∈ rowSet (linked D) i := by
        apply row_mem.mpr
        refine mem_filter.mpr ⟨mem_univ _, Or.inl (mem_second.mpr ⟨?_, j, mem_arrows.mpr ij, jk⟩)⟩
        exact mem_gaps.mpr ⟨fun (eq : i = k) => isQFree_asym (by decide) hf ij (eq.symm ▸ jk),
          fun ik => miss (mem_outN.mpr ik), isQFree_no_tri le_rfl hf ij jk⟩
      exact (pos k).not_ge ((single_le_sum (fun y _ => f.1 y) gap).trans small)
    have ne : (outN D i).Nonempty := by
      by_contra! e
      have a := f.2.2 i (pos i)
      norm_num [e] at a
    have miss : i ∉ outN D i := fun h => isQFree_irrefl (by decide) hf i (mem_outN.mp h)
    refine Or.inr ⟨outN D i, card_lt_univ_of_notMem miss, fun j => f.1 j.1,
      ⟨⟨ne.choose, ne.choose_spec⟩, pos _⟩, fun j hj => ?_⟩
    rw [induced_row, inter_eq_left.mpr (closed j.1 j.2)]
    exact f.2.2 j.1 hj
  push Not at pos
  obtain ⟨i, hi⟩ := pos
  let T := univ.filter fun j => 0 < w j
  have miss : i ∉ T := fun h => hi.not_gt (mem_filter.mp h).2
  obtain ⟨j, jp⟩ := f.2.1
  refine Or.inr ⟨T, card_lt_univ_of_notMem miss, fun k => f.1 k.1,
    ⟨⟨j, mem_filter.mpr ⟨mem_univ _, jp⟩⟩, jp⟩, fun k kp => ?_⟩
  rw [induced_row]
  refine (f.2.2 k.1 kp).trans_eq (sum_subset inter_subset_left ?_).symm
  intro y hy out
  exact le_antisymm (le_of_not_gt fun yp =>
    out (mem_inter.mpr ⟨hy, mem_filter.mpr ⟨mem_univ _, yp⟩⟩)) (f.1 y)

theorem restrict_or_positive (hf : IsQFree D 3) (f : Feasible D 1 w) :
    ((∀ i, 0 < w i) ∧ ∀ i, 0 < chargeAt D w i) ∨
      ∃ T : Finset V, T.card < Fintype.card V ∧
        Feasible (fun i j : T => D i.1 j.1) 1 (fun i => w i.1) := by
  rcases restrict_or_linked hf f with ⟨pos, paid⟩ | cut
  · refine Or.inl ⟨pos, fun i => (paid i).trans_le ?_⟩
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => f.1 j)
    exact fun j hj => row_mem.mpr (linked_subset D (row_mem.mp hj))
  exact Or.inr cut

end
end LeanCH.DirectCapstone.PathPrune.Cost
