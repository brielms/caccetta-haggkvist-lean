import checkpoints.direct_capstone.DirectCH.DoubleBoundary

/-! # Large graphs covered by a small family of successor sets

A move of type i can go to every member of its prescribed set B i.
Different types may have overlapping target sets. The types are assigned
to tails, so an entire walk between types can be lifted after choosing
the last endpoint.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

noncomputable section
open Finset

namespace SuccessorCover

variable {V I : Type*} {q : ℕ} {D : V → V → Prop}

/-- The auxiliary relation uses the actual target types available
from the prescribed successor set. -/
def edge (f : V → I) (B : I → Finset V) (i j : I) : Prop :=
  ∃ y ∈ B i, f y = j

/-- The last endpoint can be chosen independently of the first one.
Consequently a positive closed walk on types closes in the same length. -/
theorem free (hf : IsQFree D q) (f : V → I) (B : I → Finset V)
    (sub : ∀ x y, y ∈ B (f x) → D x y) : IsQFree (edge f B) q := by
  have lift (k : ℕ) (i j : I) (w : hasWalk (edge f B) (k + 1) i j) :
      ∃ y, f y = j ∧ ∀ x, f x = i → hasWalk D (k + 1) x y := by
    induction k generalizing i with
    | zero =>
      obtain ⟨l, ⟨y, hy, hey⟩, w⟩ := w
      exact ⟨y, hey.trans w, fun x h => ⟨y, sub x y (h.symm ▸ hy), rfl⟩⟩
    | succ k ih =>
      obtain ⟨l, ⟨z, hz, hez⟩, w⟩ := w
      obtain ⟨y, hy, hw⟩ := ih l w
      exact ⟨y, hy, fun x h => ⟨z, sub x z (h.symm ▸ hz), hw z hez⟩⟩
  rintro (_ | k) hk hkq i w
  · omega
  obtain ⟨y, hy, hw⟩ := lift k i i w
  exact hf _ hk hkq y (hw y hy)

/-- A q-free support with at most 2q + 2 types has an entire class
whose own mass and q copies of its prescribed exits fit together. -/
theorem class_bound [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (hq : 3 ≤ q) (hf : IsQFree D q) (f : V → I) (surj : Function.Surjective f)
    (B : I → Finset V) (sub : ∀ x y, y ∈ B (f x) → D x y)
    (small : Fintype.card I ≤ 2 * q + 2) :
    ∃ i, (univ.filter (fun x => f x = i)).card + q * (B i).card ≤ Fintype.card V := by
  classical
  let _ : Nonempty I := ⟨f (Classical.arbitrary V)⟩
  let C := fun i => univ.filter (fun x => f x = i)
  let w := fun i => ((C i).card : ℝ)
  have hw (i) : 0 < w i := by
    obtain ⟨x, hx⟩ := surj i
    have h := card_pos.mpr (show (C i).Nonempty from ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
    unfold w
    exact_mod_cast h
  have mass (S : Finset I) :
      ∑ i ∈ S, (C i).card = (univ.filter fun x => f x ∈ S).card := by
    simp only [C, card_filter]
    rw [sum_comm]
    simp [eq_comm]
  obtain ⟨i, hi⟩ := weighted_vertex_le_twice_add_two hq (free hf f B sub) small w hw
  have hn : (C i).card + q * (∑ j ∈ outN (edge f B) i, (C j).card) ≤ ∑ j, (C j).card := by
    unfold w at hi
    exact_mod_cast hi
  rw [mass, mass] at hn
  simp only [mem_univ, filter_true, card_univ] at hn
  have hs : B i ⊆ univ.filter (fun x => f x ∈ outN (edge f B) i) :=
    fun x hx => mem_filter.mpr ⟨mem_univ x, mem_outN.mpr ⟨x, hx, rfl⟩⟩
  exact ⟨i, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q (card_le_card hs)) _) hn⟩

end SuccessorCover

/-- Literal CH for any degree if at most 2q + 2 prescribed sets of r
successors suffice for all tails. No regularity or size bound on the
individual classes, and no disjointness of the sets B i, is needed. -/
theorem literal_CH_of_successor_cover {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    {I : Type*} [Fintype I] (f : Fin n → I) (B : I → Finset (Fin n))
    (sub : ∀ x y, y ∈ B (f x) → chAdj G n x y) (large : ∀ i, r ≤ (B i).card)
    (small : Fintype.card I ≤ 2 * CH.ceilDiv n r + 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  classical
  by_cases hle : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle
  let q := CH.ceilDiv n r
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hnq : n ≤ q * r := by
    unfold q CH.ceilDiv
    have h := Nat.div_add_mod (n + r - 1) r
    rw [mul_comm] at h
    have := Nat.mod_lt (n + r - 1) hr
    omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hno
  have hf := ch_noCycle_to_isQFree hloop hno
  -- Remove unused types. Empty classes would have zero price.
  let g := Set.rangeFactorization f
  have surj : Function.Surjective g := Set.rangeFactorization_surjective
  have bound : Fintype.card (Set.range f) ≤ 2 * q + 2 :=
    (Fintype.card_subtype_le _).trans small
  obtain ⟨i, hi⟩ := SuccessorCover.class_bound hq hf g surj (fun i => B i.1) sub bound
  obtain ⟨x, hx⟩ := surj i
  have pos := card_pos.mpr (show (univ.filter (fun y => g y = i)).Nonempty from
    ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩)
  rw [Fintype.card_fin] at hi
  have := Nat.mul_le_mul_left q (large i.1)
  omega

end

end LeanCH.DirectCapstone
