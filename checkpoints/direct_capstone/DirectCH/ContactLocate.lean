import checkpoints.direct_capstone.DirectCH.ContactBlocks
import checkpoints.direct_capstone.DirectCH.ContactCharge
import checkpoints.direct_capstone.DirectCH.ContactRestrict
import checkpoints.direct_capstone.DirectCH.ContactTally

/-! # A tied witness with zero prices allowed

The test is on R and the weak law is priced only on S ⊆ R.
Induct on the priced support. Inside an interval block use a different
test set for each cell. These enlarged cells are disjoint and each
outside vertex is counted at most d times.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {S R T : Finset V} {d : ℕ} {f : V → Label d} {m : ℝ}
    {a b : Label d} {x y : V}

namespace Block
variable (B : Block D w S f m)
include B

theorem proper_cell (a : Label d) : cell S f a ⊂ S := by
  obtain ⟨i, hi⟩ := B.onto (start a)
  obtain ⟨si, eq⟩ := mem_filter.mp hi
  exact ⟨filter_subset _ _, fun sub =>
    distinct (Interval.free d) (start_step B.hd a) (eq.symm.trans (mem_filter.mp (sub si)).2)⟩

theorem combine (hf : IsQFree D 3) (nn : ∀ i ∈ R, 0 ≤ z i) (sub : S ⊆ R)
    (base : ∀ i ∈ R, 0 ≤ advantage D w S i)
    (exits : ∀ i ∈ R, (children D S i).Nonempty)
    (local_witness : ∀ a, Located D w z (cell S f a) (district D R S f a)) :
    Located D w z S R := by
  let U := district D R S f
  have local' (a : Label d) : ∃ x ∈ U a, advantage D w S x = 0 ∧ Represents D S f a x ∧
      z x + 3 * (∑ j ∈ children D (U a) x, z j) ≤ ∑ j ∈ U a, z j := by
    obtain ⟨x, hx, eq, own, price⟩ := local_witness a
    obtain ⟨rx, mark⟩ := district_iff.mp hx
    obtain ⟨tie, _, prev⟩ := B.exact_contacts hf (fun i hi => base i (sub hi))
      mark (base _ rx) eq.le
    exact ⟨x, hx, tie, ⟨prev, own⟩, price⟩
  choose g hg eq rep small using local'
  have cost (y) (ry : y ∈ R) :
      (univ.filter fun a : Label d => D (g a) y ∧ y ∉ U a).card ≤ d := by
    by_contra! many
    obtain ⟨a, all⟩ := B.external_parents hf (fun i hi => base i (sub hi)) (base _ ry)
      (exits _ ry) ry rep (fun _ hi => (mem_filter.mp hi).2) many
    have le := (card_le_card (t := univ.filter fun j : Label d => step j a)
      (fun j hj => mem_filter.mpr ⟨mem_univ _, all j hj⟩)).trans (before_count a)
    exact many.not_ge le
  obtain ⟨a, ok⟩ := tally nn (U := U) (fun _ _ h => (district_iff.mp h).1)
    (fun _ _ ne => district_disjoint ne) small cost
  refine ⟨g a, (district_iff.mp (hg a)).1, eq a, ?_, ok⟩
  rcases (rep a).own with h | ⟨i, hi, e⟩
  · exact .inl (mem_filter.mp h).1
  exact .inr ⟨i, (mem_filter.mp hi).1, e⟩

end Block

/-- A nonempty priced support suffices. The only recursive assumption
on test weights concerns subsets of a single outgoing neighborhood. -/
theorem locate (hf : IsQFree D 3) (child : Below D z S R)
    (sn : S.Nonempty) (pos : ∀ i ∈ S, 0 < w i) (sub : S ⊆ R)
    (nn : ∀ i ∈ R, 0 ≤ z i) (base : ∀ i ∈ R, 0 ≤ advantage D w S i) :
    Located D w z S R := by
  classical
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases exits : ∀ i ∈ R, i ∉ S → (children D S i).Nonempty
    case neg =>
      push Not at exits
      obtain ⟨x, rx, off, no⟩ := exits
      exact locate_receiver hf child nn sn pos base rx off (not_nonempty_iff_eq_empty.mpr no)
    by_cases one : S.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp one
      exact locate_one hf nn (sub (mem_singleton_self _)) exits
    by_cases strong : ∀ T : Finset V, T.Nonempty → T ⊂ S →
        ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ D i j
    case neg =>
      push Not at strong
      obtain ⟨T, nt, lt, closed⟩ := strong
      exact locate_restrict hf nn pos sub base lt.1 closed (fun Y ty yr by' =>
        ih T lt (fun i hi U nu cut => child i (lt.1 hi) U nu (by
          intro j hj
          obtain ⟨sj, off⟩ := mem_sdiff.mp (cut hj)
          obtain ⟨yj, ij⟩ := mem_children.mp sj
          exact mem_sdiff.mpr ⟨mem_children.mpr ⟨yr yj, ij⟩,
            fun h => closed i hi j h off ij⟩)) nt (fun i hi => pos i (lt.1 hi)) ty
          (fun i hi => nn i (yr hi)) by')
    have many : 2 ≤ S.card := by have := card_pos.mpr sn; omega
    obtain ⟨d, f, m, B⟩ := exists_block many hf strong pos (w := w)
      (fun i hi => sub_nonneg.mp (base _ (sub hi)))
    have rows (i) (ri : i ∈ R) : (children D S i).Nonempty := by
      by_cases si : i ∈ S
      · obtain ⟨j, hj, _⟩ := (B.ends si).last
        exact ⟨j, hj⟩
      exact exits _ ri si
    refine B.combine hf nn sub base rows fun a => ih _ (B.proper_cell a)
      (fun i hi U nu cut => child i (mem_filter.mp hi).1 U nu (by
        intro j hj
        obtain ⟨sj, off⟩ := mem_sdiff.mp (cut hj)
        obtain ⟨yj, ij⟩ := mem_children.mp sj
        obtain ⟨rj, mark⟩ := district_iff.mp yj
        exact mem_sdiff.mpr ⟨mem_children.mpr ⟨rj, ij⟩, fun h =>
          off (mem_filter.mpr ⟨h, (B.ends h).unique mark⟩)⟩))
      (B.onto a) (fun i hi => pos i (mem_filter.mp hi).1) (B.included sub a)
      (fun i hi => nn i (district_iff.mp hi).1) (fun i hi => ?_)
    obtain ⟨ri, mark⟩ := district_iff.mp hi
    exact (base i ri).trans (B.restrict_advantage hf (fun j hj => base j (sub hj)) mark)

end
end LeanCH.DirectCapstone.Contact
