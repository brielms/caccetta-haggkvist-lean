import checkpoints.direct_capstone.DirectCH.ContactParents
import checkpoints.direct_capstone.DirectCH.ContactProjection

/-! # Lifting a recursive interval structure through a reverse law

A prime equality support is a tight interval as soon as the reverse
probability supplied by the simultaneous cuts has an interval tree
on its positive support. No prior conclusion about the remaining
vertices or their contact with the support is needed.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open SeymourCuts
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S R : Finset V} {c : V → Label d} {m : ℝ}
    {x y : V} {b a : Label d} {s l : ℕ}

variable [Fintype V]

private lemma exits_to_active (hf : IsQFree D 3) (strong : StronglyConnected D)
    (Z : Zone D w univ S) (ne : S.Nonempty)
    (off : x ∉ S) : (children D S x).Nonempty := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨n, walk⟩ := strong x i
  induction n generalizing x with
  | zero =>
    change x = i at walk
    exact (off (walk.symm ▸ hi)).elim
  | succ n ih =>
    obtain ⟨y, xy, rest⟩ := walk
    by_contra no
    have yo : y ∉ S := fun ys => no ⟨y, mem_children.mpr ⟨ys, xy⟩⟩
    obtain ⟨j, hj⟩ := ih yo rest
    obtain ⟨js, yj⟩ := mem_children.mp hj
    exact isQFree_no_tri le_rfl hf xy yj (Z.all_parents (mem_univ _) off no j js)

/-- For a graph which is strong but need not be saturated, all arcs
between distinct labels project to forward steps. -/
theorem Tree.projection (T : Tree D w S) (C : Coupled D p w)
    (many : 2 ≤ Fintype.card V) (strong : StronglyConnected D)
    (Z : Zone D w univ S) :
    ∃ d, ∃ f : V → Label d, Projected D f := by
  cases T with
  | one i =>
    obtain ⟨x, hx⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i} : Finset V).card < (univ : Finset V).card by
        rw [card_singleton, card_univ]
        exact many)
    obtain ⟨j, hj⟩ := exits_to_active C.free strong Z (singleton_nonempty i) hx.2
    obtain ⟨k, hk⟩ := Z.singleton rfl hx.1 hx.2
    have eq : j = k := (mem_singleton.mp (mem_children.mp hj).1).trans
      (mem_singleton.mp (mem_parents.mp hk).1).symm
    exact (asym C.free (mem_children.mp hj).2 (eq.symm ▸ (mem_parents.mp hk).2)).elim
  | @node d S c m L next =>
    obtain ⟨f, F⟩ := routes C Z L
    obtain ⟨i, hi, _⟩ := L.nonempty 0
    have good (x) (off : x ∉ S) : Ordinary D univ S x :=
      ⟨mem_univ _, off, exits_to_active C.free strong Z ⟨i, hi⟩ off,
        (Tree.node L next).parents_nonempty C Z x (mem_univ _) off⟩
    have all (x) : Eligible D univ S x := or_iff_not_imp_left.mpr (good x)
    have own := own_of_smaller f fun a => (next a).parents_nonempty C (F.zone C.free Z L a)
    refine ⟨d, f, L.hd, ?_, fun _ _ e ne => L.project_arc C.free f F.keep
      (fun x _ hi => F.send (all x) hi) (fun x _ hi => F.receive (all x) hi)
      (fun x ho => own x (good x ho)) e ne⟩
    intro a
    obtain ⟨j, hj, eq⟩ := L.nonempty a
    exact ⟨j, (F.keep _ hj).trans eq⟩

/-- The denominator of the reverse probability and the number of
zero entries are unrestricted. -/
theorem tight_of_reverse_tree (P : PrimeTie D p) (C : Coupled D p w)
    (T : Tree D w (active w)) : TightInterval D := by
  obtain ⟨_, _, proj⟩ := T.projection C P.many P.strong (root C)
  exact proj.tight P.free P.prime P.paths

/-- A non-interval prime cannot have a tree on the positive support
of any reverse law satisfying the simultaneous cuts. -/
theorem no_reverse_tree (P : PrimeTie D p) (bad : ¬TightInterval D) :
    ∃ w, Coupled D p w ∧ ¬Tree D w (active w) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) P.many)
  obtain ⟨w, C⟩ := coupled P.free P.pos P.total P.tie
  exact ⟨w, C, fun tree => bad (tight_of_reverse_tree P C tree)⟩

end
end LeanCH.DirectCapstone.Contact
