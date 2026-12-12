import checkpoints.direct_capstone.DirectCH.ContactZone

/-! # Elimination of all interior gaps at an interval quotient

The parent lists of all intermediaries fit inside the target lists.
They cannot belong to vertices with empty target lists, because those
vertices receive a whole interval of classes. This is where we use
both the weighted lower bound and the cardinality comparison.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open SeymourCuts
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S R : Finset V} {c : V → Label d} {m : ℝ}
    {x y : V} {b a : Label d} {s l : ℕ}

private lemma no_active_path (L : Level D w S c m) (B : Profile D S c y b s)
    {i} (hit : i ∈ interior D S c y b s) (ix : D i x) (xy : D x y) : x ∉ S := by
  intro xs
  obtain ⟨hi, pos, le⟩ := inside_iff.mp hit
  have lim := B.limit
  have bound : offset b (c x) = 0 ∨ s + d < offset b (c x) :=
    (B.cover _ (mem_parents.mpr ⟨xs, xy⟩)).imp offset_zero.mpr id
  have ne : c i ≠ c x := by
    intro e
    rw [e] at pos le
    omega
  have arc := (L.join i (mem_missing.mp hi).1 x xs ne).mp ix
  rw [offset_step b] at arc
  omega

private lemma propagate (hf : IsQFree D 3) (Z : Zone D w R S) (L : Level D w S c m)
    (hx : Ordinary D R S x) (hy : Ordinary D R S y)
    (A : Profile D S c x a l) (B : Profile D S c y b s)
    (sub : parents D S x ⊆ interior D S c y b s) :
    (interior D S c x a l).Nonempty := by
  by_contra empty
  have lim := (no_gaps L A hx.off (Z.balance _ hx.here)
    (not_nonempty_iff_eq_empty.mp empty)).1
  let W := S.filter fun i => 2 * d + 1 ≤ offset a (c i) ∧ offset a (c i) < 2 * d + 1 + d
  have part : W ⊆ parents D S x := by
    intro i hi
    obtain ⟨is, lo, _⟩ := mem_filter.mp hi
    exact A.full i is (by omega)
  have eq : ∑ i ∈ W, w i = d * m := L.offset_mass a (2 * d + 1) d (by omega)
  have sm := small_interior L B hy.off hy.inc (Z.balance _ hy.here) hf
  exact sm.not_ge (eq.symm.trans_le (sum_le_sum_of_subset_of_nonneg (part.trans sub)
    (fun i h _ => (L.pos i (mem_missing.mp (inside_iff.mp h).1).1).le)))

variable [Fintype V]

/-- The list argument works at each recursive level, with the original
prices and no rescaling. -/
theorem clear (C : Coupled D p w) (Z : Zone D w R S) (L : Level D w S c m)
    {a : V → Label d} {l : V → ℕ}
    (sh : ∀ x, Ordinary D R S x → Profile D S c x (a x) (l x))
    (y : V) (hy : Ordinary D R S y) : interior D S c y (a y) (l y) = ∅ := by
  classical
  let H (x : V) := if Ordinary D R S x then interior D S c x (a x) (l x) else ∅
  let K (x : V) := if (H x).Nonempty then parents D S x else ∅
  have hit {z i} (hi : i ∈ H z) : Ordinary D R S z ∧ i ∈ interior D S c z (a z) (l z) := by
    by_cases h : Ordinary D R S z
    · exact ⟨h, by simpa [H, h] using hi⟩
    simp [H, h] at hi
  have hs {z i} (hi : i ∈ H z) : i ∈ missing D S z := (inside_iff.mp (hit hi).2).1
  have lists : Coupled.Lists D w H K := by
    refine ⟨fun z i hi => L.pos _ (mem_missing.mp (hs hi)).1, ?_, ?_, ?_⟩
    · intro z i hi
      obtain ⟨_, ne, no, back⟩ := mem_missing.mp (hs hi)
      exact mem_filter.mpr ⟨mem_univ _, ne.symm, no, back⟩
    · intro z i x hi ix xz
      obtain ⟨hz, target⟩ := hit hi
      have xs := no_active_path L (sh z hz) target ix xz
      have is := (mem_missing.mp (hs hi)).1
      have hx := Z.intermediary C.free hz.here hz.off hz.out is ix xz xs
      have sub := confined C.free hz.off (sh x hx) (sh z hz) xz target ix
      have ne : (H x).Nonempty := by
        rw [show H x = _ from ite_eq_left hx]
        exact propagate C.free Z L hx hz (sh _ hx) (sh _ hz) sub
      rw [show K x = _ from ite_eq_left ne, show H z = _ from ite_eq_left hz]
      exact ⟨Z.zero _ hx.here xs, mem_parents.mpr ⟨is, ix⟩, card_le_card sub⟩
    intro x ne
    by_contra empty
    simp [K, empty] at ne
  simpa only [H, hy, ↓reduceIte] using C.eliminate lists y

end
end LeanCH.DirectCapstone.Contact
