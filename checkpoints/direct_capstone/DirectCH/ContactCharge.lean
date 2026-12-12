import checkpoints.direct_capstone.DirectCH.ContactPair
import checkpoints.direct_capstone.DirectCH.ContactBand

/-! # Counting the representatives outside the assigned cell

Assign a vertex to a label if its exits to the support occupy the
corresponding window and reach the last cell. A representative in
each class then reaches any fixed vertex from at most d other classes.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {S R T : Finset V} {d : ℕ} {f : V → Label d} {m : ℝ}
    {a b : Label d} {x y : V}

open scoped Classical

def district (D : V → V → Prop) [DecidableRel D] (R S : Finset V)
    (f : V → Label d) (a : Label d) : Finset V :=
  R.filter fun x => EndsAt D S f x a

omit [DecidableEq V] in
lemma district_iff : x ∈ district D R S f a ↔ x ∈ R ∧ EndsAt D S f x a := mem_filter

omit [DecidableEq V] in
lemma district_disjoint (ne : a ≠ b) :
    Disjoint (district D R S f a) (district D R S f b) :=
  disjoint_left.mpr (fun _ h k => ne ((district_iff.mp h).2.unique (district_iff.mp k).2))

namespace Block
variable (B : Block D w S f m)
include B

theorem included (sub : S ⊆ R) (a : Label d) : cell S f a ⊆ district D R S f a := by
  intro i hi
  obtain ⟨si, eq⟩ := mem_filter.mp hi
  exact district_iff.mpr ⟨sub si, eq ▸ B.ends si⟩

theorem external_parents (hf : IsQFree D 3)
    (base : ∀ i ∈ S, 0 ≤ advantage D w S i) (hy : 0 ≤ advantage D w S y)
    (ne : (children D S y).Nonempty) (ry : y ∈ R)
    {g : Label d → V} (rep : ∀ i, Represents D S f i (g i))
    {P : Finset (Label d)} (edges : ∀ i ∈ P, D (g i) y ∧ y ∉ district D R S f i)
    (many : d < P.card) : ∃ a, ∀ i ∈ P, step i a := by
  let J := (children D S y).image f
  have avoid (j) (hj : j ∈ J) (i) (hi : i ∈ P) : ¬step j i := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
    obtain ⟨su, yu⟩ := mem_children.mp hu
    exact fun e => isQFree_no_tri le_rfl hf (edges _ hi).1 yu ((rep i).before u su e)
  rcases band_of_many B.hd (ne.image f) many avoid with ⟨a, bounds, last⟩ |
      ⟨a, b, two, lo, hi, ap⟩
  · have A : EndsAt D S f y a := by
      refine ⟨fun i hi => bounds _ (mem_image_of_mem f hi), ?_⟩
      obtain ⟨j, hj, eq⟩ := last
      obtain ⟨u, hu, su⟩ := mem_image.mp hj
      exact ⟨u, hu, su.symm ▸ eq⟩
    have forward : ∀ i ∈ P, i = a ∨ step i a := by
      by_cases first : a ∈ J
      · exact band_parents avoid last first
      have tie : advantage D w (cell S f a) y ≤ 0 := by
        have empty : children D (cell S f a) y = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro j hj
          obtain ⟨hj, yj⟩ := mem_children.mp hj
          obtain ⟨sj, eq⟩ := mem_filter.mp hj
          exact first (mem_image.mpr ⟨j, mem_children.mpr ⟨sj, yj⟩, eq⟩)
        rw [advantage, empty, sum_empty]
        exact sub_nonpos.mpr (sum_nonneg fun j hj =>
          (B.pos j (mem_filter.mp (mem_missing.mp hj).1).1).le)
      have next := (B.exact_contacts hf base A hy tie).2.1
      apply band_parents_short B.hd avoid last
      intro j eq
      have full (i) (hi : i ∈ cell S f j) : D y i := by
        obtain ⟨si, e⟩ := mem_filter.mp hi
        exact next _ si ((ahead _ _).mpr (by rw [e, eq]; exact ⟨by decide, B.hd⟩))
      obtain ⟨v, hv⟩ := B.onto j
      exact ⟨mem_image.mpr ⟨v, mem_children.mpr ⟨(mem_filter.mp hv).1, full v hv⟩,
          (mem_filter.mp hv).2⟩, fun hj => (rep j).incomplete hf (edges _ hj).1 full⟩
    refine ⟨a, fun i hi => (forward _ hi).resolve_left fun e => ?_⟩
    exact (edges _ hi).2 (district_iff.mpr ⟨ry, e.symm ▸ A⟩)
  exact ((rep a).incomplete hf (edges _ ap).1 (B.two_cells hf base hy lo hi two)).elim

end Block

end
end LeanCH.DirectCapstone.Contact
