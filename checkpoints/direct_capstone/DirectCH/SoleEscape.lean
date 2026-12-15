import checkpoints.direct_capstone.DirectCH.SourceCycle

/-! # Choosing a minimum-weight deletion without losing a last escape -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Donor
open UnitLoads TiedNeighborhoods
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {u x y : V} {w : V → ℝ} {b : ℝ}

/-- Deleting y preserves a missed successor for every arc with
both ends in S that previously had one. -/
def Safe (D : V → V → Prop) [DecidableRel D] (S : Finset V) (y : V) : Prop :=
  ∀ u ∈ S, ∀ x ∈ S, D u x → lost D x u ≠ {y}

lemma sole_min (hf : IsQFree D 3) (pw : ∀ j, 0 < w j)
    (eq : ∀ j, w j + 3 * (∑ i ∈ outN D j, w i) = b)
    (edge : D u x) (one : lost D x u = {y}) (yu : w y ≤ w u) (yx : w y ≤ w x) :
    w u = w y ∧ w x = w y ∧ Leads D u x := by
  have ny : y ∉ outN D u :=
    fun h => (mem_filter.mp (show y ∈ lost D x u by simp [one])).2 (mem_outN.mp h)
  have nx : x ∉ outN D x := fun h => no_self hf x (mem_outN.mp h)
  have sub : insert x (outN D x) ⊆ insert y (outN D u) := by
    refine insert_subset (mem_insert_of_mem (mem_outN.mpr edge)) ?_
    intro j hj
    by_cases h : D u j
    · exact mem_insert_of_mem (mem_outN.mpr h)
    have mem : j ∈ lost D x u := mem_filter.mpr ⟨hj,h⟩
    exact mem_insert.mpr (Or.inl (mem_singleton.mp (one ▸ mem)))
  have le := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (pw j).le)
  rw [sum_insert nx,sum_insert ny] at le
  refine ⟨by linarith only [le,yu,yx,eq x,eq u],by linarith only [le,yu,yx,eq x,eq u],
    edge,fun j uj ne => ?_⟩
  by_contra no
  have add : insert j (insert x (outN D x)) ⊆ insert y (outN D u) :=
    insert_subset (mem_insert_of_mem (mem_outN.mpr uj)) sub
  have bound := sum_le_sum_of_subset_of_nonneg add (fun i _ _ => (pw i).le)
  rw [sum_insert (by simp [ne,mem_outN,no]),sum_insert nx,sum_insert ny] at bound
  linarith only [bound,pw j,yu,yx,eq u,eq x]

variable [Nonempty V]

/-- At every stage one can remove a lightest remaining vertex without
destroying any last escape of an arc internal to the remaining set.
The neighborhoods are always those of the original graph. -/
theorem minimum_safe (F : ShiftFirst D 3) (pw : ∀ j, 0 < w j)
    (eq : ∀ j, w j + 3 * (∑ i ∈ outN D j, w i) = b) (ne : S.Nonempty) :
    ∃ y ∈ S, (∀ i ∈ S, w y ≤ w i) ∧ Safe D S y := by
  obtain ⟨a,ha,least⟩ := exists_min_image S w ne
  let T := S.filter fun j => w j = w a
  have good : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  by_contra! fail
  have step (y : V) (hy : y ∈ T) :
      ∃ u x, u ∈ T ∧ x ∈ T ∧ Leads D u x ∧ lost D x u = {y} := by
    obtain ⟨ys,wt⟩ := mem_filter.mp hy
    have low (i) (hi : i ∈ S) : w y ≤ w i := wt.le.trans (least i hi)
    have bad := fail y ys low
    unfold Safe at bad
    push Not at bad
    obtain ⟨u,us,x,xs,e,h⟩ := bad
    obtain ⟨wu,wx,l⟩ := sole_min F.free pw eq e h (low _ us) (low _ xs)
    exact ⟨u,x,mem_filter.mpr ⟨us,wu.trans wt⟩,mem_filter.mpr ⟨xs,wx.trans wt⟩,l,h⟩
  choose! f g h using step
  have inj : Set.InjOn f T := by
    intro i hi j hj same
    obtain ⟨_,_,li,yi⟩ := h i hi
    obtain ⟨_,_,lj,yj⟩ := h j hj
    rw [same] at li yi
    rw [li.unique F.free lj] at yi
    exact singleton_inj.mp (yi.symm.trans yj)
  have full : T.image f = T := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun j hj => (h j hj).1)) (card_image_iff.mpr inj).ge
  apply no_closed F good
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (show i ∈ T.image f by rw [full]; exact hi)
  exact ⟨g j,(h j hj).2.1,(h j hj).2.2.1⟩

end Donor

end
end LeanCH.DirectCapstone.SquareLift
