import checkpoints.direct_capstone.DirectCH.ContactLast

/-! # Restricting the prices to one cell

A vertex is assigned to a when every outgoing contact with the priced support
lies in the window from a through a+d, with an exit to the last cell.
Restricting the weak inequality to a can only improve the difference.
Equality inside forces the exterior parents in the preceding d cells.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {S R T : Finset V} {d : ℕ} {f : V → Label d} {m : ℝ}
    {a b : Label d} {x y : V}

structure EndsAt (D : V → V → Prop) [DecidableRel D] (S : Finset V)
    (f : V → Label d) (x : V) (a : Label d) : Prop where
  span : ∀ i ∈ children D S x, offset a (f i) ≤ d
  last : ∃ i ∈ children D S x, offset a (f i) = d

namespace EndsAt

omit [DecidableEq V] in
theorem unique (A : EndsAt D S f x a) (B : EndsAt D S f x b) : a = b := by
  obtain ⟨i, hi, e⟩ := A.last
  obtain ⟨j, hj, h⟩ := B.last
  have ib := B.span _ hi
  have ja := A.span _ hj
  rw [offset_shift a] at ib h
  have bound := offset_lt a b
  apply Eq.symm
  rw [← offset_zero]
  split at ib <;> split at h <;> omega

end EndsAt

namespace Block
variable (B : Block D w S f m)
include B

theorem ends (sx : x ∈ S) : EndsAt D S f x (f x) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨sj, xj⟩ := mem_children.mp hj
    by_cases eq : f j = f x
    · rw [offset_zero.mpr eq]
      omega
    exact ((ahead _ _).mp (B.send x sx j sj xj (Ne.symm eq))).2
  let b : Label d := f x + ⟨d, by omega⟩
  have e : offset (f x) b = d := by
    unfold offset b
    rw [add_sub_cancel_left]
  obtain ⟨i, hi, xi⟩ := B.hit _ sx b ((ahead _ _).mpr (by rw [e]; exact ⟨B.hd, le_rfl⟩))
  obtain ⟨si, eq⟩ := mem_filter.mp hi
  exact ⟨i, mem_children.mpr ⟨si, xi⟩, eq.symm ▸ e⟩

private theorem price_bounds (hf : IsQFree D 3)
    (base : ∀ i ∈ S, 0 ≤ advantage D w S i) (A : EndsAt D S f x a) :
    (∑ i ∈ children D (S \ cell S f a) x, w i) ≤ d * m ∧
      d * m ≤ (∑ i ∈ missing D (S \ cell S f a) x, w i) ∧
      (advantage D w (S \ cell S f a) x = 0 →
        (∀ i ∈ S, step a (f i) → D x i) ∧
        (∀ i ∈ S, step (f i) a → D i x)) := by
  have out : children D (S \ cell S f a) x ⊆ nextCells S f a := by
    intro i hi
    obtain ⟨h, xi⟩ := mem_children.mp hi
    obtain ⟨si, off⟩ := mem_sdiff.mp h
    have ne : f i ≠ a := fun eq => off (mem_filter.mpr ⟨si, eq⟩)
    exact mem_filter.mpr ⟨si, (ahead _ _).mpr
      ⟨Nat.pos_of_ne_zero (mt offset_zero.mp ne), A.span _ (mem_children.mpr ⟨si, xi⟩)⟩⟩
  have hi : (∑ i ∈ children D (S \ cell S f a) x, w i) ≤ d * m := by
    rw [← B.next_mass a]
    exact sum_le_sum_of_subset_of_nonneg out (fun j hj _ => (B.pos j (mem_filter.mp hj).1).le)
  obtain ⟨u, hu, eq⟩ := A.last
  have hd := B.hd
  have region (i) (h : i ∈ spanAt S f (f u)) :
      d ≤ offset a (f i) ∧ offset a (f i) ≤ 2 * d := by
    have le := (mem_filter.mp h).2
    rw [offset_shift a, eq] at le
    split at le <;> omega
  have contained : missing D (spanAt S f (f u)) x ⊆ missing D (S \ cell S f a) x := by
    intro i h
    obtain ⟨h, rest⟩ := mem_missing.mp h
    refine mem_missing.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp h).1, fun e => ?_⟩, rest⟩
    have g := (region i h).1
    rw [offset_zero.mpr (mem_filter.mp e).2] at g
    omega
  have low : d * m ≤ ∑ i ∈ missing D (spanAt S f (f u)) x, w i := by
    obtain ⟨su, xu⟩ := mem_children.mp hu
    refine B.last_cost hf base ⟨u, mem_filter.mpr ⟨su, rfl⟩, xu⟩ (fun j hj stepj => ?_)
    have le := A.span _ hj
    rw [offset_step a, eq] at stepj
    omega
  have sm : missing D (S \ cell S f a) x ⊆ S :=
    fun _ h => (mem_sdiff.mp (mem_missing.mp h).1).1
  have low' := low.trans (sum_le_sum_of_subset_of_nonneg contained
    (fun j hj _ => (B.pos j (sm hj)).le))
  refine ⟨hi, low', fun h => ?_⟩
  unfold advantage at h
  have full := saturated_subset B.pos out (filter_subset _ _) (by
    rw [B.next_mass]; linarith only [low', h])
  have full' := saturated_subset B.pos contained sm (by linarith only [h, hi, low])
  refine ⟨fun i si e => (mem_children.mp (full (mem_filter.mpr ⟨si, e⟩))).2, ?_⟩
  intro i si e
  rw [behind] at e
  have ne : f i ≠ a := fun eq => by rw [offset_zero.mpr eq] at e; omega
  have ix : i ≠ x := by
    rintro rfl
    exact ne ((B.ends si).unique A)
  by_contra no
  have xi : ¬D x i := fun h => by
    have g := A.span i (mem_children.mpr ⟨si, h⟩)
    omega
  have miss := full' (mem_missing.mpr ⟨mem_sdiff.mpr ⟨si, fun hi => ne (mem_filter.mp hi).2⟩,
    ix, no, xi⟩)
  exact e.not_ge (region i (mem_missing.mp miss).1).2

theorem restrict_advantage (hf : IsQFree D 3)
    (base : ∀ i ∈ S, 0 ≤ advantage D w S i) (A : EndsAt D S f x a) :
    advantage D w S x ≤ advantage D w (cell S f a) x := by
  obtain ⟨hi, lo, _⟩ := B.price_bounds hf base A
  rw [advantage_split (T := cell S f a) (filter_subset _ _)]
  exact add_le_of_nonpos_right (sub_nonpos.mpr (hi.trans lo))

theorem exact_contacts (hf : IsQFree D 3)
    (base : ∀ i ∈ S, 0 ≤ advantage D w S i) (A : EndsAt D S f x a)
    (hx : 0 ≤ advantage D w S x) (tie : advantage D w (cell S f a) x ≤ 0) :
    advantage D w S x = 0 ∧
      (∀ i ∈ S, step a (f i) → D x i) ∧ (∀ i ∈ S, step (f i) a → D i x) := by
  have eq := le_antisymm ((B.restrict_advantage hf base A).trans tie) hx
  refine ⟨eq, (B.price_bounds hf base A).2.2 ?_⟩
  have le := B.restrict_advantage hf base A
  rw [advantage_split (T := cell S f a) (filter_subset _ _)] at le eq
  linarith only [le, eq, tie]

end Block

end
end LeanCH.DirectCapstone.Contact
