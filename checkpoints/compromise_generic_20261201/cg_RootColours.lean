import checkpoints.compromise_generic_20261201.cg_MaxRoot
import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven BudgetTable

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

def mark (y : V) (split : Bool) :=
  (neutral adj y).filter fun x => split = false ∨ (outN adj x ∩ outN adj y).Nonempty

def tag (y : V) (split : Bool) (x : V) : Nat :=
  if adj y x then 0 else if adj x y then 3 else if x ∈ mark adj y split then 1 else 2

def rootShape (y : V) (split : Bool) : Shape :=
  ⟨(outN adj y).card,(inN adj y).card,(neutral adj y).card,(mark adj y split).card,split⟩

variable {adj}

theorem mark_pooled (y : V) : mark adj y false = neutral adj y := by simp [mark]

theorem tag_zero (y x : V) (split : Bool) : tag adj y split x = 0 ↔ adj y x := by
  unfold tag; split_ifs <;> simp_all

theorem tag_three (digon : ∀ u v, adj u v → ¬ adj v u) (y x : V) (split : Bool) :
    tag adj y split x = 3 ↔ adj x y := by
  unfold tag; split_ifs <;> simp_all

theorem tag_one (y x : V) (split : Bool) : tag adj y split x = 1 ↔ x ∈ mark adj y split := by
  have non (h : x ∈ mark adj y split) : ¬adj y x ∧ ¬adj x y := by
    have n := (mem_filter.mp h).1
    exact ⟨fun e => (mem_sdiff.mp n).2 ((mem_outN _ _ _).mpr e),
      fun e => (mem_sdiff.mp (mem_sdiff.mp n).1).2 ((mem_inN _ _ _).mpr e)⟩
  unfold tag; split_ifs <;> simp_all

theorem tag_two (y x : V) (split : Bool) (hx : x ≠ y) :
    tag adj y split x = 2 ↔ x ∈ neutral adj y \ mark adj y split := by
  simp only [tag,neutral,available,mem_sdiff,mem_erase,mem_univ,and_true,mem_inN,mem_outN]
  split_ifs <;> simp_all

theorem tag_capacities (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (y : V) (split : Bool) (i : ℕ) (hi : i < 4) :
    ((univ.erase y).filter (fun u => tag adj y split u = i)).card = size (rootShape adj y split) i := by
  have B (u : V) : u ∈ univ.erase y ↔ u ≠ y := by simp
  have out : (univ.erase y).filter (fun u => tag adj y split u = 0) = outN adj y := by
    ext u; simp only [mem_filter,B,tag_zero,mem_outN]
    exact ⟨And.right,fun h => ⟨by rintro rfl; exact loops _ h,h⟩⟩
  have inc : (univ.erase y).filter (fun u => tag adj y split u = 3) = inN adj y := by
    ext u; simp only [mem_filter,B,tag_three digon,mem_inN]
    exact ⟨And.right,fun h => ⟨by rintro rfl; exact loops _ h,h⟩⟩
  have nb : neutral adj y ⊆ univ.erase y :=
    (sdiff_subset : neutral adj y ⊆ available adj y).trans sdiff_subset
  have mr : mark adj y split ⊆ neutral adj y := filter_subset _ _
  have ret : (univ.erase y).filter (fun u => tag adj y split u = 1) = mark adj y split := by
    ext u; simp only [mem_filter,tag_one]
    exact ⟨And.right,fun h => ⟨nb (mr h),h⟩⟩
  have nr : (univ.erase y).filter (fun u => tag adj y split u = 2) = neutral adj y \ mark adj y split := by
    ext u
    exact ⟨fun h => (tag_two y u split ((B u).mp (mem_filter.mp h).1)).mp (mem_filter.mp h).2,
      fun h => by
        have member := nb (mem_sdiff.mp h).1
        exact mem_filter.mpr ⟨member,(tag_two y u split ((B u).mp member)).mpr h⟩⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [out]; rfl
  · rw [ret]; rfl
  · rw [nr,card_sdiff_of_subset mr]; rfl
  · rw [inc]; rfl

end CH.CompromiseGeneric.MaxRoot
