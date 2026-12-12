import checkpoints.direct_capstone.DirectCH.TiedNeighborhoods
import checkpoints.direct_capstone.DirectCH.NonedgeCirculant

/-! # Descent along a tight interval quotient

All crossing arcs project to the next d classes of a cyclic ordering of
3d + 1 classes. A Seymour witness in each class shows that its outgoing
window has at least the size of the next window. At a minimum the sizes
of all three windows agree. This leaves the near-regular bounds on a
strictly smaller induced subgraph.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.TiedNeighborhoods

open Finset SeymourDeletion
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {d r : ℕ}
  {D : V → V → Prop} [DecidableRel D]

namespace Partition

local notation "I" => Fin (3 * d + 1)

def nextClass (h : I) : I := h + ⟨d, by omega⟩

private lemma arc (h j : I) :
    intervalCirculant (3 * d + 1) d h j ↔ 1 ≤ (j - h).val ∧ (j - h).val ≤ d := by
  rw [Fin.val_sub, show 3 * d + 1 - h.val + j.val = j.val + (3 * d + 1) - h.val by omega]
  rfl

private lemma step (h j : I) :
    (j - nextClass h).val =
      if (j - h).val < d then (j - h).val + 2 * d + 1 else (j - h).val - d := by
  rw [nextClass, sub_add_eq_sub_sub, Fin.val_sub]
  dsimp only
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

lemma reverse_arc (h j : I) :
    intervalCirculant (3 * d + 1) d j h ↔
      intervalCirculant (3 * d + 1) d (nextClass (nextClass h)) j := by
  rw [arc, arc, step, step, ← neg_sub j h, ← zero_sub, Fin.val_sub, Fin.val_zero, Nat.add_zero]
  by_cases eq : (j - h).val = 0
  · rw [eq, Nat.sub_zero, Nat.mod_self]
    split_ifs <;> omega
  rw [Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

def window (c : V → I) (h : I) : Finset V :=
  univ.filter fun x => intervalCirculant (3 * d + 1) d h (c x)

omit [DecidableEq V] in
lemma windows (c : V → I) (h : I) :
    Fintype.card {x : V // c x = h} + (window c h).card + (window c (nextClass h)).card +
      (window c (nextClass (nextClass h))).card = Fintype.card V := by
  have first : Fintype.card {x : V // c x = h} = (univ.filter fun x => c x = h).card := by
    have h := sum_subtype (p := fun x => c x = h)
      (F := inferInstanceAs (Fintype {x : V // c x = h})) (univ.filter fun x => c x = h)
      (fun x => by simp) (fun _ => (1 : ℕ))
    simpa using h.symm
  rw [first]
  simp only [window, card_filter, ← sum_add_distrib]
  rw [show Fintype.card V = ∑ _x : V, (1 : ℕ) by simp]
  refine sum_congr rfl fun x _ => ?_
  simp only [arc, step, ← sub_eq_zero (a := c x) (b := h)]
  have eq : c x - h = 0 ↔ (c x - h).val = 0 := by rw [Fin.ext_iff]; rfl
  simp only [eq]
  split_ifs <;> omega

omit [DecidableEq V] in
private lemma count (c : V → I) (h k : I)
    (P : V → Prop) [DecidablePred P]
    (dest : ∀ x, P x → c x = h ∨ intervalCirculant (3 * d + 1) d k (c x)) :
    (univ.filter P).card ≤
      (univ.filter fun x : {x : V // c x = h} => P x).card + (window c k).card := by
  have eq : (univ.filter fun x : {x : V // c x = h} => P x).card =
      ∑ x ∈ univ.filter (fun x => c x = h), if P x then 1 else 0 := by
    rw [sum_subtype (p := fun x => c x = h) _ (fun x => by simp), card_filter]
  rw [eq, window, card_filter, card_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases e : P x
  · rcases dest x e with a | a <;> simp [e, a]
  simp [e]

end Partition

open Partition in
/-- A counterexample which projects onto a nontrivial tight interval
has a smaller counterexample in a single class. -/
theorem partition_descent (free : IsQFree D 3)
    (ho : ∀ i, r ≤ (outN D i).card) (hi : ∀ i, r ≤ (inN D i).card + 1)
    (hn : Fintype.card V ≤ 3 * r) (hd : 0 < d)
    (c : V → Fin (3 * d + 1)) (onto : Function.Surjective c)
    (proj : ∀ i j, D i j → c i = c j ∨ intervalCirculant (3 * d + 1) d (c i) (c j)) :
    ∃ (h : Fin (3 * d + 1)) (s : ℕ),
      let T := {x : V // c x = h}
      let E := fun a b : T => D a b
      Nonempty T ∧ Fintype.card T < Fintype.card V ∧ 0 < s ∧ Fintype.card T ≤ 3 * s ∧
        (∀ i, s ≤ (outN E i).card) ∧ (∀ i, s ≤ (inN E i).card + 1) ∧
        ∀ i : T, (outN E i).card = s → (inN E i).card + 1 = s →
          (outN D i.val).card = r ∧ (inN D i.val).card + 1 = r := by
  let I := Fin (3 * d + 1)
  let T := fun h : I => {x : V // c x = h}
  let E := fun (h : I) (a b : T h) => D a b
  let L (h : I) := (window c h).card
  have nonempty (h : I) : Nonempty (T h) := ⟨⟨_, (onto h).choose_spec⟩⟩
  have fullOut (h : I) (i : T h) : (outN D i.val).card ≤ (outN (E h) i).card + L h := by
    apply count c h h (D i)
    intro x e
    have f := proj i x e
    rw [i.property] at f
    exact f.imp_left Eq.symm
  have fullIn (h : I) (i : T h) :
      (inN D i.val).card + 1 ≤ (inN (E h) i).card + L (nextClass (nextClass h)) + 1 := by
    apply Nat.add_le_add_right
    apply count c h _ (fun x => D x i)
    intro x e
    have f := proj x i e
    rw [i.property, reverse_arc h (c x)] at f
    exact f
  have lowerOut (h : I) (i : T h) := (ho i).trans (fullOut h i)
  have lowerIn (h : I) (i : T h) := (hi i).trans (fullIn h i)
  have dec (h : I) : L (nextClass h) ≤ L h := by
    let _ := nonempty h
    obtain ⟨i, good⟩ := weighted_witness (E h)
      (isQFree_subtype free (fun x => c x = h)) (fun _ => 1) (fun _ => zero_lt_one)
    simp only [mul_one, score_row_sum, sub_nonpos] at good
    have size : 1 + 2 * (outN (E h) i).card + (inN (E h) i).card ≤ Fintype.card (T h) := by
      exact_mod_cast good
    have sum : Fintype.card (T h) + L h + L (nextClass h) +
        L (nextClass (nextClass h)) = Fintype.card V := windows c h
    have a := lowerOut h i
    have b := lowerIn h i
    omega
  obtain ⟨h, _, small⟩ := exists_min_image univ L univ_nonempty
  have a := small (nextClass h) (mem_univ _)
  have b := small (nextClass (nextClass h)) (mem_univ _)
  have d1 := dec h
  have d2 := dec (nextClass h)
  have eq : Fintype.card (T h) + L h + L (nextClass h) +
      L (nextClass (nextClass h)) = Fintype.card V := windows c h
  have pos : 0 < Fintype.card (T h) := Fintype.card_pos_iff.mpr (nonempty h)
  have lt : Fintype.card (T h) < Fintype.card V := by
    have ne : (window c h).Nonempty := by
      obtain ⟨x, hx⟩ := onto (h + ⟨1, by omega⟩)
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [hx, Partition.arc, add_sub_cancel_left]
      exact ⟨le_rfl, hd⟩
    have : 0 < L h := card_pos.mpr ne
    omega
  refine ⟨h, r - L h, nonempty h, lt, by omega, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (T h) ≤ 3 * (r - L h)
    omega
  · intro i
    exact Nat.sub_le_iff_le_add.mpr (lowerOut h i)
  · intro i
    have ineq := lowerIn h i
    change r - L h ≤ (inN (E h) i).card + 1
    omega
  intro i out inc
  change (outN (E h) i).card = r - L h at out
  change (inN (E h) i).card + 1 = r - L h at inc
  have lower := ho i
  have upper := hi i
  have o := fullOut h i
  have u := fullIn h i
  omega

end
end LeanCH.DirectCapstone.TiedNeighborhoods
