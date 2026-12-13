import checkpoints.direct_capstone.DirectCH.ForkFourth

/-! # Using the two directions of an order to reserve common targets -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

variable {r : ℕ}

/-- Sum an increasing and a decreasing ordering. Each ordered gap gets
one reserved slot between them, beyond the surplus of its first vertex. -/
def reserve (D : V → V → Prop) [DecidableRel D] (r : ℕ) :=
  ∑ x, ∑ y ∈ holes D x,
    (min ((core D x y).card) ((outN D x).card - r) +
      min ((core D x y).card) ((outN D x).card - r + 1))

private lemma cycle (a b c : ℕ) :
    (if a < b then 1 else 0) + (if b < c then 1 else 0) +
      (if c < a then 1 else 0) ≤ 2 := by
  split_ifs <;> omega

theorem orders (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) :
    2 * triples D + 3 * reserve D r ≤ 2 * rich D 1 + 6 * forks D := by
  let f (x : V) := (Fintype.equivFin V x).val
  let u (x y : V) := (outN D x).card - r + if f x < f y then 1 else 0
  let v (x y : V) := (outN D x).card - r + if f y < f x then 1 else 0
  have bound (w : V → V → ℕ)
      (cap : ∀ x y z, w x y + w y z + w z x + 3 * r ≤
        (outN D x).card + (outN D y).card + (outN D z).card + 2) :
      triples D ≤ rich D 1 + 3 * remaining D w := by
    apply needed (choice_one hf)
    intro x y z _ low
    have := cap x y z
    omega
  have lo := bound u (by
    intro x y z
    have a := deg x
    have b := deg y
    have c := deg z
    have l := cycle (f x) (f y) (f z)
    unfold u
    omega)
  have hi := bound v (by
    intro x y z
    have a := deg x
    have b := deg y
    have c := deg z
    have l := cycle (f z) (f y) (f x)
    unfold v
    omega)
  have eq : remaining D u + remaining D v + reserve D r = 2 * forks D := by
    simp only [remaining, reserve, forks, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
    have ne : f y ≠ f x :=
      fun h => (mem_filter.mp hy).2.1 ((Fintype.equivFin V).injective (Fin.ext h))
    unfold u v
    split_ifs <;> omega
  omega

def shared (D : V → V → Prop) [DecidableRel D] :=
  ∑ x, ((holes D x).filter fun y => 0 < (core D x y).card).card

theorem regular_rich [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, (outN D i).card = r) (size : Fintype.card V ≤ 3 * r) :
    2 * (Fintype.card V * (3 * r - Fintype.card V + 1) * (3 * r - Fintype.card V + 2)) +
      3 * shared D ≤ 2 * rich D 1 := by
  have eq : reserve D r = shared D := by
    unfold reserve shared
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [deg x]
    split <;> omega
  have bound := orders hf (fun i => (deg i).ge) size
  rw [regular hf hr deg size, eq] at bound
  omega

/-- With acyclic common nonneighborhoods, an unassigned triple needs
at least two extensions to independent sets of four. -/
theorem regular_twice [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, (outN D i).card = r) (size : Fintype.card V ≤ 3 * r)
    (sink : ∀ x, ∀ y ∈ holes D x, RankOrder.Peel D (pool D x y) (fun _ => 0)) :
    Fintype.card V * (3 * r - Fintype.card V + 1) * (3 * r - Fintype.card V + 2) ≤
      rich D 2 := by
  have b := basic (choice_zero sink) (k := 2) (r := r) (fun i => (deg i).ge)
    (fun a h => by omega)
  rw [regular hf hr deg size] at b
  omega

end
end LeanCH.DirectCapstone.Forks
