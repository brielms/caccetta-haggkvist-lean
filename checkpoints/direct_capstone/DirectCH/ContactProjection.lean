import checkpoints.direct_capstone.DirectCH.Contact

/-! # Projection of a completed contact assignment

Crossing arcs must go forward at most d positions. A missing forward arc
would require a two-step return, which the same projection rules out.
Each fiber is therefore a module, and primeness makes all fibers singletons.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact

open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

namespace Level

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {S : Finset V} {d : ℕ} {c : V → Label d} {m : ℝ} {w p : V → ℝ}
  (L : Level D w S c m)
include L

omit [DecidableRel D] in
/-- An arc between far classes would close a triangle through an active
intermediate class. A backward arc is excluded by an internal parent at
the source, or by asymmetry when that source is active. -/
theorem project_arc (hf : IsQFree D 3)
    (f : V → Label d) (keep : ∀ i ∈ S, f i = c i)
    (out : ∀ x, ∀ i ∈ S, step (f x) (c i) → D x i)
    (inc : ∀ x, ∀ i ∈ S, step (c i) (f x) → D i x)
    (own : ∀ x, x ∉ S → ∃ i ∈ S, c i = f x ∧ D i x)
    {x y : V} (xy : D x y) (ne : f x ≠ f y) : step (f x) (f y) := by
  have back : ¬step (f y) (f x) := by
    intro yx
    by_cases hx : x ∈ S
    · rw [keep x hx] at yx
      exact asym hf xy (out y x hx yx)
    obtain ⟨i, hi, eq, e⟩ := own x hx
    exact isQFree_no_tri le_rfl hf xy (out y i hi (by rw [eq]; exact yx)) e
  by_contra no
  have far : Far (f x) (f y) := ⟨ne, no, back⟩
  obtain ⟨i, hi, eq⟩ := L.nonempty (start (f x))
  have yi := out y i hi (by rw [eq]; exact far.to_start)
  have ix := inc x i hi (by rw [eq]; exact start_step L.hd _)
  exact isQFree_no_tri le_rfl hf xy yi ix

end Level

variable {V : Type*} {D : V → V → Prop} {d : ℕ} {f : V → Label d}

structure Projected (D : V → V → Prop) (f : V → Label d) : Prop where
  hd : 0 < d
  onto : Function.Surjective f
  send : ∀ ⦃x y⦄, D x y → f x ≠ f y → step (f x) (f y)

namespace Projected
variable (P : Projected D f)
include P

/-- At saturation every crossing join is complete. Otherwise an
omitted arc would require a two-step return. -/
theorem join (paths : ∀ i j, i ≠ j → ¬D i j → ¬D j i → ∃ k, D i k ∧ D k j)
    (x y : V) (ne : f x ≠ f y) : D x y ↔ step (f x) (f y) := by
  refine ⟨fun e => P.send e ne, fun e => ?_⟩
  have diff := distinct (free d) e
  have ne : x ≠ y := fun h => diff (congrArg f h)
  have back : ¬D y x := fun h => asym (free d) e (P.send h diff.symm)
  by_contra no
  obtain ⟨z, yz, zx⟩ := paths y x ne.symm back no
  by_cases a : f y = f z
  · have h := P.send zx (a ▸ diff.symm)
    exact asym (free d) e (a.symm ▸ h)
  by_cases b : f z = f x
  · have h := P.send yz a
    exact asym (free d) e (b ▸ h)
  exact isQFree_no_tri le_rfl (free d) e (P.send yz a) (P.send zx b)

variable [Fintype V]

/-- A prime saturated graph admitting the projection is itself a
tight interval. -/
theorem tight (hf : IsQFree D 3) (prime : Prime D)
    (paths : ∀ i j, i ≠ j → ¬D i j → ¬D j i → ∃ k, D i k ∧ D k j) :
    TightInterval D := by
  classical
  have join := P.join paths
  have onto := P.onto
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    let U := univ.filter fun z => f z = f x
    have mem (z : V) : z ∈ U ↔ f z = f x := by simp [U]
    have hx : x ∈ U := (mem x).mpr rfl
    have hy : y ∈ U := (mem y).mpr eq.symm
    have two : 2 ≤ U.card := one_lt_card.mpr ⟨x, hx, y, hy, ne⟩
    have small : U.card < Fintype.card V := by
      obtain ⟨a, ha⟩ := onto (start (f x))
      have diff := distinct (free d) (start_step P.hd (f x))
      have off : a ∉ U := fun h => diff (ha.symm.trans ((mem a).mp h))
      rw [← card_univ]
      exact card_lt_card ⟨subset_univ U, fun h => off (h (mem_univ _))⟩
    refine prime U two small x hx ?_ ?_
    · intro i hi j hj
      have fi := (mem i).mp hi
      have fj : f j ≠ f x := fun e => hj ((mem j).mpr e)
      rw [join i j (by rw [fi]; exact fj.symm), join x j fj.symm, fi]
    intro i hi j hj
    have fi : f i ≠ f x := fun e => hi ((mem i).mpr e)
    have fj := (mem j).mp hj
    rw [join i j (by rw [fj]; exact fi), join i x fi, fj]
  refine ⟨d, P.hd, Equiv.ofBijective f ⟨inj, onto⟩, fun x y => ?_⟩
  change D x y ↔ step (f x) (f y)
  by_cases e : x = y
  · subst y
    exact iff_of_false (no_self hf x) (no_self (free d) _)
  exact join x y (fun eq => e (inj eq))

end Projected
end
end LeanCH.DirectCapstone.Contact
