import checkpoints.direct_capstone.DirectCH.ContactAssign

/-! # The contact hypotheses descend to a single assigned class -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open SeymourCuts
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S R : Finset V} {c : V → Label d} {m : ℝ}
    {x y : V} {b a : Label d} {s l : ℕ}

open scoped Classical

/-- Include the active vertices and all other vertices which have
been assigned a label at this level. -/
def part (D : V → V → Prop) [DecidableRel D] (R S : Finset V)
    (f : V → Label d) (a : Label d) :=
  R.filter fun x => Eligible D R S x ∧ f x = a

variable {f : V → Label d}

omit [DecidableEq V] in
lemma mem_part :
    x ∈ part D R S f a ↔ x ∈ R ∧ Eligible D R S x ∧ f x = a := mem_filter

private lemma local_balance (L : Level D w S c m) (A : Assigned D S c x a)
    (keep : x ∈ S → c x = a)
    (old : (∑ i ∈ children D S x, w i) = ∑ i ∈ missing D S x, w i) :
    (∑ i ∈ children D (cell S c a) x, w i) = ∑ i ∈ missing D (cell S c a) x, w i := by
  have splitO : (∑ i ∈ children D S x, w i) =
      (∑ i ∈ children D (cell S c a) x, w i) + d * m := by
    rw [← L.offset_mass a 1 d (by omega)]
    simp only [children, cell, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    by_cases eq : c i = a
    · simp [eq, offset_zero.mpr (rfl : a = a)]
    have h := (A i hi eq).1
    rw [offset_step a, offset_zero.mpr (rfl : a = a)] at h
    simp only [eq, ↓reduceIte, zero_add]
    exact if_congr (by rw [h]; omega) rfl rfl
  have splitN : (∑ i ∈ missing D S x, w i) =
      (∑ i ∈ missing D (cell S c a) x, w i) + d * m := by
    rw [← L.offset_mass a (d + 1) d (by omega)]
    simp only [missing, cell, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    by_cases eq : c i = a
    · simp [eq, offset_zero.mpr (rfl : a = a)]
    obtain ⟨g, h⟩ := A i hi eq
    rw [offset_step a, offset_zero.mpr (rfl : a = a)] at h g
    have ne : i ≠ x := fun e => eq (e.symm ▸ keep (e ▸ hi))
    have nz : offset a (c i) ≠ 0 := mt offset_zero.mp eq
    simp only [eq, ↓reduceIte, zero_add]
    exact if_congr (by
      rw [h, g]
      constructor
      · rintro ⟨_, no, rev⟩
        omega
      intro h
      exact ⟨ne, by omega, by omega⟩) rfl rfl
  exact add_right_cancel (splitO.symm.trans (old.trans splitN))

theorem Routes.zone (F : Routes D R S c f) (hf : IsQFree D 3) (Z : Zone D w R S)
    (L : Level D w S c m) (a : Label d) : Zone D w (part D R S f a) (cell S c a) := by
  have keep {x : V} (hx : x ∈ part D R S f a) (hs : x ∈ S) : c x = a :=
    (F.keep _ hs).symm.trans (mem_part.mp hx).2.2
  have off {x : V} (hx : x ∈ part D R S f a) (ho : x ∉ cell S c a) : x ∉ S :=
    fun hs => ho (mem_filter.mpr ⟨hs, keep hx hs⟩)
  have law {x} (hx : x ∈ part D R S f a) : Assigned D S c x a :=
    (mem_part.mp hx).2.2 ▸ F.law x (mem_part.mp hx).2.1
  refine ⟨?_, fun _ h => L.pos _ (mem_filter.mp h).1,
    fun _ hx ho => Z.zero _ (mem_part.mp hx).1 (off hx ho),
    fun x hx => local_balance L (law hx) (keep hx) (Z.balance x (mem_part.mp hx).1), ?_, ?_⟩
  · intro i hi
    obtain ⟨is, e⟩ := mem_filter.mp hi
    exact mem_part.mpr ⟨Z.sub is, Or.inl is, (F.keep i is).trans e⟩
  · intro x hx i hi
    obtain ⟨il, h⟩ := mem_missing.mp hi
    obtain ⟨is, eq⟩ := mem_filter.mp il
    obtain ⟨j, hj, ji⟩ := Z.reach x (mem_part.mp hx).1 i (mem_missing.mpr ⟨is, h⟩)
    obtain ⟨js, xj⟩ := mem_children.mp hj
    refine ⟨j, mem_children.mpr ⟨mem_filter.mpr ⟨js, ?_⟩, xj⟩, ji⟩
    by_contra ne
    have back := (L.join j js i is (ne ∘ (·.trans eq))).mp ji
    rw [eq] at back
    exact asym (Interval.free d) back ((law hx j js ne).1.mp xj)
  intro y hy yo out i hi x ix xy
  obtain ⟨is, ci⟩ := mem_filter.mp hi
  obtain ⟨j, hj⟩ := out
  obtain ⟨jl, yj⟩ := mem_children.mp hj
  obtain ⟨js, cj⟩ := mem_filter.mp jl
  have full : (children D S y).Nonempty := ⟨j, mem_children.mpr ⟨js, yj⟩⟩
  have yr := (mem_part.mp hy).1
  have xr := Z.inside y yr (off hy yo) full i is x ix xy
  have good : Eligible D R S x := or_iff_not_imp_left.mpr
    (Z.intermediary hf yr (off hy yo) full is ix xy)
  refine mem_part.mpr ⟨xr, good, ?_⟩
  by_contra ne
  have fwd := (F.law x good i is (ci.trans_ne (Ne.symm ne))).2.mp ix
  rw [ci] at fwd
  exact isQFree_no_tri le_rfl hf xy yj (F.receive good js (cj.symm ▸ fwd))

end
end LeanCH.DirectCapstone.Contact
