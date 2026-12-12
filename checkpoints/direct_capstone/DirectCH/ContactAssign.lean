import checkpoints.direct_capstone.DirectCH.ContactRepair

/-! # Assigning all vertices with both kinds of active contact

With every interior gap eliminated, the span has length d or d - 1.
In the latter case even the first occupied cell is full, and the
assigned label is the preceding label.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open SeymourCuts
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S R : Finset V} {c : V → Label d} {m : ℝ}
    {x y : V} {b a : Label d} {s l : ℕ}

def Assigned (D : V → V → Prop) (S : Finset V) (c : V → Label d)
    (x : V) (a : Label d) : Prop :=
  ∀ i ∈ S, c i ≠ a → (D x i ↔ step a (c i)) ∧ (D i x ↔ step (c i) a)

def Eligible (D : V → V → Prop) [DecidableRel D] (R S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ Ordinary D R S x

structure Routes (D : V → V → Prop) [DecidableRel D] (R S : Finset V)
    (c f : V → Label d) : Prop where
  keep : ∀ i ∈ S, f i = c i
  law : ∀ x, Eligible D R S x → Assigned D S c x (f x)

private lemma profile_label (L : Level D w S c m) (Z : Zone D w R S)
    (hf : IsQFree D 3) (hx : Ordinary D R S x) (A : Profile D S c x a l)
    (empty : interior D S c x a l = ∅) : ∃ b, Assigned D S c x b := by
  obtain ⟨len, out, full⟩ := no_gaps L A hx.off (Z.balance _ hx.here) empty
  rcases len with rfl | last
  · refine ⟨a, fun i hi ne => ?_⟩
    have nz : offset a (c i) ≠ 0 := mt offset_zero.mp ne
    rw [offset_step a, offset_step a, offset_zero.mpr (rfl : a = a)]
    refine ⟨⟨fun xi => ?_, fun h => out _ hi (by omega) (by omega)⟩,
      fun ix => ?_, fun h => (mem_parents.mp (A.full _ hi (by omega))).2⟩
    · have span := A.span i (mem_children.mpr ⟨hi, xi⟩)
      omega
    have cover := (A.cover i (mem_parents.mpr ⟨hi, ix⟩)).resolve_left ne
    omega
  let b := a + (⟨3 * d, by omega⟩ : Label d)
  have lastb : offset a b = 3 * d := by rw [offset, show b = _ from rfl, add_sub_cancel_left]
  refine ⟨b, fun i hi ne => ?_⟩
  have ub : offset a (c i) < 3 * d := by
    have diff : offset a (c i) ≠ offset a b :=
      fun e => ne (sub_left_inj.mp (Fin.ext e : c i - a = b - a))
    have := offset_lt a (c i)
    omega
  rw [offset_step a, offset_step a, lastb]
  have first (h : c i = a) : D x i := full last i (mem_filter.mpr ⟨hi, h⟩)
  refine ⟨⟨fun xi => ?_, fun h => ?_⟩, fun ix => ?_,
    fun h => (mem_parents.mp (A.full _ hi (by omega))).2⟩
  · have span := A.span i (mem_children.mpr ⟨hi, xi⟩)
    omega
  · by_cases eq : c i = a
    · exact first eq
    have nz : offset a (c i) ≠ 0 := mt offset_zero.mp eq
    exact out _ hi (by omega) (by omega)
  have cover := (A.cover i (mem_parents.mpr ⟨hi, ix⟩)).resolve_left
    (fun e => asym hf ix (first e))
  omega

theorem routes [Fintype V] (C : Coupled D p w) (Z : Zone D w R S)
    (L : Level D w S c m) : ∃ f, Routes D R S c f := by
  classical
  obtain ⟨a, l, sh⟩ := Z.profiles L C.free
  have each (x) : ∃ b, (x ∈ S → b = c x) ∧
      (Eligible D R S x → Assigned D S c x b) := by
    by_cases active : x ∈ S
    · exact ⟨c x, fun _ => rfl, fun _ i hi ne =>
        ⟨L.join x active i hi ne.symm, L.join i hi x active ne⟩⟩
    by_cases ordinary : Ordinary D R S x
    · obtain ⟨b, h⟩ := profile_label L Z C.free ordinary (sh _ ordinary)
        (clear C Z L sh _ ordinary)
      exact ⟨b, fun g => (active g).elim, fun _ => h⟩
    exact ⟨c x, fun _ => rfl, fun h => (ordinary (h.resolve_left active)).elim⟩
  choose f keep law using each
  exact ⟨f, keep, law⟩

variable {f : V → Label d} (F : Routes D R S c f)
include F

omit [DecidableEq V] in
lemma Routes.send (hx : Eligible D R S x) {i} (hi : i ∈ S) (edge : step (f x) (c i)) :
    D x i := ((F.law x hx i hi (distinct (Interval.free d) edge).symm).1).mpr edge

omit [DecidableEq V] in
lemma Routes.receive (hx : Eligible D R S x) {i} (hi : i ∈ S) (edge : step (c i) (f x)) :
    D i x := ((F.law x hx i hi (distinct (Interval.free d) edge)).2).mpr edge

end
end LeanCH.DirectCapstone.Contact
