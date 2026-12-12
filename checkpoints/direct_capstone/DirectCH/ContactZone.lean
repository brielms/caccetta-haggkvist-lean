import checkpoints.direct_capstone.DirectCH.ContactShape
import checkpoints.direct_capstone.DirectCH.ContactBands

/-! # Localizing the coupled laws inside an interval hierarchy

The local domain R contains its active part S. Only a two-step path
from S into a vertex with an active exit is required to stay in R.
The prices remain global throughout.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open SeymourCuts UnitLoads.Pressure
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S R : Finset V} {c : V → Label d} {m : ℝ} {x y : V}

structure Zone (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (R S : Finset V) : Prop where
  sub : S ⊆ R
  pos : ∀ i ∈ S, 0 < w i
  zero : ∀ i ∈ R, i ∉ S → w i = 0
  balance : ∀ x ∈ R, (∑ i ∈ children D S x, w i) = ∑ i ∈ missing D S x, w i
  reach : ∀ x ∈ R, ∀ i ∈ missing D S x, ∃ j ∈ children D S x, D j i
  inside : ∀ y ∈ R, y ∉ S → (children D S y).Nonempty →
    ∀ i ∈ S, ∀ x, D i x → D x y → x ∈ R

structure Ordinary (D : V → V → Prop) [DecidableRel D] (R S : Finset V) (x : V) : Prop where
  here : x ∈ R
  off : x ∉ S
  out : (children D S x).Nonempty
  inc : (parents D S x).Nonempty

/-- A recursive quotient by equal-mass tight intervals, with
singletons as leaves. -/
inductive Tree (D : V → V → Prop) (w : V → ℝ) : Finset V → Prop
  | one (i : V) : Tree D w {i}
  | node {d : ℕ} {S : Finset V} {c : V → Label d} {m : ℝ}
      (level : Level D w S c m) (next : ∀ b, Tree D w (cell S c b)) : Tree D w S

namespace Zone
variable (Z : Zone D w R S)
include Z

/-- With no exits to the active set, every active vertex is a parent. -/
lemma all_parents (hx : x ∈ R) (off : x ∉ S) (no : ¬(children D S x).Nonempty)
    (i) (hi : i ∈ S) : D i x := by
  by_contra ix
  obtain ⟨j, hj, _⟩ := Z.reach x hx i
    (mem_missing.mpr ⟨hi, fun e => off (e ▸ hi), ix,
      fun xi => no ⟨i, mem_children.mpr ⟨hi, xi⟩⟩⟩)
  exact no ⟨j, hj⟩

lemma intermediary (hf : IsQFree D 3)
    (hy : y ∈ R) (off : y ∉ S) (out : (children D S y).Nonempty)
    {i} (hi : i ∈ S) (ix : D i x) (xy : D x y) (outside : x ∉ S) :
    Ordinary D R S x := by
  have hx := Z.inside y hy off out i hi x ix xy
  refine ⟨hx, outside, ?_, i, mem_parents.mpr ⟨hi, ix⟩⟩
  by_contra no
  obtain ⟨k, hk⟩ := out
  obtain ⟨ks, yk⟩ := mem_children.mp hk
  exact isQFree_no_tri le_rfl hf xy yk (Z.all_parents hx outside no _ ks)

lemma profiles (L : Level D w S c m) (hf : IsQFree D 3) :
    ∃ (a : V → Label d) (l : V → ℕ), ∀ x, Ordinary D R S x → Profile D S c x (a x) (l x) := by
  classical
  have each (x) : ∃ b s, Ordinary D R S x → Profile D S c x b s := by
    by_cases h : Ordinary D R S x
    · obtain ⟨a, n, A⟩ := L.shape hf h.off h.out h.inc (Z.balance _ h.here) (Z.reach _ h.here)
      exact ⟨a, n, fun _ => A⟩
    exact ⟨0, 0, fun g => (h g).elim⟩
  choose a l h using each
  exact ⟨a, l, h⟩

lemma singleton (h : S = {y}) (hx : x ∈ R) (off : x ∉ S) :
    (parents D S x).Nonempty := by
  subst S
  by_cases edge : D x y
  · have eq := Z.balance x hx
    simp [children, missing, sum_filter, edge] at eq
    exact ((Z.pos y (mem_singleton_self _)).ne' eq).elim
  refine ⟨y, mem_parents.mpr ⟨mem_singleton_self _, Z.all_parents hx off ?_ y (mem_singleton_self _)⟩⟩
  simp [children, edge]

end Zone

variable [Fintype V]

private lemma restrict_weight (nn : ∀ x, 0 ≤ w x) (A : Finset V) :
    ∑ i ∈ active w ∩ A, w i = ∑ i ∈ A, w i := by
  exact sum_subset inter_subset_right fun i hi miss =>
    le_antisymm (le_of_not_gt fun h => miss (mem_inter.mpr ⟨mem_active.mpr h, hi⟩)) (nn _)

theorem root (C : Coupled D p w) : Zone D w univ (active w) := by
  have balance (x) : (∑ i ∈ children D (active w) x, w i) = ∑ i ∈ missing D (active w) x, w i := by
    rw [show children D (active w) x = active w ∩ outN D x by ext; simp [mem_outN],
      show missing D (active w) x = active w ∩ holes D x by ext; simp [holes, and_comm],
      restrict_weight C.nn, restrict_weight C.nn, C.right]
  refine ⟨subset_univ _, fun _ h => mem_active.mp h, fun i _ h =>
    le_antisymm (le_of_not_gt (mt mem_active.mpr h)) (C.nn i), fun x _ => balance x,
    ?_, fun _ _ _ _ _ _ _ _ _ => mem_univ _⟩
  intro x _ i hi
  let J := children D (active w) x
  let F := freshParents (revAdj D) J
  have le := C.expand x J (fun _ t => mem_inN.mpr (mem_children.mp t).2)
  change (∑ j ∈ children D (active w) x, w j) ≤ ∑ j ∈ F, w j at le
  rw [← restrict_weight C.nn F, balance] at le
  have sub : active w ∩ F ⊆ missing D (active w) x := by
    intro k hk
    obtain ⟨ka, kf⟩ := mem_inter.mp hk
    obtain ⟨no, j, hj, jk⟩ := mem_freshParents.mp kf
    have xj := (mem_children.mp hj).2
    change D j k at jk
    exact mem_missing.mpr ⟨ka, fun e => asym C.free xj (e ▸ jk),
      isQFree_no_tri le_rfl C.free xj jk, fun xk => no (mem_children.mpr ⟨ka, xk⟩)⟩
  by_contra bad
  have miss : i ∉ active w ∩ F := by
    intro g
    obtain ⟨_, j, hj, ji⟩ := mem_freshParents.mp (mem_inter.mp g).2
    exact bad ⟨j, hj, ji⟩
  have h := sum_le_sum_of_subset_of_nonneg (insert_subset hi sub) (f := w)
    (fun i _ _ => C.nn i)
  rw [sum_insert miss] at h
  exact (mem_active.mp (mem_missing.mp hi).1).not_ge (by linarith only [le, h])

end
end LeanCH.DirectCapstone.Contact
