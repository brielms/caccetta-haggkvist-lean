import checkpoints.direct_capstone.DirectCH.ContactClassification

/-! # A least exceptional graph has two strictly positive laws

If any reverse law vanished anywhere, its smaller positive support
would have an interval tree. Lifting that tree gives a contradiction.
We also record the version with a weak inequality and no primeness
or saturation, for use on induced subgraphs.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

theorem projection_of_weak (many : 2 ≤ Fintype.card V)
    (hf : IsQFree D 3) (strong : StronglyConnected D) (pos : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1)
    (base : ∀ i, (∑ j ∈ holes D i, p j) ≤ ∑ j ∈ inN D i, p j)
    (cl : Classified.{u} (Fintype.card V)) :
    ∃ d, ∃ f : V → Label d, Projected D f := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) many)
  obtain ⟨w, C⟩ := weak_coupled hf pos total base
  exact (tree_of_smaller C (cl.mono (card_le_univ _))).projection C many strong (root C)

/-- Only smaller orders enter this contradiction. -/
theorem full_support (P : PrimeTie D p) (C : Coupled D p w)
    (smaller : ∀ k < Fintype.card V, Classified.{u} k)
    (bad : ¬TightInterval D) (i) : 0 < w i := by
  by_contra zero
  have lt : (active w).card < Fintype.card V := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _, fun h => zero (mem_active.mp (h (mem_univ _)))⟩
  exact bad (tight_of_reverse_tree P C (tree_of_smaller C (smaller _ lt)))

omit [DecidableRel D] [DecidableEq V] in
lemma reverse_prime (prime : Prime D) : Prime (revAdj D) := by
  intro T many lt i hi out inc
  exact prime T many lt i hi (fun _ hj _ hk => inc _ hk _ hj) (fun _ hj _ hk => out _ hk _ hj)

theorem opposite (P : PrimeTie D p) (C : Coupled D p w) (pos : ∀ i, 0 < w i) :
    PrimeTie (revAdj D) w := by
  refine prime_tie_of_positive P.many (isQFree_revAdj P.free) (reverse_prime P.prime)
    pos C.unit C.expand fun i => ?_
  change w i + (∑ j ∈ inN D i, w j) + 2 * (∑ j ∈ outN D i, w j) = 1
  linarith only [mass P.free w i, C.right i, C.unit]

structure Primitive (D : V → V → Prop) [DecidableRel D] (p w : V → ℝ) : Prop where
  left : PrimeTie D p
  right : PrimeTie (revAdj D) w
  pair : Coupled D p w
  smaller : ∀ k < Fintype.card V, Classified.{u} k
  bad : ¬TightInterval D

def PrimitiveGap : Prop :=
  ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (D : V → V → Prop)
    (_ : DecidableRel D) (p w : V → ℝ), Primitive D p w

theorem primitive_of_exceptional (E : Exceptional.{u}) : PrimitiveGap.{u} := by
  classical
  let fails (k : ℕ) := ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (D : V → V → Prop)
    (_ : DecidableRel D) (p : V → ℝ), Fintype.card V = k ∧ PrimeTie D p ∧ ¬TightInterval D
  have ex : ∃ k, fails k := by
    obtain ⟨W, fw, de, H, dh, z, T, bad⟩ := E
    exact ⟨_, W, fw, de, H, dh, z, rfl, T, bad⟩
  obtain ⟨W, fw, de, H, dh, z, size, T, bad⟩ := Nat.find_spec ex
  have smaller : ∀ k < Fintype.card W, Classified.{u} k := by
    intro k lt U fu du G dg y le P
    by_contra no
    exact Nat.find_min ex ((le.trans_lt lt).trans_eq size) ⟨U, fu, du, G, dg, y, rfl, P, no⟩
  let _ : Nonempty W := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) T.many)
  obtain ⟨q, C⟩ := coupled T.free T.pos T.total T.tie
  exact ⟨W, fw, de, H, dh, z, q, T, opposite T C (full_support T C smaller bad), C, smaller, bad⟩

theorem primitive_iff_exceptional : PrimitiveGap.{u} ↔ Exceptional.{u} := by
  refine ⟨?_, primitive_of_exceptional⟩
  rintro ⟨W, fw, de, H, dh, z, _, P⟩
  exact ⟨W, fw, de, H, dh, z, P.left, P.bad⟩

end
end LeanCH.DirectCapstone.Contact

namespace LeanCH.DirectCapstone
open Contact

/-- Classification of only the two-sided minimal instances suffices
under the one-unit indegree allowance. -/
theorem literal_CH3_near_regular_of_primitive
    (none : ¬ PrimitiveGap.{0}) {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (hi : ∀ i, r ≤ (inN (chAdj G n) i).card + 1) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_near_regular_of_prime_classification (mt primitive_of_exceptional none)
    hn hr hloop hmin hnr hi

end LeanCH.DirectCapstone
