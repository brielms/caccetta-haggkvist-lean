import checkpoints.direct_capstone.DirectCH.PathFirst

/-! # One pair of original arc sets with all pruning restrictions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {X Y U W : Finset (V × V)}
    {w : V → ℝ}

def deficit (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (U : Finset (V × V)) := pairMass w U - pairMass w (second D U)

/-- Only unused first arcs may survive. The two families cannot keep
opposite arcs of a directed square. -/
structure Reply (D : V → V → Prop) [DecidableRel D] (X Y U W : Finset (V × V)) : Prop where
  left : U ⊆ arrows D \ charge D X
  right : W ⊆ arrows D \ charge D Y
  apart : separate (second D U) (second D W)

namespace Copies

variable {n : V → ℕ} {Q R : Finset (Copy n × Copy n)}

def project (Q : Finset (Copy n × Copy n)) :=
  Q.image fun p => (p.1.1, p.2.1)

lemma avoid (pos : ∀ i, 0 < n i)
    (sub : Q ⊆ arrows (liftD D n) \ charge (liftD D n) (repeatPairs n X)) :
    project Q ⊆ arrows D \ charge D X := by
  intro p hp
  obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp hp
  obtain ⟨ab, no⟩ := mem_sdiff.mp (sub h)
  refine mem_sdiff.mpr ⟨mem_arrows.mpr (show liftD D n a b from mem_arrows.mp ab), ?_⟩
  intro paid
  obtain ⟨_, i, t, ia⟩ := mem_charge.mp paid
  exact no (mem_charge.mpr ⟨ab, ⟨i, 0, pos i⟩, repeat_iff.mpr t, ia⟩)

lemma apart (sep : separate (second (liftD D n) Q) (second (liftD D n) R))
    (u : U ⊆ project Q) (v : W ⊆ project R) :
    separate (second D U) (second D W) := by
  intro i k ik ki
  obtain ⟨e, j, a, jk⟩ := mem_second.mp ik
  obtain ⟨f, l, b, li⟩ := mem_second.mp ki
  obtain ⟨⟨x,y⟩, h, eq⟩ := mem_image.mp (u a)
  obtain ⟨⟨z,m⟩, g, eq'⟩ := mem_image.mp (v b)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
  have edge {p q : Copy n} (pq : (p.1,q.1) ∈ gaps D) : (p,q) ∈ gaps (liftD D n) := by
    obtain ⟨ne, aa, bb⟩ := mem_gaps.mp pq
    exact mem_gaps.mpr ⟨fun h => ne (congrArg Sigma.fst h), aa, bb⟩
  exact sep x z (mem_second.mpr ⟨edge e, y, h, jk⟩) (mem_second.mpr ⟨edge f, m, g, li⟩)

def gain (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) (S : Finset V) :=
  (∑ j ∈ S, w j) - ∑ j ∈ reached D i S, w j

private lemma best (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (P : Finset (V × V)) :
    ∃ U ⊆ P, ∀ i, ∀ S ⊆ rowSet P i, gain D w i S ≤ gain D w i (rowSet U i) := by
  have each (i : V) := exists_max_image (rowSet P i).powerset (gain D w i)
    (powerset_nonempty _)
  choose T sub big using each
  let U := P.filter fun p => p.2 ∈ T p.1
  refine ⟨U, filter_subset _ _, ?_⟩
  intro i S st
  have eq : rowSet U i = T i := by
    ext j
    rw [row_mem, show (i,j) ∈ U ↔ (i,j) ∈ P ∧ j ∈ T i from mem_filter]
    exact ⟨And.right, fun h => ⟨row_mem.mp (mem_powerset.mp (sub i) h), h⟩⟩
  rw [eq]
  exact big i S (mem_powerset.mpr st)

lemma choose_rows (D : V → V → Prop) [DecidableRel D] (Q : Finset (Copy n × Copy n)) :
    ∃ U ⊆ project Q, (Q.card : ℝ) ≤ ((second (liftD D n) Q).card : ℝ) +
      deficit D (fun i => (n i : ℝ)) U := by
  let w := fun i => (n i : ℝ)
  obtain ⟨U, su, bestRow⟩ := best D w (project Q)
  let f (i : V) := gain D w i (rowSet U i)
  have row (a : Copy n) : ((rowSet Q a).card : ℝ) ≤
      ((rowSet (second (liftD D n) Q) a).card : ℝ) + f a.1 := by
    let S := (rowSet Q a).image Sigma.fst
    have fit : S ⊆ rowSet (project Q) a.1 := by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
      exact row_mem.mpr (mem_image.mpr ⟨(a,b), row_mem.mp hb, rfl⟩)
    have first : rowSet Q a ⊆ fiberAll n S :=
      fun _ h => fiberAll_mem.mpr (mem_image_of_mem Sigma.fst h)
    have last : fiberAll n (reached D a.1 S) ⊆ rowSet (second (liftD D n) Q) a := by
      intro b hb
      obtain ⟨gap, i, hi, ib⟩ := reach_mem.mp (fiberAll_mem.mp hb)
      obtain ⟨ne, no, back⟩ := mem_gaps.mp gap
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
      exact row_mem.mpr (mem_second.mpr
        ⟨mem_gaps.mpr ⟨fun e => ne (congrArg Sigma.fst e), no, back⟩, u, row_mem.mp hu, ib⟩)
    have small : (∑ i ∈ S, (n i : ℝ)) - (∑ i ∈ reached D a.1 S, (n i : ℝ)) ≤ f a.1 :=
      bestRow _ _ fit
    rw [← fiberAll_size, ← fiberAll_size] at small
    linarith only [small, (Nat.cast_le (α := ℝ)).mpr (card_le_card first),
      (Nat.cast_le (α := ℝ)).mpr (card_le_card last)]
  refine ⟨U, su, ?_⟩
  have h := sum_le_sum (s := univ) fun a _ => row a
  rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, row_total, row_total,
    Fintype.sum_sigma (fun a : Copy n => f a.1)] at h
  have eq (i) : rowSet (second D U) i = reached D i (rowSet U i) := by
    ext j
    simp only [row_mem, mem_second, reach_mem]
  simp only [deficit, pair_rows, eq, ← sum_sub_distrib, ← mul_sub]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, f, gain, w] using h

end Copies

end
end LeanCH.DirectCapstone.PathPrune
