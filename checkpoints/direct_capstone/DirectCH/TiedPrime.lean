import checkpoints.direct_capstone.DirectCH.TiedNested

/-! # A smallest quotient of a positive equality support

Keep at least two labels. Any further module could be collapsed to
one of its members without changing the incidence between different
labels. Thus a smallest such representation is prime.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p : V → ℝ}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop}

def Prime (G : U → U → Prop) : Prop :=
  ∀ S : Finset U, 2 ≤ S.card → S.card < Fintype.card U → ∀ a ∈ S,
    (∀ i ∈ S, ∀ j ∉ S, G i j ↔ G a j) →
    (∀ i ∉ S, ∀ j ∈ S, G i j ↔ G i a) → False

structure Representation (D : V → V → Prop) (p : V → ℝ) (G : U → U → Prop)
    (c : V → U) : Prop where
  many : 2 ≤ Fintype.card U
  free : IsQFree G 3
  onto : ∀ a, ∃ i ∈ active p, c i = a
  join : ∀ i ∈ active p, ∀ j ∈ active p, c i ≠ c j → (D i j ↔ G (c i) (c j))

namespace Representation
variable {c : V → U} (P : Representation D p G c)
include P

omit [DecidableEq V] [DecidableRel D] [DecidableEq U] in
theorem lift {i j : V} (hi : i ∈ active p) (hj : j ∈ active p)
    (e : G (c i) (c j)) : D i j :=
  (P.join i hi j hj (distinct P.free e)).mpr e

omit [DecidableEq V] [DecidableRel D] in
private lemma collapse (S : Finset U) (large : 2 ≤ S.card) (small : S.card < Fintype.card U)
    (a : U) (ha : a ∈ S)
    (out : ∀ i ∈ S, ∀ j ∉ S, G i j ↔ G a j)
    (inc : ∀ i ∉ S, ∀ j ∈ S, G i j ↔ G i a) :
    ∃ (R : Finset U) (f : V → R), Fintype.card R < Fintype.card U ∧
      Representation D p (fun i j : R => G i j) f := by
  classical
  let R := insert a Sᶜ
  have size : Fintype.card R = Fintype.card U - S.card + 1 := by
    rw [Fintype.card_coe, show R = insert a Sᶜ from rfl, card_insert_of_notMem (by simpa),
      card_compl]
  let k (i : U) : R := if h : i ∈ S then ⟨a, mem_insert_self _ _⟩
    else ⟨i, mem_insert_of_mem (mem_compl.mpr h)⟩
  have stay (i : R) : k i = i := by
    apply Subtype.ext
    by_cases h : i.val ∈ S
    · have eq : i.val = a := (mem_insert.mp i.property).resolve_right (fun z => mem_compl.mp z h)
      simp [k, ha, eq]
    simp [k, h]
  have cross (i j : U) (ne : k i ≠ k j) : G i j ↔ G (k i) (k j) := by
    by_cases iS : i ∈ S
    · by_cases jS : j ∈ S
      · exact (ne (by simp [k, iS, jS])).elim
      simpa only [k, iS, jS, ↓reduceDIte] using out i iS j jS
    by_cases jS : j ∈ S
    · simpa only [k, iS, jS, ↓reduceDIte] using inc i iS j jS
    simp [k, iS, jS]
  refine ⟨R, fun i => k (c i), by omega, by omega,
    isQFree_subtype P.free (fun i => i ∈ R), fun i => ?_, ?_⟩
  · obtain ⟨j, hj, eq⟩ := P.onto i
    exact ⟨j, hj, (congrArg k eq).trans (stay i)⟩
  intro i hi j hj ne
  exact (P.join i hi j hj (fun e => ne (congrArg k e))).trans (cross _ _ ne)

variable (C : Data D r p)
include C

omit [DecidableEq U] in
theorem paths {a b : U} (ne : a ≠ b) (ab : ¬G a b) (ba : ¬G b a) :
    ∃ j, G a j ∧ G j b := by
  obtain ⟨i, hi, rfl⟩ := P.onto a
  obtain ⟨k, hk, rfl⟩ := P.onto b
  obtain ⟨j, hj, ij, jk⟩ := C.via_active (k := k) hi
    (fun e => ne (congrArg c e)) (fun e => ab ((P.join i hi k hk ne).mp e))
    (fun e => ba ((P.join k hk i hi ne.symm).mp e))
  have first : c i ≠ c j := by
    intro eq
    have edge := (P.join j hj k hk (eq ▸ ne)).mp jk
    exact ab (eq.symm ▸ edge)
  have last : c j ≠ c k := by
    intro eq
    have edge := (P.join i hi j hj (eq.symm ▸ ne)).mp ij
    exact ab (eq ▸ edge)
  exact ⟨c j, (P.join i hi j hj first).mp ij, (P.join j hj k hk last).mp jk⟩

omit [DecidableEq U] in
theorem no_absorption {a b : U} (e : G a b) :
    ∃ k, G b k ∧ ¬G a k := by
  obtain ⟨i, hi, rfl⟩ := P.onto a
  obtain ⟨j, hj, rfl⟩ := P.onto b
  by_contra! full
  apply C.no_cover hj (P.lift hi hj e)
  intro k hk jk
  apply P.lift hi hk
  by_cases same : c j = c k
  · exact same ▸ e
  exact full _ ((P.join j hj k hk same).mp jk)

omit [DecidableEq U] in
theorem bypass {a b : U} (e : G a b) :
    ∃ k l, G b k ∧ G k l ∧ G l a := by
  obtain ⟨k, bk, ak⟩ := P.no_absorption C e
  have ne : k ≠ a := fun eq => asym P.free e (eq ▸ bk)
  obtain ⟨l, kl, la⟩ := P.paths C ne (isQFree_no_tri le_rfl P.free e bk) ak
  exact ⟨k, l, bk, kl, la⟩

omit [DecidableEq U] in
theorem strong : StronglyConnected G := by
  intro a b
  by_cases same : a = b
  · exact ⟨0, same⟩
  by_cases ab : G a b
  · exact ⟨1, b, ab, rfl⟩
  by_cases ba : G b a
  · obtain ⟨k, l, h, g, e⟩ := P.bypass C ba
    exact ⟨3, k, h, l, g, b, e, rfl⟩
  obtain ⟨k, ak, kb⟩ := P.paths C same ab ba
  exact ⟨2, k, ak, b, kb, rfl⟩

end Representation

omit [DecidableEq V] [DecidableRel D] in
/-- Choose a smallest quotient, with at least two vertices. -/
theorem prime_representation (hf : IsQFree D 3) (many : 2 ≤ (active p).card) :
    ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U) (G : U → U → Prop)
      (_ : DecidableRel G) (c : V → U), Representation D p G c ∧ Prime G := by
  classical
  let feasible (m : ℕ) := ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U)
    (G : U → U → Prop) (_ : DecidableRel G) (c : V → U),
      Representation D p G c ∧ Fintype.card U = m
  have ex : ∃ m, feasible m := by
    let S := active p
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide) many)
    let f (j : V) : S := if h : j ∈ S then ⟨j,h⟩ else ⟨i,hi⟩
    have onS (j : V) (hj : j ∈ S) : (f j).val = j := by simp [f, hj]
    refine ⟨_, S, inferInstance, inferInstance, fun a b : S => D a b,
      inferInstance, f, ⟨?_, isQFree_subtype hf (fun i => i ∈ S), ?_, ?_⟩, rfl⟩
    · rw [Fintype.card_coe]
      exact many
    · exact fun a => ⟨a, a.property, Subtype.ext (onS _ a.property)⟩
    intro a ha b hb _
    rw [onS a ha, onS b hb]
  obtain ⟨U, fu, de, G, dg, c, rep, card⟩ := Nat.find_spec ex
  refine ⟨U, fu, de, G, dg, c, rep, fun S large small a ha out inc => ?_⟩
  obtain ⟨R, f, lt, smaller⟩ := rep.collapse S large small a ha out inc
  exact Nat.find_min ex (lt.trans_eq card)
    ⟨R, inferInstance, inferInstance, fun i j : R => G i j, inferInstance, f, smaller, rfl⟩

theorem Data.prime_quotient (C : Data D r p) :
    ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U) (G : U → U → Prop)
      (_ : DecidableRel G) (c : V → U), Representation D p G c ∧ Prime G := by
  apply prime_representation C.free
  obtain ⟨i, hi⟩ := C.nonempty
  obtain ⟨j, hj⟩ := C.in_nonempty hi
  obtain ⟨sj, ji⟩ := mem_parents.mp hj
  exact one_lt_card.mpr ⟨j, sj, i, hi, distinct C.free ji⟩

end
end LeanCH.DirectCapstone.TiedNeighborhoods
