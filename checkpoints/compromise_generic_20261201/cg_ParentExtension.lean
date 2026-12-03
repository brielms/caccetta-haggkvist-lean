import checkpoints.compromise_generic_20261201.cg_Frame
import Mathlib.Data.Finset.Sum

namespace CH.CompromiseGeneric.ParentExtension
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Adjoin k sources and give them the same prescribed set of heads. -/
def extend (A : V → V → Prop) (T : Finset V) (k : ℕ) : V ⊕ Fin k → V ⊕ Fin k → Prop
  | .inl u, .inl v => A u v
  | .inr _, .inl v => v∈T
  | _, .inr _ => False

instance {T : Finset V} {k : ℕ} : DecidableRel (extend A T k) := by
  intro u v; cases u <;> cases v <;> unfold extend <;> infer_instance

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem no_cycles (lo : ∀ u, ¬ A u u) (di : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) (T : Finset V) (k : ℕ) :
    (∀ u, ¬ extend A T k u u) ∧ (∀ u v, extend A T k u v → ¬ extend A T k v u) ∧
    ∀ u v w, extend A T k u v → extend A T k v w → ¬ extend A T k w u := by
  refine ⟨?_,?_,?_⟩
  · rintro (u|u) <;> simp [extend,lo]
  · rintro (u|u) (v|v) <;> simp [extend]
    exact di _ _
  · rintro (u|u) (v|v) (w|w) <;> simp [extend]
    exact tri _ _ _

theorem out_set (T : Finset V) (k : ℕ) (u : V ⊕ Fin k) :
    outN (extend A T k) u=(u.elim (outN A) (fun _ => T)).disjSum ∅ := by
  ext (x|x) <;> cases u <;> simp [extend]

theorem in_set (T : Finset V) (k : ℕ) (y : V) :
    inN (extend A T k) (.inl y)=(inN A y).disjSum (if y∈T then univ else ∅) := by
  ext (x|x) <;> by_cases h : y∈T <;> simp [extend,h]

theorem regular {d : ℕ} (reg : ∀ u, (outN A u).card=d) (T : Finset V) (size : T.card=d) (k : ℕ) :
    ∀ u, (outN (extend A T k) u).card=d := by
  rintro (u|u) <;> rw [out_set,card_disjSum] <;> simp [reg,size]

/-- Source extension preserves every induced-set degree test with monotone
right side, including the triangle test at any size limit. -/
theorem induced_test {l : ℕ} {bound : ℕ → ℕ} (mono : Monotone bound)
    (test : ∀ S : Finset V, S.Nonempty → S.card≤l → ∃ u∈S, (outN A u ∩ S).card≤bound S.card)
    (T : Finset V) (k : ℕ) (S : Finset (V ⊕ Fin k)) (nonempty : S.Nonempty) (limit : S.card≤l) :
    ∃ u∈S, (outN (extend A T k) u ∩ S).card≤bound S.card := by
  by_cases live : S.toLeft.Nonempty
  · obtain ⟨u,hu,low⟩ := test _ live (card_toLeft_le.trans limit)
    refine ⟨.inl u,mem_toLeft.mp hu,?_⟩
    have setEq : outN (extend A T k) (.inl u) ∩ S=(outN A u ∩ S.toLeft).disjSum ∅ := by
      ext (x|x) <;> simp [extend]
    rw [setEq,card_disjSum,card_empty,Nat.add_zero]
    exact low.trans (mono card_toLeft_le)
  · obtain ⟨u,hu⟩ := nonempty
    refine ⟨u,hu,?_⟩
    have empty : outN (extend A T k) u ∩ S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro (x|x) hx
      · exact live ⟨x,mem_toLeft.mpr (mem_inter.mp hx).2⟩
      · have impossible := (mem_outN ..).mp (mem_inter.mp hx).1
        cases u <;> exact impossible
    rw [empty,card_empty]; exact Nat.zero_le _

/-- Transfer any indegree conclusion at order n+k to any vertex at order n.
Every added source sends to the prescribed vertex. -/
theorem transfer {d k : ℕ} (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u) (reg : ∀ u, (outN A u).card=d)
    (small : SmallUpTo A d) (pos : 0<d) (y : V) (law : ℕ → Prop)
    (larger : ∀ (E : V ⊕ Fin k → V ⊕ Fin k → Prop) [DecidableRel E],
      (∀ u, ¬E u u) → (∀ u v, E u v → ¬E v u) → (∀ u v w, E u v → E v w → ¬E w u) →
      (∀ u, (outN E u).card=d) → SmallUpTo E d → ∀ u, law (inN E u).card) :
    law ((inN A y).card+k) := by
  obtain ⟨S,sub,count⟩ := exists_subset_card_eq (s:=outN A y) (n:=d-1) (by rw [reg]; omega)
  have absent : y∉S := fun h => lo y ((mem_outN ..).mp (sub h))
  let T := insert y S
  have size : T.card=d := by dsimp [T]; rw [card_insert_of_notMem absent,count]; omega
  obtain ⟨loops,digon,triangle⟩ := no_cycles lo di tri T k
  have sm : SmallUpTo (extend A T k) d := induced_test (A:=A) (l:=d) (bound:=fun n => (n-1)/3)
    (fun _ _ le => by dsimp; omega) small T k
  have large := larger (extend A T k) loops digon triangle (regular reg T size k) sm (.inl y)
  have yt : y∈T := mem_insert_self _ _
  simpa only [in_set,yt,ite_true,card_disjSum,card_univ,Fintype.card_fin] using large

end CH.CompromiseGeneric.ParentExtension

/-- info: 'CH.CompromiseGeneric.ParentExtension.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.ParentExtension.transfer
