import checkpoints.shen_extension.TightCycleSuccessor

/-! A set of labels meeting each out-neighbourhood at most once can be deleted at
a cost of one head per row. We force such sets by repeatedly merging pairs with
a common predecessor. All walks in a given round have the same length. -/

namespace LeanCH.BR.RowPacking
open Finset BRq2 BRq3
open scoped Classical

/-- Deleting this set costs at most one head at each vertex of the ambient graph. -/
def SparseRows (D : CH.Digraph) (V B : Finset ℕ) : Prop :=
  ∀ w ∈ V, (outN D B w).card ≤ 1

private theorem cover_step {D : CH.Digraph} {V : Finset ℕ} {a : ℕ}
    (parent : ∀ v ∈ V, ∃ w ∈ V, D w v = true)
    (merge : ∀ S ⊆ V, a < S.card → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      ∃ w ∈ V, D w u = true ∧ D w v = true)
    (S : Finset ℕ) (sv : S ⊆ V) :
    ∃ P ⊆ V, 2 * P.card ≤ S.card + a ∧ ∀ x ∈ S, ∃ w ∈ P, D w x = true := by
  classical
  by_cases small : S.card ≤ a
  · choose pred hp using fun v : ℕ => show ∃ w, v ∈ V → w ∈ V ∧ D w v = true by
      by_cases hv : v ∈ V
      · obtain ⟨w, wv, edge⟩ := parent v hv
        exact ⟨w, fun _ => ⟨wv, edge⟩⟩
      · exact ⟨v, fun h => (hv h).elim⟩
    refine ⟨S.image pred, ?_, by have := card_image_le (f := pred) (s := S); omega, ?_⟩
    · intro w hw
      obtain ⟨v, vs, rfl⟩ := mem_image.mp hw
      exact (hp v (sv vs)).1
    · exact fun x xs => ⟨pred x, mem_image_of_mem _ xs, (hp x (sv xs)).2⟩
  · obtain ⟨u, us, v, vs, uv, w, wv, wu, we⟩ := merge S sv (by omega)
    let R := (S.erase u).erase v
    have cnt : R.card + 2 = S.card := by
      dsimp [R]
      rw [card_erase_of_mem (mem_erase.mpr ⟨uv.symm, vs⟩), card_erase_of_mem us]
      have := card_pos.mpr (show (S.erase u).Nonempty from ⟨v, mem_erase.mpr ⟨uv.symm, vs⟩⟩)
      rw [card_erase_of_mem us] at this
      omega
    obtain ⟨P, pv, pc, covers⟩ := cover_step parent merge R
      ((erase_subset ..).trans ((erase_subset ..).trans sv))
    refine ⟨insert w P, insert_subset wv pv, by have := card_insert_le w P; omega, ?_⟩
    intro x xs
    by_cases xu : x = u
    · exact ⟨w, mem_insert_self .., xu ▸ wu⟩
    by_cases xv : x = v
    · exact ⟨w, mem_insert_self .., xv ▸ we⟩
    obtain ⟨y, yp, edge⟩ := covers x (mem_erase.mpr ⟨xv, mem_erase.mpr ⟨xu, xs⟩⟩)
    exact ⟨y, mem_insert_of_mem yp, edge⟩
termination_by S.card
decreasing_by
  change R.card < S.card
  omega

private theorem cover_rounds {D : CH.Digraph} {V : Finset ℕ} {a : ℕ}
    (parent : ∀ v ∈ V, ∃ w ∈ V, D w v = true)
    (merge : ∀ S ⊆ V, a < S.card → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      ∃ w ∈ V, D w u = true ∧ D w v = true) (h : ℕ)
    {S : Finset ℕ} (sv : S ⊆ V) (size : S.card < a + 2 ^ h) :
    ∃ A ⊆ V, A.card ≤ a ∧ ∀ x ∈ S, ∃ w ∈ A, Walk D V w x h := by
  induction h generalizing S with
  | zero => exact ⟨S, sv, by simpa using size, fun x xs => ⟨x, xs, .refl x⟩⟩
  | succ h ih =>
    obtain ⟨P, pv, pc, covers⟩ := cover_step parent merge S sv
    rw [pow_succ] at size
    obtain ⟨A, av, ac, paths⟩ := ih pv (by omega)
    refine ⟨A, av, ac, fun x xs => ?_⟩
    obtain ⟨y, yp, edge⟩ := covers x xs
    obtain ⟨w, wa, path⟩ := paths y yp
    exact ⟨w, wa, path.snoc (sv xs) edge⟩

private theorem expand_walk {D : CH.Digraph} {V A : Finset ℕ} {b x y m : ℕ}
    (p : Walk (fun v w => decide (Walk D V v w b)) A x y m) :
    Walk D V x y (m * b) := by
  induction p with
  | refl => simpa using Walk.refl (D := D) (W := V) _
  | step _ e _ ih =>
    have edge : Walk D V _ _ b := of_decide_eq_true e
    simpa only [Nat.succ_mul, Nat.add_comm b] using edge.append ih

/-- In a graph with an incoming arc at every vertex, a bound on its order
and the absence of short closed walks force a set of `a + 1` deletable labels. -/
theorem exists_sparse {D : CH.Digraph} {V : Finset ℕ} {q a h : ℕ}
    (free : QFree D V q) (live : V.Nonempty) (parent : ∀ v ∈ V, ∃ w ∈ V, D w v = true)
    (size : V.card < a + 2 ^ h) (time : a * (h + 1) ≤ q) :
    ∃ B ⊆ V, B.card = a + 1 ∧ SparseRows D V B := by
  classical
  by_contra absent
  have merge (S : Finset ℕ) (sv : S ⊆ V) (large : a < S.card) :
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ w ∈ V, D w u = true ∧ D w v = true := by
    obtain ⟨B, bs, bc⟩ := exists_subset_card_eq (show a+1 ≤ S.card by omega)
    have bad : ¬SparseRows D V B := fun sparse => absent ⟨B, bs.trans sv, bc, sparse⟩
    unfold SparseRows at bad
    push Not at bad
    obtain ⟨w, wv, many⟩ := bad
    obtain ⟨u, um, v, vm, diff⟩ := one_lt_card.mp many
    exact ⟨u, bs (mem_outN.mp um).1, v, bs (mem_outN.mp vm).1, diff, w, wv,
      (mem_outN.mp um).2, (mem_outN.mp vm).2⟩
  obtain ⟨A, av, ac, paths⟩ := cover_rounds parent merge h (Subset.rfl : V ⊆ V) size
  obtain ⟨x, xv⟩ := live
  obtain ⟨w, wa, _⟩ := paths x xv
  let H : CH.Digraph := fun u v => decide (Walk D V u v (h + 1))
  have safe : QFree H A a := by
    intro u k pos cap p
    exact free u (k * (h + 1)) (Nat.mul_pos pos (by omega))
      ((Nat.mul_le_mul_right _ cap).trans time) (expand_walk p)
  obtain ⟨v, va, no⟩ := exists_sink safe.reverse ⟨w, wa⟩ ac
  obtain ⟨y, yv, edge⟩ := parent v (av va)
  obtain ⟨z, za, walk⟩ := paths y yv
  exact no z za (decide_eq_true (walk.snoc (av va) edge))

/-- Every surviving row loses at most one head under the same physical deletion. -/
theorem degree_after_delete {D : CH.Digraph} {V B : Finset ℕ} {r : ℕ}
    (deg : ∀ x ∈ V, r + 1 ≤ (outN D V x).card) (sparse : SparseRows D V B) :
    ∀ x ∈ V \ B, r ≤ (outN D (V \ B) x).card := by
  intro x hx
  have xv := (mem_sdiff.mp hx).1
  have split : outN D V x ⊆ outN D (V \ B) x ∪ outN D B x := by
    intro y hy
    obtain ⟨yv, edge⟩ := mem_outN.mp hy
    by_cases yb : y ∈ B
    · exact mem_union_right _ (mem_outN.mpr ⟨yb, edge⟩)
    · exact mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨yv, yb⟩, edge⟩)
  have bound := (deg x xv).trans ((card_le_card split).trans (card_union_le _ _))
  have := sparse x xv
  omega

end LeanCH.BR.RowPacking
