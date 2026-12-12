import checkpoints.direct_capstone.DirectCH.ContactWindow

/-! # Every outside vertex receives an active edge

We prove the statement recursively. The internal parent in the smaller
problem is used to exclude the case of no contacts from the active set
at the current level.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open SeymourCuts
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S R : Finset V} {c : V → Label d} {m : ℝ}
    {x y : V} {b a : Label d} {s l : ℕ}

variable [Fintype V] {f : V → Label d}

private lemma via (C : Coupled D p w) {i} (hi : 0 < w i)
    (ne : i ≠ y) (iy : ¬D i y) (yi : ¬D y i) : ∃ x, D i x ∧ D x y := by
  by_contra bad
  have h := C.twice hi {y} ∅
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, ne.symm, iy, yi⟩))
    (by simp) (by
      intro x ix z hz xz
      rw [mem_singleton.mp hz] at xz
      exact (bad ⟨x, ix, xz⟩).elim)
  rw [sum_singleton, sum_empty] at h
  linarith only [C.pos y, h]

private lemma window_of_miss (C : Coupled D p w) (Z : Zone D w R S) (L : Level D w S c m)
    (F : Routes D R S c f)
    (own : ∀ x, Ordinary D R S x → ∃ i ∈ S, c i = f x ∧ D i x)
    (hy : y ∈ R) (off : y ∉ S) (no : ¬(parents D S y).Nonempty)
    {i} (hi : i ∈ missing D S y) :
    ∃ a, Window D S c y a ∧ i ∈ preceding S c a ∪ cell S c a := by
  obtain ⟨is, ne, iy, yi⟩ := mem_missing.mp hi
  obtain ⟨x, ix, xy⟩ := via C (L.pos _ is) ne iy yi
  obtain ⟨r, hr, _⟩ := Z.reach _ hy _ hi
  have hx := Z.intermediary C.free hy off ⟨r, hr⟩ is ix xy
    (fun h => no ⟨x, mem_parents.mpr ⟨h, xy⟩⟩)
  have edge (j) (js : j ∈ S) (jx : D j x) : j ∈ missing D S y :=
    mem_missing.mpr ⟨js, fun e => off (e ▸ js), fun jy => no ⟨j, mem_parents.mpr ⟨js, jy⟩⟩,
      isQFree_no_tri le_rfl C.free jx xy⟩
  obtain ⟨k, ks, ck, kx⟩ := own x hx
  have hit := edge k ks kx
  have before : preceding S c (f x) ⊆ missing D S y := by
    intro j hj
    obtain ⟨js, e⟩ := mem_filter.mp hj
    exact edge _ js (F.receive (Or.inr hx) js e)
  refine ⟨f x, ⟨before, ⟨k, hit, ck⟩, ?_⟩, ?_⟩
  · obtain ⟨j, hj, jk⟩ := Z.reach _ hy _ hit
    obtain ⟨js, yj⟩ := mem_children.mp hj
    refine ⟨j, hj, ?_⟩
    by_contra neq
    have e := (L.join j js k ks (fun h => neq (h.trans ck))).mp jk
    rw [ck] at e
    exact (mem_missing.mp (before (mem_filter.mpr ⟨js, e⟩))).2.2.2 yj
  by_cases h : c i = f x
  · exact mem_union_right _ (mem_filter.mpr ⟨is, h⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨is, (F.law _ (Or.inr hx) i is h).2.mp ix⟩)

private theorem nonempty_of_own (C : Coupled D p w) (Z : Zone D w R S) (L : Level D w S c m)
    (F : Routes D R S c f)
    (own : ∀ x, Ordinary D R S x → ∃ i ∈ S, c i = f x ∧ D i x)
    (hy : y ∈ R) (off : y ∉ S) : (parents D S y).Nonempty := by
  by_contra no
  have half : 2 * (∑ i ∈ missing D S y, w i) = ((3 * d + 1 : ℕ) : ℝ) * m := by
    have eq := split (S := S) C.free w y
    rw [ite_eq_right off, not_nonempty_iff_eq_empty.mp no, sum_empty, Z.balance _ hy, L.total] at eq
    linarith
  have h : 0 < ((3 * d + 1 : ℕ) : ℝ) * m := mul_pos (by positivity) L.unit
  obtain ⟨i, hi⟩ := nonempty_of_sum_ne_zero (s := missing D S y) (f := w)
    (by rw [← half] at h; linarith)
  obtain ⟨a, A, _⟩ := window_of_miss C Z L F own hy off no hi
  refine A.outside L half ?_
  intro j hj
  obtain ⟨b, B, g⟩ := window_of_miss C Z L F own hy off no hj
  exact (B.unique L half A) ▸ g

omit [Fintype V] [DecidableEq V] in
lemma own_of_smaller (f : V → Label d)
    (smaller : ∀ a, ∀ x ∈ part D R S f a, x ∉ cell S c a →
      (parents D (cell S c a) x).Nonempty) (x : V) (hx : Ordinary D R S x) :
    ∃ i ∈ S, c i = f x ∧ D i x := by
  have here : x ∈ part D R S f (f x) := mem_part.mpr ⟨hx.here, Or.inr hx, rfl⟩
  obtain ⟨i, hi⟩ := smaller _ _ here (fun h => hx.off (mem_filter.mp h).1)
  obtain ⟨il, ix⟩ := mem_parents.mp hi
  exact ⟨i, (mem_filter.mp il).1, (mem_filter.mp il).2, ix⟩

theorem Tree.parents_nonempty (T : Tree D w S) (C : Coupled D p w) (Z : Zone D w R S) :
    ∀ y ∈ R, y ∉ S → (parents D S y).Nonempty := by
  induction T generalizing R with
  | one i => exact fun _ hy ho => Z.singleton rfl hy ho
  | node L _ ih =>
    obtain ⟨f, F⟩ := routes C Z L
    have own := own_of_smaller f fun a => ih a (F.zone C.free Z L a)
    exact fun _ hy ho => nonempty_of_own C Z L F own hy ho

end
end LeanCH.DirectCapstone.Contact
