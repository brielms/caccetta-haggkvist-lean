import checkpoints.direct_capstone.DirectCH.SelectorBlocks
import checkpoints.direct_capstone.DirectCH.SelectorPacking
import checkpoints.direct_capstone.DirectCH.SelectorDual

/-! # A bounded walk version at every cutoff

A selector can use any row reached in at most q − 2 steps. Ordinary
substitution preserves this bound without increasing the radius.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

variable {V : Type*} {q : ℕ} {D : V → V → Prop} {B : V → V → ℝ}

theorem SelectorLocal.radius (hq : 3 ≤ q) (h : SelectorLocal D B) :
    SelectorRadius q D B := by
  intro i j ne
  rcases h i j ne with eq | e
  · exact ⟨0, Nat.zero_le _, eq⟩
  exact ⟨1, by omega, j, e, rfl⟩

theorem SelectorRadius.local_three (h : SelectorRadius 3 D B) :
    SelectorLocal D B := by
  intro i j ne
  obtain ⟨k, hk, step⟩ := h i j ne
  interval_cases k
  · exact Or.inl step
  obtain ⟨a, e, eq⟩ := step
  change a = j at eq
  exact Or.inr (eq ▸ e)

theorem selectorRadius_iff [Fintype V] [DecidableRel D] :
    (∃ B, SelectorBound q D B ∧ SelectorRadius q D B) ↔
      SelectorTest q D (fun i j => ∃ k ≤ q - 2, hasWalk D k i j) := by
  constructor
  · rintro ⟨B, h, sub⟩
    exact h.lower sub
  exact fun h => h.exists_bound fun _ => ⟨0, Nat.zero_le _, rfl⟩

theorem UnitLoads.ShiftFirst.strongly_connected [Fintype V] [DecidableRel D]
    (h : UnitLoads.ShiftFirst D q) : StronglyConnected D := by
  classical
  intro i j
  by_contra miss
  let reach (k : V) := ∃ n, hasWalk D n i k
  obtain ⟨w, pos, fail⟩ := h.strict
  let z (k) := if reach k then w k else 0
  have low (k) : z k ≤ w k := by unfold z; split <;> first | exact le_rfl | exact (pos k).le
  obtain ⟨k, nz, le⟩ := h.boundary z
    (fun k => by unfold z; split <;> first | exact le_rfl | exact (pos k).le)
    ⟨i, by rw [show z i = w i from ite_eq_left (show reach i from ⟨0, rfl⟩)]; exact pos i⟩
    ⟨j, ite_eq_right miss⟩
  have along : reach k := by
    by_contra no
    simp [z, no] at nz
  have out : (∑ x ∈ outN D k, z x) = ∑ x ∈ outN D k, w x := by
    refine sum_congr rfl fun x hx => ite_eq_left ?_
    obtain ⟨a, path⟩ := along
    exact ⟨a + 1, hasWalk_append path (show hasWalk D 1 k x from ⟨x, mem_outN.mp hx, rfl⟩)⟩
  rw [out, show z k = w k from ite_eq_left along] at le
  exact (fail k).not_ge (le.trans (sum_le_sum fun u _ => low u))

/-- The sole open input here is the Gram inequality on strongly
connected maximal supports. -/
theorem literal_CH_of_radius_test
    (test : ∀ (q m : ℕ) [NeZero m] (D : Fin m → Fin m → Prop) [DecidableRel D],
      3 ≤ q → IsQFree D q → StronglyConnected D → ShortReturnComplete D q →
        SelectorTest q D (fun i j => ∃ k ≤ q - 2, hasWalk D k i j)) :
    CH.CaccettaHaggkvistConjecture := by
  refine literal_CH_of_selector fun q m _ D _ first complete => ?_
  obtain ⟨B, good, _⟩ := selectorRadius_iff.mpr
    (test q m D first.hq first.free first.strongly_connected complete)
  exact ⟨B, good⟩

namespace SelectorBlocks
variable {I : Type*} {F : I → Type*} {Q : I → I → Prop}
    {E : Sigma F → Sigma F → Prop} {A : I → I → ℝ} {C : ∀ i, F i → F i → ℝ}

private lemma within {i : I} (n : ℕ) (x y : F i) (h : hasWalk (inside E i) n x y) :
    hasWalk E n ⟨i, x⟩ ⟨i, y⟩ := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x
    rfl
  | succ n ih =>
    obtain ⟨z, e, r⟩ := h
    exact ⟨⟨i, z⟩, e, ih z r⟩

private lemma across [∀ i, Nonempty (F i)]
    (joins : ∀ i j, Q i j → ∀ (x : F i) (y : F j), E ⟨i, x⟩ ⟨j, y⟩)
    {i j : I} (n : ℕ) (x : F i) (y : F j) (pos : 0 < n) (h : hasWalk Q n i j) :
    hasWalk E n ⟨i, x⟩ ⟨j, y⟩ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨k, a, b⟩ := h
    by_cases e : n = 0
    · subst n
      change k = j at b
      subst k
      exact ⟨⟨j,y⟩, joins i j a x y, rfl⟩
    let z : F k := Classical.arbitrary _
    exact ⟨⟨k,z⟩, joins i k a x z, ih z (Nat.pos_of_ne_zero e) b⟩

/-- Complete joins, with arbitrary nonempty classes. Neither the
outer kernel nor the inner ones need to use adjacent rows. -/
theorem full_radius [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    [DecidableRel Q] [DecidableRel E]
    (refines : ∀ i (x : F i) j (y : F j), i ≠ j → E ⟨i, x⟩ ⟨j, y⟩ → Q i j)
    (joins : ∀ i j, Q i j → ∀ (x : F i) (y : F j), E ⟨i, x⟩ ⟨j, y⟩)
    (outer : SelectorBound q Q A) (loc : SelectorRadius q Q A)
    (inner : ∀ i, SelectorBound q (inside E i) (C i))
    (rad : ∀ i, SelectorRadius q (inside E i) (C i)) :
    ∃ D, SelectorBound q E D ∧ SelectorRadius q E D ∧
      ∀ i (x : F i), D ⟨i, x⟩ ⟨i, x⟩ = A i i * C i x x := by
  classical
  have one (i : I) (x : F i) (j : I) :
      ∃ p : F j → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y = 1) ∧
      (∀ e : i = j, p = cast (congrArg (fun a => F a → ℝ) e) (C i x)) ∧
      (i ≠ j → ∀ w : F j → ℝ, (∀ y, 0 ≤ w y) →
        (∑ y, p y * selectorCost q (inside E j) w y) ≤ 0) := by
    by_cases e : i = j
    · subst j
      exact ⟨C i x, (inner i).nn x, (inner i).total x, fun _ => rfl, fun ne => (ne rfl).elim⟩
    obtain ⟨p, nn, total, paid⟩ := (inner j).law
    exact ⟨p, nn, total, fun eq => (e eq).elim, fun _ => paid⟩
  choose K nn mass eq pay using one
  have diag (i : I) (x : F i) : K i x i = C i x := eq i x i rfl
  have child (i) : SelectorBound q (inside E i) (fun x y => K i x i y) := by
    rw [show (fun x y => K i x i y) = C i from funext (diag i)]
    exact inner i
  have paid : Budget q Q E A K := by
    intro i x j ne w nw
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (outer.nn i j) (pay i x j ne w nw))
      (sum_nonneg fun k _ => mul_nonneg (outer.nn i k)
        (sum_nonneg fun z _ => mul_nonneg (nn i x k z) (saving_nn _ _ _ _ _ _ _ nw)))
  refine ⟨combine A K, combine_bound refines outer child nn (fun i x j _ => mass i x j) paid,
    ?_, fun i x => by simp [combine, diag]⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ hit
  change A i j * K i x j y ≠ 0 at hit
  by_cases e : i = j
  · subst j
    rw [diag] at hit
    obtain ⟨k, le, h⟩ := rad i x y (right_ne_zero_of_mul hit)
    exact ⟨k, le, within k x y h⟩
  obtain ⟨k, le, h⟩ := loc i j (left_ne_zero_of_mul hit)
  have pos : 0 < k := by
    by_contra! no
    rw [show k = 0 by omega] at h
    exact e h
  exact ⟨k, le, across joins k x y pos h⟩

end SelectorBlocks
end
end LeanCH.DirectCapstone
