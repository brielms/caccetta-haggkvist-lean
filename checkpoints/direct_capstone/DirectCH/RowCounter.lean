import checkpoints.direct_capstone.DirectCH.RowDiscount

/-! # A prime completed circulant defeating the row discount test -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowTop
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

namespace Counter

abbrev V := Fin 62

def step (a : V) : Prop :=
  (a.val == 1 || a.val == 4 || a.val == 7 || a.val == 8
    || a.val == 11 || a.val == 18 || a.val == 21
    || a.val == 24 || a.val == 25 || a.val == 28 || a.val == 32
    || a.val == 35 || a.val == 39 || a.val == 42 || a.val == 45
    || a.val == 49 || a.val == 52 || a.val == 56 || a.val == 59) = true

instance (a : V) : Decidable (step a) := by unfold step; infer_instance

def arc (i j : V) : Prop := step (j - i)
instance : DecidableRel arc := fun i j => inferInstanceAs (Decidable (step (j-i)))

theorem translated (x i j : V) : arc (i + x) (j + x) ↔ arc i j := by
  simp [arc]

theorem free : IsQFree arc 3 := by
  have one : ¬arc 0 0 := by decide +kernel
  have two : ∀ i, arc 0 i → ¬arc i 0 := by decide +kernel
  have three : ∀ i j, arc 0 i → arc i j → ¬arc j 0 := by decide +kernel
  have tr (x i j : V) : arc i j → arc (i - x) (j - x) := by
    simpa only [sub_eq_add_neg] using (translated (-x) i j).mpr
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, e, eq⟩ := h
    change j = i at eq
    subst j
    exact one (by simpa using tr i i i e)
  · obtain ⟨j, e, k, f, eq⟩ := h
    change k = i at eq
    subst k
    exact two (j - i) (by simpa using tr i i j e) (by simpa using tr i j i f)
  · obtain ⟨j, e, k, f, l, g, eq⟩ := h
    change l = i at eq
    subst l
    exact three (j - i) (k - i) (by simpa using tr i i j e)
      (tr i _ _ f) (by simpa using tr i k i g)

theorem complete : ShortReturnComplete arc 3 := by
  have h : ∀ j, arc j 0 ∨ 0 = j ∨ arc 0 j ∨ ∃ k, arc 0 k ∧ arc k j := by
    decide +kernel
  intro i j
  have t (a b) := (translated i a b).mpr
  rcases h (j - i) with e | e | e | ⟨k, f, g⟩
  · exact .inl (by simpa using t _ _ e)
  · exact .inr ⟨0, by decide, by change i = j; simpa using congrArg (· + i) e⟩
  · exact .inr ⟨1, by decide, j, by simpa using t _ _ e, rfl⟩
  exact .inr ⟨2, by decide, k + i, by simpa using t _ _ f, j, by simpa using t _ _ g, rfl⟩

open scoped Fin.CommRing in
private theorem chain {P : V → Prop} {x : V} (px : P x)
    (next : ∀ i, P i → P (i + 1)) (j : V) : P j := by
  have all (n : ℕ) : P (x + (n : V)) := by
    induction n with
    | zero => simpa using px
    | succ n ih => simpa [Nat.cast_succ, ← add_assoc] using next _ ih
  simpa [add_comm] using all (j - x).val

private theorem unit (x : V) : arc x (x + 1) := by
  simpa [add_comm] using (translated x 0 1).mpr (by decide)

theorem strong : StronglyConnected arc := by
  intro i j
  refine chain (P := fun k => ∃ n, hasWalk arc n i k) (x := i) ⟨0, rfl⟩ ?_ j
  rintro k ⟨n, h⟩
  exact ⟨n + 1, hasWalk_append h (show hasWalk arc 1 k (k+1) from ⟨_, unit k, rfl⟩)⟩

private def forced (d k : V) : Prop :=
  k = 0 ∨ k = d ∨ ¬(arc 0 k ↔ arc d k) ∨ ¬(arc k 0 ↔ arc k d)

private instance (d k : V) : Decidable (forced d k) := by unfold forced; infer_instance

set_option maxHeartbeats 2000000 in
private theorem pair : ∀ d : V, d ≠ 0 → d ≠ 31 → ∃ k, forced d k ∧ forced d (k+1) := by
  decide +kernel

private theorem far : ∃ k : V, forced 31 k ∧ k ≠ 0 ∧ k ≠ 31 := by decide +kernel

theorem prime : TiedNeighborhoods.Prime arc := by
  intro S size small a ha out inc
  have close (d k) (h : d + a ∈ S) (f : forced d k) : k + a ∈ S := by
    by_contra no
    have t := (out (d+a) h _ no).symm
    have u := (inc _ no (d+a) h).symm
    rcases f with z | z | p | p
    · exact no (by simpa [z] using ha)
    · exact no (by rw [z]; exact h)
    · exact p ((translated a 0 k).symm.trans (by simpa using t.trans (translated a d k)))
    exact p ((translated a k 0).symm.trans (by simpa using u.trans (translated a k d)))
  obtain ⟨b, hb, ne⟩ := exists_mem_ne (show 1 < S.card from size) a
  have ex : ∃ d, d + a ∈ S ∧ d ≠ 0 ∧ d ≠ 31 := by
    by_cases e : b - a = 31
    · obtain ⟨k, h, p, q⟩ := far
      exact ⟨k, close 31 k (by simpa [← e] using hb) h, p, q⟩
    exact ⟨b-a, by simpa using hb, sub_ne_zero.mpr ne, e⟩
  obtain ⟨d, hd, nz, nf⟩ := ex
  obtain ⟨k, pk, qk⟩ := pair d nz nf
  have all (j) : j ∈ S := by
    refine (chain (P := fun i => i ∈ S ∧ i+1 ∈ S) (x := k + a)
      ⟨close d k hd pk, by simpa only [add_right_comm k a 1] using close d (k+1) hd qk⟩ ?_ j).1
    rintro i ⟨p, q⟩
    refine ⟨q, ?_⟩
    by_contra no
    have f := ((out _ q _ no).trans (out _ p _ no).symm).mp (unit (i+1))
    have bad : ¬arc 0 (1 + 1) := by decide
    apply bad
    exact (translated i _ _).mp (by simpa [add_assoc, add_comm, add_left_comm] using f)
  have eq : S = univ := eq_univ_of_forall all
  simp [eq] at small

end Counter

end
end LeanCH.DirectCapstone.RowTop
