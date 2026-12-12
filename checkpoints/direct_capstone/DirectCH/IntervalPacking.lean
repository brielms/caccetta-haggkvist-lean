import checkpoints.direct_capstone.DirectCH.NonedgeCirculant

/-! # Packing outgoing intervals away from the pivot

Use the middle q − 2 intervals first. These lie entirely in the nonneighbors
of the pivot. The last two intervals use shifts zero and (q − 1)r.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy
open Finset
noncomputable section

variable {q r n : ℕ}

private def index (a : Fin q) : ℕ :=
  if a.val = q - 1 then q - 1 else if a.val = q - 2 then 0 else a.val + 1

private lemma index_lt (a : Fin q) : index a < q := by
  unfold index
  split_ifs <;> omega

private lemma index_injective (hq : 3 ≤ q) : Function.Injective (@index q) := by
  intro a b eq
  apply Fin.ext
  unfold index at eq
  split_ifs at eq <;> omega

private def translate [NeZero n] (hn : q * r + 1 ≤ n) (a : Fin q) : Equiv.Perm (Fin n) :=
  Equiv.addRight ⟨index a * r, by
    have := Nat.mul_le_mul_right r (index_lt a).le
    omega⟩

private lemma arc [NeZero n] (r : ℕ) (i j : Fin n) :
    intervalCirculant n r i j ↔ 1 ≤ (j - i).val ∧ (j - i).val ≤ r := by
  rw [Fin.val_sub, show n - i.val + j.val = j.val + n - i.val by omega]
  rfl

private lemma bounds [NeZero n] (hn : q * r + 1 ≤ n) (a : Fin q) (i j : Fin n)
    (h : j ∈ outN (intervalCirculant n r) (translate hn a i)) :
    index a * r < (j - i).val ∧ (j - i).val ≤ (index a + 1) * r := by
  let k : Fin n := ⟨index a * r, by
    have := Nat.mul_le_mul_right r (index_lt a).le
    omega⟩
  have hk : k.val = index a * r := rfl
  have hk' : (index a + 1) * r = k.val + r := by rw [hk]; ring
  have limit : (index a + 1) * r ≤ q * r := Nat.mul_le_mul_right r (index_lt a)
  rw [mem_outN, arc] at h
  change 1 ≤ (j - (i + k)).val ∧ (j - (i + k)).val ≤ r at h
  rw [sub_add_eq_sub_sub, Fin.val_sub] at h
  by_cases lo : k.val ≤ (j - i).val
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- The q permutations give disjoint outgoing rows missing the pivot.
The first q − 2 rows contain only nonneighbors of the pivot. -/
theorem interval_pack (hq : 3 ≤ q) (hn : q * r + 1 ≤ n) [NeZero n] :
    ∃ p : Fin q → Equiv.Perm (Fin n),
      (∀ i, Pairwise fun a b =>
        Disjoint (outN (intervalCirculant n r) (p a i))
          (outN (intervalCirculant n r) (p b i))) ∧
      (∀ i a, i ∉ outN (intervalCirculant n r) (p a i)) ∧
      (∀ i (a : Fin (q - 2)) (j : Fin n),
        j ∈ outN (intervalCirculant n r) (p (a.castLE (show q - 2 ≤ q by omega)) i) →
        (i ≠ j ∧ ¬ intervalCirculant n r i j ∧ ¬ intervalCirculant n r j i)) := by
  refine ⟨translate hn, ?_, ?_, ?_⟩
  · intro i a b ne
    apply disjoint_left.mpr
    intro j ha hb
    obtain ⟨al, au⟩ := bounds hn a i j ha
    obtain ⟨bl, bu⟩ := bounds hn b i j hb
    have diff : index a ≠ index b := fun h => ne (index_injective hq h)
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact bl.not_ge (au.trans (Nat.mul_le_mul_right r lt))
    exact al.not_ge (bu.trans (Nat.mul_le_mul_right r gt))
  · intro i a h
    have lo := (bounds hn a i i h).1
    simp at lo
  intro i a j h
  let b : Fin q := a.castLE (show q - 2 ≤ q by omega)
  obtain ⟨lo, hi⟩ := bounds hn b i j h
  have hb : index b = a.val + 1 := by
    have eq : b.val = a.val := rfl
    unfold index
    split_ifs <;> omega
  have left : r < (j - i).val := by
    have := Nat.mul_le_mul_right r (show 1 ≤ index b by omega)
    omega
  have right : (j - i).val + r < n := by
    have := Nat.mul_le_mul_right r (show index b + 1 + 1 ≤ q by omega)
    rw [Nat.succ_mul] at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst j
    simp at left
  · rw [arc]
    omega
  rw [arc, ← neg_sub j i, ← zero_sub, Fin.val_sub, Fin.val_zero, Nat.add_zero,
    Nat.mod_eq_of_lt (by omega)]
  omega

end
end LeanCH.DirectCapstone.NonedgeEnergy
