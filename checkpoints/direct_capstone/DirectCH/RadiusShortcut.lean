import checkpoints.direct_capstone.DirectCH.Obstructions

/-! # Deleting a set that reaches a common vertex -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortCycle
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q k : ℕ} {w : V → ℝ}
    {H L S T R : Finset V} {i j v : V} {δ : ℝ}

/-- If a row loses an exit in R, give it all exits of v. -/
def shortcut (D : V → V → Prop) (R : Finset V) (v x y : V) : Prop :=
  D x y ∨ (∃ z ∈ R, D x z) ∧ D v y

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma lift_shortcut (back : ∀ z ∈ R, ∃ l ≤ k, hasWalk D l z v)
    {m : ℕ} (walk : hasWalk (shortcut D R v) m i j) :
    hasWalk D m i j ∨
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ m + k + 1 ∧
        b ≤ m ∧ hasWalk D a i v ∧ hasWalk D b v j := by
  induction m generalizing i with
  | zero => exact Or.inl walk
  | succ m ih =>
    obtain ⟨y, step, tail⟩ := walk
    rcases step with step | ⟨⟨z, zr, iz⟩, vy⟩
    · rcases ih tail with old | ⟨a, b, ap, bp, len, bm, first, last⟩
      · exact Or.inl ⟨y, step, old⟩
      exact Or.inr ⟨a+1, b, by omega, bp, by omega, by omega, ⟨y, step, first⟩, last⟩
    obtain ⟨l, lk, path⟩ := back z zr
    have first : hasWalk D (l+1) i v := ⟨z, iz, path⟩
    right
    rcases ih tail with old | ⟨a, b, _, bp, _, bm, _, last⟩
    · exact ⟨l+1, m+1, by omega, by omega, by omega, le_rfl, first, ⟨y, vy, old⟩⟩
    exact ⟨l+1, b, by omega, bp, by omega, by omega, first, last⟩

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
/-- In a closed walk keep the original edges before the first shortcut
and after the last. One walk through v suffices for the entire middle. -/
theorem shortcut_free (hf : IsQFree D q)
    (back : ∀ z ∈ R, ∃ l ≤ k, hasWalk D l z v) :
    IsQFree (shortcut D R v) (q - (k+1)) := by
  intro m mp mq i walk
  rcases lift_shortcut back walk with old | ⟨a, b, ap, bp, len, _, first, last⟩
  · exact hf m mp (by omega) i old
  exact hf (a+b) (by omega) (by omega) i (hasWalk_append first last)

omit [Fintype V] [DecidableEq V] in
lemma sum_le (pw : ∀ x, 0 < w x) (st : S ⊆ T) :
    (∑ j ∈ S, w j) ≤ ∑ j ∈ T, w j :=
  sum_le_sum_of_subset_of_nonneg st (fun j _ _ => (pw j).le)

lemma exits_avoid (hf : IsQFree D q) (kq : k < q)
    (back : ∀ z ∈ R, ∃ l ≤ k, hasWalk D l z v) :
    outN D v ∩ S ⊆ S \ R := by
  intro x hx
  obtain ⟨a, b⟩ := mem_inter.mp hx
  refine mem_sdiff.mpr ⟨b, fun xr => ?_⟩
  obtain ⟨l, lk, path⟩ := back x xr
  exact hf (l+1) (by omega) (by omega) v ⟨x, mem_outN.mp a, path⟩

theorem shortcut_floor [DecidableRel (shortcut D R v)]
    (hf : IsQFree D q) (kq : k < q) (pw : ∀ x, 0 < w x)
    (back : ∀ z ∈ R, ∃ l ≤ k, hasWalk D l z v)
    (dv : 1 ≤ ∑ j ∈ outN D v ∩ S, w j)
    (d1 : δ ≤ 1) (di : δ ≤ ∑ j ∈ outN D i ∩ S, w j) :
    δ ≤ ∑ j ∈ outN (shortcut D R v) i ∩ (S \ R), w j := by
  by_cases hit : ∃ z ∈ R, D i z
  · apply (d1.trans dv).trans
    apply sum_le pw
    intro y a
    exact mem_inter.mpr ⟨mem_outN.mpr (Or.inr ⟨hit, mem_outN.mp (mem_inter.mp a).1⟩),
      exits_avoid hf kq back a⟩
  apply di.trans
  apply sum_le pw
  intro y a
  obtain ⟨b, c⟩ := mem_inter.mp a
  exact mem_inter.mpr ⟨mem_outN.mpr (Or.inl (mem_outN.mp b)),
    mem_sdiff.mpr ⟨c, fun r => hit ⟨y, r, mem_outN.mp b⟩⟩⟩

end
end LeanCH.DirectCapstone.ShortCycle
