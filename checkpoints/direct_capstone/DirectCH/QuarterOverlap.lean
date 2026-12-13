import checkpoints.direct_capstone.DirectCH.QuarterCut

/-! # Many independent triples have two distinct extensions in any regular failure -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

variable {r : ℕ}

theorem double_bound [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r) :
    4 * baseline (Fintype.card V) r + 3 * shared D ≤ 4 * rich D 2 + 12 * loss D r :=
  ((keep_fits hf).bound hf hr deg size).trans (Nat.add_le_add_right (debt_bound deg size) _)

theorem regular_double [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, (outN D i).card = r) (size : Fintype.card V ≤ 3 * r) :
    4 * baseline (Fintype.card V) r + 3 * shared D ≤ 4 * rich D 2 :=
  ((keep_fits hf).exact hf hr deg size).trans (debt_bound (fun i => (deg i).ge) size)

/-- The only pairs at which the full payments can fail are those
with two missing partners of one vertex among the positive entries. -/
def LocalTest (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x, ∀ y ∈ holes D x, within D x y ∨ gapsOne D (candidates D x y)

lemma local_debt (test : LocalTest D) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) : debt D (keep D) = 0 := by
  have same (x y z) (hy : y ∈ holes D x) (hz : z ∈ pool D x y) :
      keep D x y z = pay D x y z := by
    by_cases p : 0 < pay D x y z
    · rcases test x y hy with a | b
      · simp [keep, a]
      simp [keep, b z (mem_filter.mpr ⟨hz, p⟩)]
    simp [keep, Nat.eq_zero_of_not_pos p]
  have flip {u v : V} (g : v ∈ holes D u) : u ∈ holes D v := by
    obtain ⟨_, ne, a, b⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_univ _, ne.symm, b, a⟩
  unfold debt volume
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
  dsimp only
  split
  · next h =>
      simp only [tri, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h
      obtain ⟨l, b⟩ := mem_inter.mp h.2
      rw [same x y z h.1 h.2, same y z x b (mem_inter.mpr ⟨flip h.1, flip l⟩),
        same z x y (flip l) (mem_inter.mpr ⟨flip b, h.1⟩)]
      exact Nat.sub_eq_zero_of_le (paid_in_full deg size x y z)
  rfl

/-- Independent four-sets may overlap arbitrarily in pairs, but here
they cannot have a whole triple in common. -/
def UniqueExtension (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x, ∀ y ∈ holes D x, gapsOne D (pool D x y)

lemma UniqueExtension.localTest (h : UniqueExtension D) : LocalTest D :=
  fun x y hy => Or.inr ((h x y hy).subset (filter_subset _ _))

theorem overlap [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (good : ∀ i, r < (outN D i).card →
      2 * Fintype.card V ≤ 3 * r + (outN D i).card + 3 + 2 * (inN D i).card) :
    ¬ LocalTest D := by
  intro test
  have small : loss D r = 0 := by
    apply sum_eq_zero
    intro i _
    rcases (deg i).eq_or_lt with e | l
    · rw [e, Nat.sub_self, zero_mul]
    rw [Nat.sub_eq_zero_of_le (good i l), mul_zero]
  have b := (keep_fits hf).bound hf hr deg size
  rw [local_debt test deg size, small] at b
  have hp : 0 < baseline (Fintype.card V) r := by
    have := Fintype.card_pos (α := V)
    unfold baseline
    positivity
  omega

end
end LeanCH.DirectCapstone.Forks
