import checkpoints.direct_capstone.DirectCH.RestorePrices

/-! # Finding the largest usable set of deletions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Restore
open Finset UnitLoads Skew RowChoice Tangent
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {T : Finset V}

/-- All row inequalities are tested on the original graph.
Only the aggregate budgets change as indices are removed. -/
def Ready (D : V → V → Prop) [DecidableRel D] (T : Finset V) (i : V) : Prop :=
  ∃ z : V → ℝ, Child (game D 0) i z ∧ Child (game D 1) i z ∧
    (∑ j ∈ T, (game D 0 *ᵥ z) j) < 0 ∧ (∑ j ∈ T, (game D 1 *ᵥ z) j) ≤ 0

def keep (D : V → V → Prop) [DecidableRel D] (T : Finset V) : Finset V := by
  classical
  exact T.filter (Ready D T)

lemma mem_keep {i : V} : i ∈ keep D T ↔ i ∈ T ∧ Ready D T i := by
  classical
  exact mem_filter

lemma shrink (D : V → V → Prop) [DecidableRel D] (T : Finset V) : keep D T ⊆ T :=
  fun _ h => (mem_keep.mp h).1

lemma monotone {S : Finset V} (sub : S ⊆ T) : keep D S ⊆ keep D T := by
  intro i hi
  obtain ⟨ins, z, a, b, c, d⟩ := mem_keep.mp hi
  have le (M : Matrix V V ℝ) (h : Child M i z) :
      (∑ j ∈ T, (M *ᵥ z) j) ≤ ∑ j ∈ S, (M *ᵥ z) j :=
    sum_le_sum_of_subset_of_nonpos sub fun j _ hj =>
      h.2 j (fun e => hj (e.symm ▸ ins))
  exact mem_keep.mpr ⟨sub ins, z, a, b, (le _ a).trans_lt c, (le _ b).trans d⟩

def rounds (D : V → V → Prop) [DecidableRel D] : ℕ → Finset V
  | 0 => univ
  | n + 1 => keep D (rounds D n)

def pool (D : V → V → Prop) [DecidableRel D] : Finset V :=
  rounds D (Fintype.card V)

lemma persistent (h : T ⊆ keep D T) (n : ℕ) : T ⊆ rounds D n := by
  induction n with
  | zero => exact subset_univ _
  | succ n ih => exact h.trans (monotone ih)

theorem stable (D : V → V → Prop) [DecidableRel D] : keep D (pool D) = pool D := by
  have step (n : ℕ) : keep D (rounds D n) ≠ rounds D n →
      (rounds D n).card + n < Fintype.card V + 1 := by
    induction n with
    | zero => simp [rounds]
    | succ n ih =>
      intro h
      have prior : keep D (rounds D n) ≠ rounds D n := by
        intro eq
        apply h
        rw [rounds, eq, eq]
      have lt := card_lt_card (show rounds D (n+1) ⊂ rounds D n from
        ⟨shrink _ _, fun sub => prior (Subset.antisymm (shrink _ _) sub)⟩)
      have old := ih prior
      omega
  unfold pool
  by_contra ne
  have bound := step _ ne
  have empty := card_eq_zero.mp (show (rounds D (Fintype.card V)).card = 0 by omega)
  exact ne (Subset.antisymm (shrink _ _) (by rw [empty]; exact empty_subset _))

theorem Family.subset_pool {p : T → V → ℝ} (L : Family D T p) : T ⊆ pool D := by
  refine persistent (fun i hi => mem_keep.mpr ⟨hi, ?_⟩) _
  let k : T := ⟨i, hi⟩
  refine ⟨p k, L.base k, L.endpt k, ?_, ?_⟩
  · simpa only [← Finset.sum_attach T, attach_eq_univ] using L.strict k
  · simpa only [← Finset.sum_attach T, attach_eq_univ] using L.weak k

theorem pool_iff (D : V → V → Prop) [DecidableRel D] :
    (pool D).Nonempty ↔ ∃ (S : Finset V) (p : S → V → ℝ), Family D S p := by
  constructor
  · intro h
    have per (i : pool D) : Ready D (pool D) i :=
      (mem_keep.mp (show i.val ∈ keep D (pool D) by rw [stable]; exact i.property)).2
    unfold Ready at per
    choose p a b c d using per
    refine ⟨_, p, h, a, b, fun i => ?_, fun i => ?_⟩
    · simpa only [← Finset.sum_attach (pool D), attach_eq_univ] using c i
    · simpa only [← Finset.sum_attach (pool D), attach_eq_univ] using d i
  rintro ⟨S, p, L⟩
  exact L.active.mono L.subset_pool

end
end LeanCH.DirectCapstone.Restore
