import checkpoints.direct_capstone.DirectCH.RankSlots
import checkpoints.direct_capstone.DirectCH.Obstructions

/-! # A rank inequality forcing a closed walk of prescribed length -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {v : I → ℕ → V}

/-- The x-th row may use any later row's upper bound. -/
def Ceiling (D : V → V → Prop) [DecidableRel D] (e : Equiv.Perm I) (v : I → ℕ → V)
    (m : ℕ) (d : I → ℕ → ℕ) :=
  ∀ i x y, x ≤ y → y < m → miss D e v m i x ≤ d i y

omit [Fintype I] [DecidableEq I] in
private lemma next_list (e : Equiv.Perm I) (i : I) (t : ℕ) :
    (e ^ (t + 1)) i = e ((e ^ t) i) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

omit [Fintype I] [DecidableEq I] in
private lemma short_prefix (ord : Ceiling D e v m d) {i : I} {y : ℕ → ℕ}
    (fits : ∀ t ≤ L, y t < m)
    (step : ∀ t < L, d ((e ^ t) i) (y t) ≤ y (t + 1)) (t : ℕ) (ht : t ≤ L) :
    ∃ z ≤ y t, hasWalk D t (v i (y 0)) (v ((e ^ t) i) z) := by
  induction t with
  | zero =>
    refine ⟨y 0, le_rfl, ?_⟩
    simp [hasWalk]
  | succ t ih =>
    obtain ⟨z, le, path⟩ := ih (by omega)
    have small := (ord _ _ _ le (fits t (by omega))).trans (step t ht)
    obtain ⟨a, ha, za⟩ := exit_below small (fits _ ht)
    refine ⟨a, ha, ?_⟩
    rw [next_list]
    exact hasWalk_append (k := 1) path ⟨_, za, rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem crossing_of_no_return (ord : Ceiling D e v m d) (pos : 0 < L)
    (no : ∀ i, ¬hasWalk D (L + 1) i i) :
    Crossing e m L d (incoming D e v m L) := by
  intro i x _ y start fits last
  by_contra! step
  obtain ⟨z, hz, path⟩ := short_prefix ord fits step (L - 1) (by omega)
  rw [start] at path
  have bound := (ord _ _ _ hz (fits _ (by omega))).trans (step (L - 1) (by omega))
  rw [Nat.sub_add_cancel pos] at bound
  apply last.not_ge
  apply le_trans _ bound
  apply card_le_card
  intro a ha
  obtain ⟨am, ax⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨am, ?_⟩
  intro za
  have ep : e ((e ^ (L - 1)) i) = (e ^ L) i := by
    rw [← next_list, Nat.sub_add_cancel pos]
  rw [ep] at za
  have longer : hasWalk D (L - 1 + 1) (v i x) (v ((e ^ L) i) a) :=
    hasWalk_append (k := 1) path ⟨_, za, rfl⟩
  rw [Nat.sub_add_cancel pos] at longer
  exact no _ (hasWalk_append (k := 1) longer ⟨_, ax, rfl⟩)

theorem profile_bound (ord : Ceiling D e v m d) (pos : 0 < L)
    (cycle : ∀ i, (e ^ (L + 1)) i = i)
    (no : ∀ i, ¬hasWalk D (L + 1) i i) :
    (L + 1) * minus m d + L * (Fintype.card I * m) ≤
      (L + 1) * (L ^ 2 * plus m d) := by
  let b (i : I) (x : ℕ) := min (d i x) m
  have ceil : Ceiling D e v m b :=
    fun i x y le hy => le_min (ord i x y le hy) (miss_cap _ _ _ _ _ _)
  have big : minus m d ≤ minus m b :=
    sum_le_sum fun z _ => Nat.sub_le_sub_left (min_le_left _ _) _
  have small : plus m b ≤ plus m d :=
    sum_le_sum fun z _ => Nat.sub_le_sub_right (min_le_left _ _) _
  have total := totals cycle D v m
  have fit : (∑ z ∈ grid I m, miss D e v m z.1 z.2) ≤ ∑ z ∈ grid I m, b z.1 z.2 :=
    sum_le_sum fun z hz => ceil _ _ _ le_rfl (grid_mem.mp hz)
  have h := (crossing_of_no_return ceil pos no).score (fun _ _ _ => incoming_cap _ _ _ _ _ _ _)
    (fun _ _ _ => min_le_right _ _) pos (by omega)
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ big) _)
    (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)))

theorem closed_walk (ord : Ceiling D e v m d) (pos : 0 < L)
    (cycle : ∀ i, (e ^ (L + 1)) i = i)
    (strict : (L + 1) * (L ^ 2 * plus m d) <
      (L + 1) * minus m d + L * (Fintype.card I * m)) :
    ∃ i, hasWalk D (L + 1) i i := by
  by_contra! no
  exact strict.not_ge (profile_bound ord pos cycle no)

end
end LeanCH.DirectCapstone.RankPath
