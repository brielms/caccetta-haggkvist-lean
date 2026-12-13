import checkpoints.direct_capstone.DirectCH.WheelPack

/-! # An ordered counting bound from two successive internal degrees -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

private def tri (x : ℕ) := x * (x + 1)

private lemma drop_tri (x m : ℕ) :
    tri (x - (m + 1)) + 2 * (x - m) = tri (x - m) := by
  rw [← Nat.sub_sub]
  cases x - m <;> simp [tri]; ring

private lemma tri_mono {x y : ℕ} (h : x ≤ y) : tri x ≤ tri y :=
  Nat.mul_le_mul h (Nat.succ_le_succ h)

/-- The bound at the next position follows from the previous sum bound
and from the cumulative loss forced by a step with a large value t. -/
private lemma next_sum {m t s : ℕ} (half : 2 * t ≤ m)
    (ih : 9 * s + 2 * m ≤ 2 * m * m)
    (cost : 4 * s + m + tri (3 * t - m) ≤ m * m) :
    9 * (s + t) + 2 * (m + 1) ≤ 2 * (m + 1) * (m + 1) := by
  by_cases small : 9 * t ≤ 4 * m
  · nlinarith only [ih, small]
  have l : m ≤ 3 * t := by omega
  have e : tri (3 * t - m) + 6 * t * m + m = 9 * t * t + m * m + 3 * t := by
    have sub : 3 * t - m + m = 3 * t := by omega
    unfold tri
    nlinarith only [congrArg (fun z : ℕ => z * z) sub, sub,
      congrArg (fun z : ℕ => 2 * z * m) sub]
  have h : 54 * t * m ≤ 81 * t * t + 8 * m * m := by
    have a : 4 * m ≤ 9 * t := by omega
    have b : 2 * m ≤ 9 * t := by omega
    nlinarith only [Nat.mul_le_mul_right (9 * t - 2 * m) a,
      Nat.sub_add_cancel b, congrArg (fun z : ℕ => 4 * m * z) (Nat.sub_add_cancel b),
      congrArg (fun z : ℕ => 9 * t * z) (Nat.sub_add_cancel b)]
  nlinarith only [cost, e, h, half]

variable {V : Type*} [DecidableEq V] {D t : V → ℕ} {P : Finset V}

private def count (D : V → ℕ) (P : Finset V) (p : ℕ) :=
  (P.filter fun y => p ≤ D y).card

private structure State (D t : V → ℕ) (P : Finset V) : Prop where
  sparse : ∀ p, count D P p ≤ P.card - p
  bank : ∀ p, 4 * (∑ i ∈ P, t i) + P.card + tri (2 * p + count D P p - P.card) ≤
    P.card * P.card + tri (2 * p - P.card)
  total : 9 * (∑ i ∈ P, t i) + 2 * P.card ≤ 2 * P.card * P.card

private lemma append_step {x : V} (st : State D t P) (off : x ∉ P)
    (level : t x ≤ D x) (many : D x ≤ count D P (t x)) : State D t (insert x P) := by
  have l := many.trans (st.sparse _)
  have h : t x + D x ≤ P.card := by omega
  have half : 2 * t x ≤ P.card := by omega
  have update (p : ℕ) : count D (insert x P) p =
      if p ≤ D x then count D P p + 1 else count D P p := by
    unfold count
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [off])]
    rfl
  constructor
  · intro p
    rw [update, card_insert_of_notMem off]
    have := st.sparse p
    split <;> omega
  · intro p
    rw [update, sum_insert off, card_insert_of_notMem off]
    have old := st.bank p
    have a := drop_tri (2 * p) P.card
    have b := drop_tri (2 * p + count D P p) P.card
    rw [show (P.card + 1) * (P.card + 1) = P.card * P.card + 2 * P.card + 1 by ring]
    split
    · rw [← add_assoc (2 * p), Nat.add_sub_add_right]
      omega
    omega
  rw [sum_insert off, add_comm (t x), card_insert_of_notMem off]
  apply next_sum half st.total
  have u := st.bank (t x)
  rw [Nat.sub_eq_zero_of_le half, show tri 0 = 0 by rfl, add_zero] at u
  exact le_trans (Nat.add_le_add_left (tri_mono (show 3 * t x - P.card ≤
    2 * t x + count D P (t x) - P.card by omega)) _) u

/-- Each nonempty remainder can expose one vertex x with at least D x
earlier vertices of level at least t x. -/
theorem ordered_sum {A : Finset V} (level : ∀ x ∈ A, t x ≤ D x)
    (step : ∀ P ⊆ A, P ≠ A → ∃ x ∈ A \ P, D x ≤ (P.filter fun y => t x ≤ D y).card) :
    9 * (∑ i ∈ A, t i) + 2 * A.card ≤ 2 * A.card * A.card := by
  classical
  let F := A.powerset.filter (State D t)
  have empty : State D t ∅ := by constructor <;> simp [count]
  obtain ⟨P, hp, best⟩ := exists_max_image F Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), empty⟩⟩
  obtain ⟨h, st⟩ := mem_filter.mp hp
  have sub := mem_powerset.mp h
  by_cases eq : P = A
  · exact eq ▸ st.total
  obtain ⟨x, hx, good⟩ := step P sub eq
  obtain ⟨xA, off⟩ := mem_sdiff.mp hx
  have too := best _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xA sub),
    append_step st off (level x xA) good⟩)
  rw [card_insert_of_notMem off] at too
  omega

end
end LeanCH.DirectCapstone.RankOrder
