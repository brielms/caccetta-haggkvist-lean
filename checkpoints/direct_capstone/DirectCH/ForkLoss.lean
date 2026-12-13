import checkpoints.direct_capstone.DirectCH.ForkOrders

/-! # Excess outdegree and the cost of low indegrees -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

/-- An excess exit is charged only at a vertex whose indegree is low. -/
def loss (D : V → V → Prop) [DecidableRel D] (r : ℕ) :=
  ∑ i, ((outN D i).card - r) *
    (2 * Fintype.card V - (3 * r + (outN D i).card + 3 + 2 * (inN D i).card))

def baseline (n r : ℕ) := n * (3 * r - n + 1) * (3 * r - n + 2)

private lemma row {n d e r : ℕ} (hn : 2 ≤ n) (hr : 0 < r) (lo : r ≤ d) :
    r * (r - 1) + 2 * r * e + 2 * r * r + 2 * (n - 2) * d ≤
      d * (d - 1) + 2 * d * e + (d - r) * (2 * n - (3 * r + d + 3 + 2 * e)) +
        2 * r * d + 2 * (n - 2) * r := by
  let u := 2 * n - (3 * r + d + 3 + 2 * e)
  have eq : 2 * n ≤ 3 * r + d + 3 + 2 * e + u := by unfold u; omega
  have t := Nat.mul_le_mul_left (d - r) eq
  change _ ≤ d * (d - 1) + 2 * d * e + (d - r) * u + _ + _
  zify [hn, hr, lo, show 1 ≤ d by omega] at t ⊢
  linarith only [t]

variable {r : ℕ}

theorem balance [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r) :
    3 * forks D + baseline (Fintype.card V) r ≤ triples D + 3 * loss D r := by
  have pos : 2 ≤ Fintype.card V := by
    obtain ⟨i⟩ := ‹Nonempty V›
    have a := card_lt_univ_of_notMem (s := outN D i)
      (fun h => isQFree_irrefl (by decide) hf i (mem_outN.mp h))
    have := deg i
    omega
  have avg := sum_le_sum (s := univ) fun i _ => row (e := (inN D i).card) pos hr (deg i)
  have all : ∑ i, (outN D i).card = ArcBalls.size D := rfl
  have g := formula hf
  simp only [sum_add_distrib, ← mul_sum, ArcBalls.count_in, all, sum_const,
    smul_eq_mul, card_univ] at avg g
  have arithmetic : baseline (Fintype.card V) r + 6 * Fintype.card V * r * (Fintype.card V - 2) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) +
        3 * Fintype.card V * (r * (r - 1) + 2 * r * r) := by
    unfold baseline
    zify [size, pos, hr, show 1 ≤ Fintype.card V by omega]
    ring
  unfold loss
  linarith only [avg, g, arithmetic]

/-- This uses all original arcs, with no regularization. -/
theorem richness [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r) :
    2 * baseline (Fintype.card V) r + 3 * reserve D r ≤
      2 * rich D 1 + 6 * loss D r := by
  linarith only [balance hf hr deg size, orders hf deg size]

/-- For each pair of nonneighbors, its common nonneighbors are
pairwise adjacent. This is exactly the exclusion of independent fours. -/
def NoFour (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x, ∀ y ∈ holes D x, ∀ z ∈ pool D x y, extra D x y z = ∅

theorem zero_of_noFour (h : NoFour D) : rich D 1 = 0 := by
  unfold rich volume
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  apply sum_eq_zero
  intro z _
  dsimp only
  split
  · next bad =>
      obtain ⟨a, b⟩ := bad
      simp only [tri, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at a
      rw [h x y a.1 z a.2, card_empty] at b
      omega
  rfl

theorem independent_four [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (good : ∀ i, r < (outN D i).card →
      2 * Fintype.card V ≤ 3 * r + (outN D i).card + 3 + 2 * (inN D i).card) :
    ¬ NoFour D := by
  intro no
  have small : loss D r = 0 := by
    apply sum_eq_zero
    intro i _
    rcases (deg i).eq_or_lt with e | l
    · rw [e, Nat.sub_self, zero_mul]
    rw [Nat.sub_eq_zero_of_le (good i l), mul_zero]
  have count := richness hf hr deg size
  rw [small, zero_of_noFour no] at count
  have hp : 0 < baseline (Fintype.card V) r := by
    have h := Fintype.card_pos (α := V)
    unfold baseline
    positivity
  omega

end
end LeanCH.DirectCapstone.Forks
