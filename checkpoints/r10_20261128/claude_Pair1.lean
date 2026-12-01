import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import LeanCH.BR.BRq2Ball

/-!
# Pair counting, abstract part (claude, 30 Nov)

Counting core of the coordinator's note `CH-fable-pair-count-20261130.md`, §3 and a sharpened §5.
`R` is any irreflexive, asymmetric relation on a finite set `U` (in the application: `y R x` iff
`dist(y,x) ≤ k - layer(y) + 1`, oriented because `2k ≤ q`).

* `pair_budget`: `Σ inc(x) + 2 Σ |R⁺(x)| = |U|(|U|-1)`, hence with a lower bound `ℓ x ≤ |R⁺(x)|`:
  `Σ inc(x) + 2 Σ (|R⁺(x)| - ℓ x) = |U|(|U|-1) - 2 Σ ℓ`  (= 2B; ordered count, so `Inc = Σ inc / 2`).
* `cap_count`: if moreover every in-set is capped, `|R⁻(x)| + Δ ≤ |U| - 1` (§4), then
  `Σ_x max 0 (Δ - ℓ x) ≤ |U|(|U|-1) - 2 Σ ℓ`.  This replaces the θ / Markov step of §5 and is
  four times stronger in the flat case (`Δ² / 4 ≲ B` instead of `Δ² / 16 ≤ B`).
-/

namespace LeanCH.BR.ClaudePair
open Finset

variable {α : Type*} [DecidableEq α]

/-- Out-set of `x` in `U`. -/
def outR (U : Finset α) (R : α → α → Prop) [DecidableRel R] (x : α) : Finset α :=
  U.filter (fun y => R x y)

/-- In-set of `x` in `U`. -/
def inR (U : Finset α) (R : α → α → Prop) [DecidableRel R] (x : α) : Finset α :=
  U.filter (fun y => R y x)

/-- Vertices of `U` other than `x` that are unrelated to `x` in both directions. -/
def incR (U : Finset α) (R : α → α → Prop) [DecidableRel R] (x : α) : Finset α :=
  U.filter (fun y => y ≠ x ∧ ¬ R x y ∧ ¬ R y x)

variable {U : Finset α} {R : α → α → Prop} [DecidableRel R]

omit [DecidableEq α] in
theorem sum_out_eq_sum_in :
    ∑ x ∈ U, (outR U R x).card = ∑ x ∈ U, (inR U R x).card := by
  simp only [outR, inR, card_filter]
  exact sum_comm

/-- Each vertex splits `U` into itself, its out-set, its in-set and its unrelated set. -/
theorem split_card (irrefl : ∀ x ∈ U, ¬ R x x) (asymm : ∀ x ∈ U, ∀ y ∈ U, R x y → ¬ R y x)
    {x : α} (hx : x ∈ U) :
    (outR U R x).card + (inR U R x).card + (incR U R x).card + 1 = U.card := by
  have one : ∑ y ∈ U, (if y = x then 1 else 0) = 1 := by
    rw [sum_ite_eq' U x (fun _ => (1 : ℕ))]; simp [hx]
  rw [← one, outR, inR, incR, card_filter, card_filter, card_filter, card_eq_sum_ones U,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  symm
  apply sum_congr rfl
  intro y hy
  by_cases e : y = x
  · subst e; simp [irrefl y hy]
  · by_cases a : R x y
    · simp [a, e, asymm x hx y hy a]
    · by_cases b : R y x
      · simp [a, b, e]
      · simp [a, b, e]

/-- **Pair budget** (ordered form): `Σ inc + 2 Σ |R⁺| = |U| (|U| - 1)`. -/
theorem pair_budget (irrefl : ∀ x ∈ U, ¬ R x x) (asymm : ∀ x ∈ U, ∀ y ∈ U, R x y → ¬ R y x) :
    ∑ x ∈ U, (incR U R x).card + 2 * ∑ x ∈ U, (outR U R x).card = U.card * (U.card - 1) := by
  have each : ∀ x ∈ U, (incR U R x).card + (outR U R x).card + (inR U R x).card = U.card - 1 := by
    intro x hx; have := split_card irrefl asymm hx; omega
  have tot : ∑ x ∈ U, ((incR U R x).card + (outR U R x).card + (inR U R x).card)
      = U.card * (U.card - 1) := by
    rw [sum_congr rfl each, sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [sum_add_distrib, sum_add_distrib, ← sum_out_eq_sum_in] at tot
  omega

/-- Budget identity with a lower bound `ℓ` (any sign): `Σ inc + 2 Σ δ = 2B`. -/
theorem pair_budget_delta (irrefl : ∀ x ∈ U, ¬ R x x)
    (asymm : ∀ x ∈ U, ∀ y ∈ U, R x y → ¬ R y x) (ℓ : α → ℤ) :
    (∑ x ∈ U, ((incR U R x).card : ℤ)) + 2 * ∑ x ∈ U, (((outR U R x).card : ℤ) - ℓ x)
      = (U.card : ℤ) * ((U.card : ℤ) - 1) - 2 * ∑ x ∈ U, ℓ x := by
  have h := pair_budget irrefl asymm (U := U) (R := R)
  have h' : ((∑ x ∈ U, (incR U R x).card + 2 * ∑ x ∈ U, (outR U R x).card : ℕ) : ℤ)
      = ((U.card * (U.card - 1) : ℕ) : ℤ) := by rw [h]
  rcases Nat.eq_zero_or_pos U.card with z | p
  · rw [card_eq_zero.mp z]; simp
  push_cast [Nat.cast_sub (show 1 ≤ U.card from p)] at h'
  rw [sum_sub_distrib]
  linarith

/-- **Cap count.** With `ℓ x ≤ |R⁺(x)|` and the in-cap `|R⁻(x)| + Δ ≤ |U| - 1` at every vertex,
`Σ max 0 (Δ - ℓ x) ≤ |U|(|U|-1) - 2 Σ ℓ`. -/
theorem cap_count (irrefl : ∀ x ∈ U, ¬ R x x) (asymm : ∀ x ∈ U, ∀ y ∈ U, R x y → ¬ R y x)
    (ℓ : α → ℤ) (Δ : ℤ) (low : ∀ x ∈ U, ℓ x ≤ (outR U R x).card)
    (cap : ∀ x ∈ U, ((inR U R x).card : ℤ) + Δ ≤ (U.card : ℤ) - 1) :
    ∑ x ∈ U, max 0 (Δ - ℓ x) ≤ (U.card : ℤ) * ((U.card : ℤ) - 1) - 2 * ∑ x ∈ U, ℓ x := by
  rw [← pair_budget_delta irrefl asymm ℓ, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have s := split_card irrefl asymm hx
  have s' : ((outR U R x).card : ℤ) + (inR U R x).card + (incR U R x).card + 1 = U.card := by
    exact_mod_cast s
  have l := low x hx
  have c := cap x hx
  apply max_le <;> linarith


/-! ## §2 in graph terms: the distance relation is oriented when the radii sum to at most `q`. -/

section Graph
open BRq2

theorem ball_oriented {D : CH.Digraph} {V : Finset ℕ} {q a b x y : ℕ} (free : QFree D V q)
    (ne : x ≠ y) (ab : a + b ≤ q) (hx : x ∈ ball D V y a) (hy : y ∈ ball D V x b) : False := by
  obtain ⟨_, i, ia, w1⟩ := mem_ball.mp hx
  obtain ⟨_, j, jb, w2⟩ := mem_ball.mp hy
  have pos : 1 ≤ i + j := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; cases w1; exact absurd rfl ne
    · omega
  exact free y (i + j) pos (by omega) (w1.append w2)

/-- The relation of the note: `y R x` iff `x ≠ y` and `x` is within `ρ y` of `y`. With all radii
`≤ k` and `2k ≤ q` it is irreflexive and asymmetric, so `cap_count` applies to it. -/
theorem ball_relation_asymm {D : CH.Digraph} {V : Finset ℕ} {q k : ℕ} (free : QFree D V q)
    (kq : 2 * k ≤ q) (ρ : ℕ → ℕ) (U : Finset ℕ) (hρ : ∀ y ∈ U, ρ y ≤ k) :
    ∀ x ∈ U, ∀ y ∈ U, (y ≠ x ∧ y ∈ ball D V x (ρ x)) → ¬ (x ≠ y ∧ x ∈ ball D V y (ρ y)) := by
  intro x hx y hy ⟨ne, h1⟩ ⟨_, h2⟩
  exact ball_oriented free ne (by have := hρ x hx; have := hρ y hy; omega) h1 h2

end Graph

end LeanCH.BR.ClaudePair

#print axioms LeanCH.BR.ClaudePair.pair_budget_delta
#print axioms LeanCH.BR.ClaudePair.cap_count
#print axioms LeanCH.BR.ClaudePair.ball_relation_asymm
