import checkpoints.direct_capstone.DirectCH.PoolTotal

/-! # A comparison using only the sizes of common nonneighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]


def widest (D : V → V → Prop) [DecidableRel D] (x y z : V) :=
  max (pool D x y).card (max (pool D y z).card (pool D z x).card)

def combined (D : V → V → Prop) [DecidableRel D] (x y z : V) :=
  (pool D x y).card + (pool D y z).card + (pool D z x).card

/-- A signed allowance. Positive values can pay for deficits elsewhere. -/
def room (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℝ :=
  (2 * (combined D x y z : ℝ) + 3 - (extra D x y z).card) / widest D x y z - 5

/-- The normalized correction from the pair whose denominator was enlarged.
Each common nonneighbor and the opposite vertex contribute at least one. -/
def correction (g k m : ℕ) : ℝ := (1 + (g : ℝ)) / k - (1 + (g : ℝ)) / m

def adjustment (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℝ :=
  correction (extra D x y z).card (pool D x y).card (widest D x y z)

lemma widest_rot (D : V → V → Prop) (x y z : V) [DecidableRel D] :
    widest D x y z = widest D y z x := by unfold widest; omega

variable {x y z : V} {r : ℕ}

private lemma corrected (hz : z ∈ pool D x y) :
    0 ≤ adjustment D x y z ∧
    (numerator D x y z : ℝ) / widest D x y z + adjustment D x y z ≤ credit D x y z := by
  have a : 0 < ((pool D x y).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (pool D x y).Nonempty from ⟨z, hz⟩)
  have b : ((pool D x y).card : ℝ) ≤ widest D x y z := by
    exact_mod_cast (le_max_left _ _ : (pool D x y).card ≤ widest D x y z)
  unfold adjustment correction credit
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) a b), ?_⟩
  have nn : 0 ≤ (numerator D x y z : ℝ) - (1 + (extra D x y z).card) := by
    unfold numerator
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (core D x y).card,
      Nat.cast_nonneg (α := ℝ) (pool D x y ∩ outN D z).card]
  have h := div_le_div_of_nonneg_left nn a b
  rw [sub_div, sub_div] at h
  linarith only [h]

theorem room_le (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (hy : y ∈ holes D x) (hz : z ∈ pool D x y) :
    room D x y z + adjustment D x y z + adjustment D y z x + adjustment D z x y ≤
      margin D x y z := by
  have p := next_pair hy hz
  have u := next_pair p.1 p.2
  have a := (corrected hz).2
  have b := (corrected p.2).2
  have c := (corrected u.2).2
  rw [← widest_rot D x y z] at b
  rw [← widest_rot D y z x, ← widest_rot D x y z] at c
  have num : 2 * combined D x y z + 3 ≤
      numerator D x y z + numerator D y z x + numerator D z x y + (extra D x y z).card := by
    have h := cover D x y z
    unfold blind at h
    have l := card_inter_add_card_sdiff (pool D x y) (outN D z)
    have m := card_inter_add_card_sdiff (pool D y z) (outN D x)
    have n := card_inter_add_card_sdiff (pool D z x) (outN D y)
    have dx := deg x
    have dy := deg y
    have dz := deg z
    unfold numerator combined
    rw [← extra_rot D y z x, ← extra_rot D x y z]
    omega
  have realNum : 2 * (combined D x y z : ℝ) + 3 - (extra D x y z).card ≤
      (numerator D x y z : ℝ) + numerator D y z x + numerator D z x y := by
    rw [sub_le_iff_le_add]
    exact_mod_cast num
  have d := div_le_div_of_nonneg_right realNum (Nat.cast_nonneg (α := ℝ) (widest D x y z))
  rw [add_div, add_div] at d
  unfold room margin
  linarith only [a, b, c, d]

theorem basic_room_le (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (hy : y ∈ holes D x) (hz : z ∈ pool D x y) :
    room D x y z ≤ margin D x y z := by
  have p := next_pair hy hz
  have u := next_pair p.1 p.2
  linarith only [room_le deg size hy hz, (corrected hz).1, (corrected p.2).1, (corrected u.2).1]

end
end LeanCH.DirectCapstone.Forks
