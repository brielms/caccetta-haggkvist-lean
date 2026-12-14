import checkpoints.direct_capstone.DirectCH.DiagonalCharge

/-! # Square diagonals in the strict-drop problem at three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D P H : V → V → Prop} {k i : ℕ}


def ball (D : V → V → Prop) (i : ℕ) (x : V) := closedReachLe D i {x}

def pays (D : V → V → Prop) (B : Finset V) (x : V) :=
  (if ∃ y ∈ B, D x y then (ball D 4 x \ ball D 2 x).card else 0) +
  (if x ∈ B then (ball D 3 x).card + (ball D 4 x).card + 2 else 0)

lemma ball_steps (D : V → V → Prop) (i j : ℕ) (x : V) :
    closedReachLe D i (ball D j x) = ball D (i + j) x := by
  unfold ball
  induction j generalizing i with
  | zero =>
    have eq : closedReachLe D 0 {x} = {x} := by
      ext y
      rw [mem_closedReachLe_iff]
      exact ⟨fun h => h.elim id (by rintro ⟨_,_,_,_,_,_⟩; omega), Or.inl⟩
    rw [eq, Nat.add_zero]
  | succ j ih =>
    rw [← add_steps D j {x}, closedReachLe_closedOut, ih, Nat.add_right_comm i 1 j]
    rfl

lemma price_three (D : V → V → Prop) (B : Finset V) :
    cost D 3 B = ∑ x, pays D B x := by
  have interval : Icc 1 (3 - 1 : ℕ) = {1,2} := by ext; simp; omega
  have empty (i : ℕ) : closedReachLe D i ∅ = (∅ : Finset V) := by
    rw [closedReachLe_biUnion_singleton]; simp
  have first (x) : affected D 3 1 B x ↔ ∃ y ∈ B, D x y := by
    change (∃ y ∈ B, hasWalk D 1 x y) ↔ _
    simp [hasWalk]
  have last (x) : affected D 3 2 B x ↔ x ∈ B := by
    change (∃ y ∈ B, hasWalk D 0 x y) ↔ _
    simp [hasWalk]
  have one (x : V) : toll D 3 1 x = (ball D 4 x \ ball D 2 x).card := by
    simp only [toll, bare, extras, interval, sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)),
      sum_singleton, show 1 < 3 - (1 : ℕ) by decide, ↓reduceIte, add_zero]
    change (closedReachLe D 1 (ball D 2 x) \ closedReachLe D 1 (ball D 1 x)).card +
      (closedReachLe D 2 (ball D 2 x) \ closedReachLe D 2 (ball D 1 x)).card = _
    simp only [ball_steps, show 1 + 2 = (3:ℕ) by decide, show 1 + 1 = (2:ℕ) by decide,
      show 2 + 2 = (4:ℕ) by decide]
    have sub (a b : ℕ) (h : a ≤ b) : ball D a x ⊆ ball D b x := closedReachLe_mono_radius D h _
    have u := card_sdiff_add_card_eq_card (sub 2 3 (by decide))
    have v := card_sdiff_add_card_eq_card (sub 3 4 (by decide))
    have z := card_sdiff_add_card_eq_card (sub 2 4 (by decide))
    omega
  have two (x : V) : toll D 3 2 x = (ball D 3 x).card + (ball D 4 x).card + 2 := by
    simp only [toll, bare, extras, interval, sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)),
      sum_singleton, show ¬ 2 < 3 - (1:ℕ) by decide, ↓reduceIte, empty, sdiff_empty]
    change (closedReachLe D 1 (ball D 2 x)).card + (closedReachLe D 2 (ball D 2 x)).card + 2 = _
    rw [ball_steps,ball_steps]
  simp only [cost, interval, sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)), sum_singleton,
    priceAt, one, two, first, last, pays, sum_add_distrib]

theorem square_bound [Nontrivial V] (hf : IsQFree D 3) {B : Finset V}
    (hit : Cover D 3 B) (drop : Drop D 3) :
    3 * Fintype.card V ≤ ∑ x, pays D B x := by
  have t := obstruction (by decide) hf hit drop
  rw [price_three, budget, show Icc 1 (3 - 1 : ℕ) = {1,2} by ext; simp; omega,
    sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)), sum_singleton] at t
  omega

end
end LeanCH.DirectCapstone.DiagonalRepair
