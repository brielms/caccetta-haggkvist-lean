import checkpoints.direct_capstone.DirectCH.TransitTen

/-! # The transit inequality on four identical blocks detects the sharp weighted degree bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone ArcCore
namespace Transit.Four

def arc (i j : Fin 4) (a : Bool) : Bool := (i == j && a) || (i + 1 == j)

def term (a d : Bool) : ℤ := (if a then 3 else 0) + (if d then 1 else 0) - 1

/-- Keep the five adjacency and equality bits involving one test column. -/
def entry (i j l : Fin 4) (a b c d e : Bool) : ℤ :=
  (if arc i l a then 2 else 0) +
    ((if arc i l a ∧ arc j l b then 2 else 0) -
      (if arc l j c ∧ ¬(arc i l a ∨ l = i ∧ d) then 1 else 0)) +
    (if arc j l b then 1 else 0) + (if j = l ∧ e then 1 else 0) - 1

set_option maxHeartbeats 4500000 in
theorem across : ∀ (i j : Fin 4) (a b c d e : Bool), (a → ¬d) → (b → ¬e) →
    i = j ∨ i + 1 = j →
    term a d + (if i = j then 0 else term b e) ≤ ∑ l, entry i j l a b c d e := by
  decide +kernel

theorem rotated : ∀ (l : Fin 4) (a c d : Bool), (a → ¬d) →
    ∑ i, entry i (i + 1) l a a c d d = 2 * term a d := by
  decide +kernel

variable {n : ℕ} {H : Fin n → Fin n → Prop} [DecidableRel H]

def delta (H : Fin n → Fin n → Prop) [DecidableRel H] (u x : Fin n) : ℝ :=
  term (decide (H u x)) (decide (x = u))

theorem split (free : IsQFree H 3) (i j l : Fin 4) (u v x : Fin n) :
    (rate (c4Blowup H) (i,u) (j,v) (l,x) : ℝ) =
      (entry i j l (decide (H u x)) (decide (H v x)) (decide (H x v))
        (decide (x = u)) (decide (x = v)) : ℝ) := by
  simp only [rate,Int.cast_sub,Int.cast_add,Int.cast_ite,Int.cast_ofNat,Int.cast_one,
    Int.cast_zero,charge_cast (isQFree_c4Blowup free),coef]
  simp [entry,arc,c4Blowup,show v = x ↔ x = v from eq_comm]
  congr!

theorem off (free : IsQFree H 3) (u x : Fin n) :
    decide (H u x) → ¬decide (x = u) := by
  simp
  exact fun h e => isQFree_irrefl (by decide) free u (e ▸ h)

theorem lower (free : IsQFree H 3) (i j : Fin 4) (u v x : Fin n)
    (step : i = j ∨ i + 1 = j) :
    delta H u x + (if i = j then 0 else delta H v x) ≤
      ∑ l, (rate (c4Blowup H) (i,u) (j,v) (l,x) : ℝ) := by
  simp only [split free,delta]
  exact_mod_cast across i j _ _ (decide (H x v)) _ _ (off free u x) (off free v x) step

theorem turn (free : IsQFree H 3) (l : Fin 4) (u x : Fin n) :
    ∑ i, (rate (c4Blowup H) (i,u) (i + 1,u) (l,x) : ℝ) = 2 * delta H u x := by
  simp only [split free,delta]
  exact_mod_cast rotated l _ (decide (H x u)) _ (off free u x)

theorem test (H : Fin n → Fin n → Prop) [DecidableRel H] (w : Fin n → ℝ) (u : Fin n) :
    (∑ x, delta H u x * w x) = 3 * out H w u + w u - ∑ x, w x := by
  simp [delta,term,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,ite_mul,out,mul_sum,mul_ite]

end Transit.Four

end
end LeanCH.DirectCapstone.SquareLift
