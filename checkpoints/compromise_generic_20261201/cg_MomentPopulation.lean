import checkpoints.compromise_generic_20261201.cg_PairMoment
import checkpoints.compromise_generic_20261201.cg_MomentScore
import checkpoints.compromise_generic_20261201.cg_BudgetSample

namespace CH.CompromiseGeneric.PairMoment
open Finset
open CH.CompromiseEleven.Flags (mode reverse_mode)

variable {V : Type*} [DecidableEq V]

theorem dot_nonneg (S : Finset V) (key : V → ℕ) (fs : Factors) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S.erase x, (dot fs (key x) (key x) +
      ((S.card-1 : ℕ) : ℤ)*dot fs (key x) (key y)) := by
  induction fs with
  | nil => simp [dot]
  | cons head tail ih =>
    obtain ⟨scale,w⟩ := head
    have split (x y : V) : dot ((scale,w)::tail) (key x) (key x) +
        ((S.card-1 : ℕ) : ℤ)*dot ((scale,w)::tail) (key x) (key y) =
        (scale : ℤ)*((w (key x))^2+((S.card-1 : ℕ) : ℤ)*w (key x)*w (key y)) +
        (dot tail (key x) (key x) + ((S.card-1 : ℕ) : ℤ)*dot tail (key x) (key y)) := by
      simp only [dot]; ring
    simp_rw [split,sum_add_distrib,← mul_sum]
    simp_rw [sum_add_distrib,← mul_sum] at ih
    exact add_nonneg (mul_nonneg (by positivity) (ordered_square_nonneg S (fun x => w (key x)))) ih

variable {adj : V → V → Prop} [DecidableRel adj]

def point (m : ℕ) (gram : Gram) (col : V → ℕ) (u v x y : V) : ℤ :=
  let p := pairCode (col u) (col v) (mode adj u v)
  let key := fun a => extCode (col a) (mode adj u a) (mode adj v a)
  gram p (key x) (key x) + (m : ℤ) * gram p (key x) (key y)

def observed (m : ℕ) (gram : Gram) (col : V → ℕ) (T : Finset V) : ℤ :=
  ∑ y ∈ T, ∑ x ∈ T.erase y, ∑ u ∈ (T.erase y).erase x, ∑ v ∈ ((T.erase y).erase x).erase u,
    point (adj := adj) m gram col u v x y

theorem observed_nonneg (B : Finset V) (factors : ℕ → Factors) (col : V → ℕ) :
    0 ≤ ∑ T ∈ B.powersetCard 4, observed (adj := adj) (B.card-3) (fun p => dot (factors p)) col T := by
  apply lift_two
  intro P hP u _ v _
  have h := mem_powersetCard.mp hP
  have m : (B \ P).card - 1 = B.card - 3 := by rw [card_sdiff_of_subset h.1,h.2]; omega
  unfold point
  rw [← m]
  exact dot_nonneg _ _ _

set_option maxHeartbeats 1500000 in
theorem observed_four (di : ∀ u v, adj u v → ¬adj v u) (m : ℕ) (gram : Gram) (col : V → ℕ)
    (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    observed (adj := adj) m gram col {a,b,c,d} =
      squareScore m gram (col a) (col b) (col c) (col d)
        (mode adj a b) (mode adj a c) (mode adj a d) (mode adj b c) (mode adj b d) (mode adj c d) := by
  simp [observed,point,squareScore,pairScore,ab,ac,ad,bc,bd,cd,erase_insert_of_ne,reverse_mode di,
    mul_add]
  abel

end CH.CompromiseGeneric.PairMoment
