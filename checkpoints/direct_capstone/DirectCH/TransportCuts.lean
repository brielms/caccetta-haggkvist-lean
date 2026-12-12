import checkpoints.direct_capstone.DirectCH.SquareClose

/-! # Weighted expansion pays for ordered functions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {a f : α → ℝ} {b g : β → ℝ}
    {R : α → β → Prop} {r : ℝ}

/-- A lower bound on the mass available across every cut.
The target set may be any superset of the neighbors. -/
def Covers (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    (a : α → ℝ) (b : β → ℝ) (r : ℝ) : Prop :=
  ∀ S ⊆ X, ∀ T ⊆ Y, (∀ i ∈ S, ∀ j ∈ Y, R i j → j ∈ T) →
    r * (∑ i ∈ S, a i) ≤ ∑ j ∈ T, b j

omit [DecidableEq β] in
/-- A finite layer-cake argument. Remove one minimum of f and subtract
its height from the other rows, clipping the prices on the right at zero. -/
theorem Covers.compare (C : Covers R X Y a b r)
    (bn : ∀ j, 0 ≤ b j) (fnn : ∀ i ∈ X, 0 ≤ f i) (gnn : ∀ j, 0 ≤ g j)
    (step : ∀ i ∈ X, ∀ j ∈ Y, R i j → f i ≤ g j) :
    r * (∑ i ∈ X, a i * f i) ≤ ∑ j ∈ Y, b j * g j := by
  classical
  induction X using Finset.strongInductionOn generalizing f g with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with e | ne
    · rw [e, sum_empty, mul_zero]
      exact sum_nonneg fun j _ => mul_nonneg (bn j) (gnn j)
    obtain ⟨i, ix, low⟩ := exists_min_image X f ne
    let T := Y.filter fun j => f i ≤ g j
    have cap := C X Subset.rfl T (filter_subset _ _) fun k km j jm kj =>
      mem_filter.mpr ⟨jm, (low k km).trans (step k km j jm kj)⟩
    let F := fun k => f k - f i
    let G := fun j => max 0 (g j - f i)
    have sub : X.erase i ⊆ X := erase_subset _ _
    have rest : Covers R (X.erase i) Y a b r :=
      fun U us => C U (us.trans sub)
    have ind := ih (X.erase i) (erase_ssubset ix) (f := F) (g := G) rest
      (fun k km => sub_nonneg.mpr (low k (sub km))) (fun _ => le_max_left _ _)
      (fun k km j jm kj => le_max_of_le_right
        (sub_le_sub (step k (sub km) j jm kj) le_rfl))
    have left : (∑ k ∈ X, a k * f k) =
        (∑ k ∈ X.erase i, a k * F k) + (∑ k ∈ X, a k) * f i := by
      have eq := sum_erase_add X (fun k => a k * F k) ix
      have z : F i = 0 := sub_self _
      rw [z, mul_zero, add_zero] at eq
      rw [eq, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by dsimp [F]; ring
    have right : (∑ j ∈ Y, b j * G j) + (∑ j ∈ T, b j) * f i ≤ ∑ j ∈ Y, b j * g j := by
      unfold T
      rw [sum_mul, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      unfold G
      split
      next h => rw [max_eq_right (sub_nonneg.mpr h)]; exact le_of_eq (by ring)
      next h =>
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), mul_zero, zero_add]
        exact mul_nonneg (bn _) (gnn _)
    rw [left, mul_add, ← mul_assoc]
    exact (add_le_add ind (mul_le_mul_of_nonneg_right cap (fnn i ix))).trans right

end
end LeanCH.DirectCapstone.SquareRate
