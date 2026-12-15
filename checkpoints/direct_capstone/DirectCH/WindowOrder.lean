import checkpoints.direct_capstone.DirectCH.WindowCover

/-! # A circular order with one extra position of reach -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Window

/-- No regularity, saturation or positivity of an equalizer is
assumed. At circumference 3r+2 the last two distances may interact. -/
def Narrow {n : ℕ} (D : Fin n → Fin n → Prop) :=
  ∀ i j, D i j → 3 * (j - i).val ≤ n + 1

section
variable {r : ℕ} {D : Fin (3 * r + 2) → Fin (3 * r + 2) → Prop}

def step (r : ℕ) : Equiv.Perm (Fin (3 * r + 2)) :=
  Equiv.addRight ⟨r + 1,by omega⟩

def base (r : ℕ) (i : Fin (3 * r + 2)) : Finset (Fin (3 * r + 2)) :=
  univ.filter (fun j => 1 ≤ (j-i).val ∧ (j-i).val ≤ r)

private lemma shift_iff (i j : Fin (3 * r + 2)) :
    step r i = j ↔ (j - i).val = r + 1 := by
  change i + (⟨r + 1,by omega⟩ : Fin (3 * r + 2)) = j ↔ _
  rw [add_comm i,← eq_sub_iff_add_eq,eq_comm]
  exact Fin.ext_iff

private lemma dist (i j : Fin (3 * r + 2)) :
    (j - step r i).val = if r + 1 ≤ (j-i).val then (j-i).val - (r + 1)
      else (j-i).val + (2 * r + 1) := by
  let k : Fin (3 * r + 2) := ⟨r + 1,by omega⟩
  change (j - (i + k)).val = _
  rw [sub_add_eq_sub_sub,Fin.val_sub,show k.val = r + 1 from rfl]
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma base_cover (hr : 0 < r) (i j : Fin (3 * r + 2)) :
    mark (base r) j i + mark (base r) j (step r i) + mark (base r) j (step r (step r i)) =
      1 - (if step r i = j then 1 else 0) - if step r (step r i) = j then 1 else 0 := by
  have ht := (j-i).isLt
  have a : j ∈ base r i ↔ 1 ≤ (j-i).val ∧ (j-i).val ≤ r := by simp [base]
  have b : j ∈ base r (step r i) ↔ r + 1 < (j-i).val ∧ (j-i).val ≤ 2 * r + 1 := by
    simp only [base,mem_filter,mem_univ,true_and,dist]
    split <;> omega
  have c : j ∈ base r (step r (step r i)) ↔ (j-i).val = 0 ∨ 2 * r + 2 < (j-i).val := by
    simp only [base,mem_filter,mem_univ,true_and,dist]
    split_ifs <;> omega
  have d : step r (step r i) = j ↔ (j-i).val = 2 * r + 2 := by
    rw [shift_iff,dist]
    split <;> omega
  simp only [mark,a,b,c,d,shift_iff]
  split_ifs <;> norm_num <;> omega

theorem frame_of_narrow (hr : 0 < r) (hf : IsQFree D 3) (h : Narrow D) :
    Frame D (step r) (base r) := by
  refine ⟨base_cover hr,fun j => ?_,fun i j e => ?_⟩
  · simp only [base,mem_filter,mem_univ,true_and,dist,sub_self,Fin.val_zero]
    split_ifs <;> omega
  have le := h i j e
  have ne : (j-i).val ≠ 0 := by
    intro hzero
    have same : j = i := sub_eq_zero.mp (Fin.ext hzero)
    exact TiedNeighborhoods.no_self hf i (same ▸ e)
  simp only [base,mem_filter,mem_univ,true_and,eq_comm (a := j),shift_iff]
  omega

theorem narrow_law [DecidableRel D] (hr : 0 < r) (hf : IsQFree D 3) (h : Narrow D) :
    Law D :=
  (frame_of_narrow hr hf h).law hf

end

end Window

end
end LeanCH.DirectCapstone.SquareLift
