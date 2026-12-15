import checkpoints.direct_capstone.DirectCH.WindowOrder

/-! # One turn along farthest successors at an arbitrary cutoff -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Turns
open Function
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {n q : ℕ}

/-- A vertex pays one wrap exactly when its chosen successor is
earlier in the displayed order. -/
def wrap (i j : Fin n) : ℕ := if j.val < i.val then 1 else 0

lemma distance (i j : Fin n) :
    (j - i).val + i.val = j.val + wrap i j * n := by
  unfold wrap
  rw [Fin.val_sub]
  split
  · rw [Nat.mod_eq_of_lt (by omega),one_mul]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),zero_mul]
  omega

/-- Count crossings of the cut just before a fixed label k. -/
lemma crosses (i j k : Fin n) (e : Prop) [Decidable e]
    (h : e → 0 < (k - i).val ∧ (k - i).val ≤ (j - i).val) :
    (if e then 1 else 0) + (if k.val ≤ i.val then 1 else 0) ≤
      (if k.val ≤ j.val then 1 else 0) + wrap i j := by
  have h₁ := distance i j
  have h₂ := distance i k
  unfold wrap at *
  by_cases he : e
  · have := h he
    split_ifs at * <;> omega
  split_ifs at * <;> omega

private theorem recurrent [Nonempty V] (f : V → V) :
    ∃ S : Finset V, S.Nonempty ∧ S.image f = S := by
  let candidates := univ.powerset.filter fun s : Finset V => s.Nonempty ∧ s.image f ⊆ s
  have full : univ ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,univ_nonempty,subset_univ _⟩
  obtain ⟨s,hs,best⟩ := exists_min_image candidates Finset.card ⟨_,full⟩
  obtain ⟨ne,sub⟩ := (mem_filter.mp hs).2
  have next : s.image f ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ne.image _,image_mono f sub⟩
  exact ⟨s,ne,eq_of_subset_of_card_le sub (best _ next)⟩

/-- A cycle of farthest choices gives a uniform law on a subset.
The labels can be arbitrary positions on a circle, and the arc
lengths may vary. Only q-step sums along the chosen map are tested. -/
theorem subset [Nonempty V] (pos : V → Fin n) (f : V → V)
    (reach : ∀ i j, D i j →
      0 < (pos j - pos i).val ∧ (pos j - pos i).val ≤ (pos (f i) - pos i).val)
    (short : ∀ i, (∑ k ∈ range q, (pos (f (f^[k] i)) - pos (f^[k] i)).val) < n) :
    ∃ S : Finset V, S.Nonempty ∧
      ∀ j, (if j ∈ S then 1 else 0) + q * (S ∩ inN D j).card ≤ S.card := by
  obtain ⟨S,ne,stable⟩ := recurrent f
  have inj : Set.InjOn f S := card_image_iff.mp (congrArg Finset.card stable)
  have rotate (g : V → ℕ) : (∑ i ∈ S, g (f i)) = ∑ i ∈ S, g i :=
    (sum_image inj).symm.trans (by rw [stable])
  let len i := (pos (f i) - pos i).val
  let turns i := wrap (pos i) (pos (f i))
  have lt : q * (∑ i ∈ S, len i) < S.card * n := by
    have shift (k : ℕ) : (∑ i ∈ S, len (f^[k] i)) = ∑ i ∈ S, len i := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [iterate_succ_apply]
        exact (rotate (fun i => len (f^[k] i))).trans ih
    have h := sum_lt_sum_of_nonempty ne (fun i _ => short i)
    change (∑ i ∈ S, ∑ k ∈ range q, len (f^[k] i)) < _ at h
    rw [sum_comm] at h
    simpa only [shift,sum_const,card_range,smul_eq_mul] using h
  have turn : (∑ i ∈ S, len i) = (∑ i ∈ S, turns i) * n := by
    have total := sum_congr (s₁ := S) rfl fun i _ => distance (pos i) (pos (f i))
    change (∑ i ∈ S, (len i + (pos i).val)) =
      (∑ i ∈ S, ((pos (f i)).val + turns i * n)) at total
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,rotate (fun i => (pos i).val)] at total
    omega
  rw [turn,← mul_assoc] at lt
  have cap : q * (∑ i ∈ S, turns i) < S.card :=
    lt_of_mul_lt_mul_right lt (Nat.zero_le n)
  refine ⟨S,ne,fun j => ?_⟩
  have cut := sum_le_sum (s := S) fun i _ =>
    crosses (pos i) (pos (f i)) (pos j) (D i j) (reach i j)
  rw [sum_add_distrib,sum_add_distrib,rotate (fun i => if (pos j).val ≤ (pos i).val then 1 else 0)]
    at cut
  have count : (∑ i ∈ S, if D i j then 1 else 0) = (S ∩ inN D j).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext i
    simp [mem_inN]
  rw [count] at cut
  have le : (S ∩ inN D j).card ≤ ∑ i ∈ S, turns i := by unfold turns; omega
  have := Nat.mul_le_mul_left q le
  split <;> omega

theorem law [Nonempty V] (pos : V → Fin n) (f : V → V)
    (reach : ∀ i j, D i j →
      0 < (pos j - pos i).val ∧ (pos j - pos i).val ≤ (pos (f i) - pos i).val)
    (short : ∀ i, (∑ k ∈ range 3, (pos (f (f^[k] i)) - pos (f^[k] i)).val) < n) :
    Window.Law D := by
  obtain ⟨S,ne,pays⟩ := subset pos f reach short
  let p i : ℝ := if i ∈ S then 1 else 0
  have mass : ∑ i, p i = (S.card : ℝ) := by simp [p]
  have np : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  refine ⟨fun i => p i / S.card,fun i => div_nonneg (by simp [p]; split <;> norm_num) np.le,
    ?_,fun j => ?_⟩
  · rw [← sum_div,mass,div_self np.ne']
  have bound : p j + 3 * (∑ i ∈ inN D j, p i) ≤ S.card := by
    simp only [p,sum_ite_mem,inter_comm (inN D j),sum_const,nsmul_eq_mul,mul_one]
    split <;> rename_i h <;> have le := pays j <;> simp only [h,ite_true,ite_false] at le <;>
      exact_mod_cast le
  rw [Donor.slack,← sum_div,← mul_div_assoc,sub_nonneg,le_sub_iff_add_le,
      ← add_div,div_le_iff₀ np,one_mul,add_comm]
  exact bound

end Turns

end
end LeanCH.DirectCapstone.SquareLift
