import checkpoints.direct_capstone.DirectCH.EnergyDescent
import checkpoints.direct_capstone.DirectCH.NonedgeSPN

/-! # The ten-vertex obstruction admits signed descent

The unrestricted shift in the nonedge-only SPN problem fails on this
graph. The corrected scalar test holds at every shift. The first
direction has zero shift and two negative coordinates. It leaves only
the vertices numbered 2 through 9 or 2 through 6 to check.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy
open Finset
noncomputable section

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : V → V → Prop} [DecidableRel D]
    {G : W → W → Prop} [DecidableRel G]

/-- At cutoff three, it suffices to give integral inequalities with
no division. Only the total payment is then divided by three. -/
theorem safe_three_int (d v : V → ℤ)
    (data : ((0 < ∑ i, v i) ∨ (∃ i, 0 < d i)) ∧
      (∀ i, 0 ≤ v i) ∧
      (∀ i, v i + 3 * (∑ j ∈ outN D i, d j) ≤ ∑ j, v j) ∧
      (∀ j, (∑ i ∈ inN D j, v i) ≤ ∑ i ∈ noneAt D j, d i))
    (faces : ∀ i, 0 < d i → ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → x i = 0 →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ clipped 3 D x t) :
    Safe 3 D := by
  have dir : Direction 3 D (fun i => d i) (fun i => v i) ((∑ i, (v i : ℝ)) / 3) := by
    constructor
    · rcases data.1 with h | ⟨i, hi⟩
      · exact Or.inl (div_pos (by exact_mod_cast h) (by norm_num))
      right
      exact ⟨i, by exact_mod_cast hi⟩
    · intro i
      exact_mod_cast data.2.1 i
    · push_cast
      ring
    · intro i
      have h : (v i : ℝ) + 3 * (∑ j ∈ outN D i, (d j : ℝ)) ≤ ∑ j, (v j : ℝ) := by
        exact_mod_cast data.2.2.1 i
      push_cast
      linarith only [h]
    · intro j
      exact_mod_cast data.2.2.2 j
  exact dir.eliminate le_rfl (fun i hp => faces i (by exact_mod_cast hp))

/-- Transfer an integer amount at each smaller row to a single larger
row. Nonnegativity and containment are the only requirements on the
individual transfers. -/
theorem safe_three_transfer (d v u : V → ℤ) (a : V)
    (data : ((0 < ∑ i, v i) ∨ (∃ i, 0 < d i)) ∧
      (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ u i) ∧
      (∀ i, 0 < u i → ∀ k, D i k → D a k) ∧
      (∀ i, v i + 3 * (∑ j ∈ outN D i, d j) + u i ≤
        (∑ j, v j) + if i = a then ∑ j, u j else 0) ∧
      (∀ j, (∑ i ∈ inN D j, v i) ≤ ∑ i ∈ noneAt D j, d i))
    (faces : ∀ i, 0 < d i → ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → x i = 0 →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ clipped 3 D x t) :
    Safe 3 D := by
  let r := (∑ i, (v i : ℝ)) / 3
  have cert : Motion 3 D (fun i => d i) r := by
    apply motion_of_order (v := fun i => (v i : ℝ))
    · rcases data.1 with h | ⟨i, hi⟩
      · exact Or.inl (div_pos (by exact_mod_cast h) (by norm_num))
      exact Or.inr ⟨i, by exact_mod_cast hi⟩
    · intro i
      exact_mod_cast data.2.1 i
    · unfold r
      push_cast
      ring
    · intro z hz order
      have cmp (i) : (u i : ℝ) * z a ≤ (u i : ℝ) * z i := by
        rcases (data.2.2.1 i).eq_or_lt with zero | pos
        · simp [← zero]
        exact mul_le_mul_of_nonneg_left (order _ _ (data.2.2.2.1 i pos))
          (by exact_mod_cast pos.le)
      have row (i) : (v i : ℝ) * z i + (u i : ℝ) * z i ≤
          3 * (r - ∑ j ∈ outN D i, (d j : ℝ)) * z i +
            if i = a then (∑ j, (u j : ℝ)) * z i else 0 := by
        have h := data.2.2.2.2.1 i
        have b : (v i : ℝ) + 3 * (∑ j ∈ outN D i, (d j : ℝ)) + (u i : ℝ) ≤
            (∑ j, (v j : ℝ)) + if i = a then ∑ j, (u j : ℝ) else 0 := by
          split_ifs at h ⊢ <;> exact_mod_cast h
        unfold r
        have l := mul_le_mul_of_nonneg_right b (hz i)
        split_ifs at l ⊢ <;> linarith only [l]
      have c := sum_le_sum (s := univ) fun i _ => cmp i
      have h := sum_le_sum (s := univ) fun i _ => row i
      rw [← sum_mul] at c
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ a)] at h
      norm_num
      linarith only [h, c]
    intro j
    exact_mod_cast data.2.2.2.2.2 j
  exact cert.eliminate le_rfl (fun i hp => faces i (by exact_mod_cast hp))

namespace Faces

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
def Fits (D : V → V → Prop) (G : W → W → Prop) (f : W → V) (a : V) : Prop :=
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, G i j ↔ D (f i) (f j)) ∧
    ∀ i j, D (f i) j → j ≠ a → ∃ k, f k = j

lemma via {f : W → V} {a : V} (good : Safe 3 G) (fit : Fits D G f a)
    {x : V → ℝ} (hx : ∀ j, 0 ≤ x j) (ha : x a = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ clipped 3 D x t := by
  apply (good (fun i => x (f i)) (fun i => hx _) _ ht).trans
  apply restrict_le le_rfl f (fun _ _ => fit.1 _ _) fit.2.1
  · exact hx
  intro i j e pos
  exact fit.2.2 i j e (fun eq => pos.ne (by rw [eq, ha]))

lemma last {a : V} (h : ∃ i, ∀ j, D i j → j = a)
    {x : V → ℝ} (hx : ∀ j, 0 ≤ x j) (ha : x a = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ clipped 3 D x t := by
  obtain ⟨i, hi⟩ := h
  have row : (∑ j ∈ outN D i, x j) = 0 :=
    sum_eq_zero fun j hj => (congrArg x (hi j (mem_outN.mp hj))).trans ha
  have one := single_le_sum (s := univ)
    (f := fun k => max (t - ∑ j ∈ outN D k, x j) 0 ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [row, sub_zero, max_eq_left ht] at one
  unfold clipped
  rw [missing_eq]
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr one))
    (sum_nonneg fun j _ => mul_nonneg (hx j) (sum_nonneg fun k _ => hx k))

end Faces

namespace Ten
open Faces

set_option maxHeartbeats 1600000

private def idx {n : ℕ} (i : Fin n) : Fin 10 := ⟨(i.val + 2) % 10, Nat.mod_lt _ (by decide)⟩

private def sub (n : ℕ) (i j : Fin n) : Prop := NonedgeSPN.edge (idx i) (idx j)

private instance (n : ℕ) : DecidableRel (sub n) :=
  fun i j => inferInstanceAs (Decidable (NonedgeSPN.edge (idx i) (idx j)))

private def embed {m n : ℕ} [NeZero n] (i : Fin m) : Fin n := ⟨i.val % n, Nat.mod_lt _ (NeZero.pos _)⟩

private lemma four : Safe 3 (sub 4) := by
  apply safe_three_int (fun _ => 1) (fun _ => 1) (by decide +kernel)
  have e : ∀ i, ∃ j, ∀ k, sub 4 j k → k = i := by decide +kernel
  exact fun i _ _ hx h _ ht => last (e i) hx h ht

private lemma five : Safe 3 (sub 5) := by
  let d : Fin 5 → ℤ := ![0,1,1,1,1]
  apply safe_three_int d ![1,1,1,1,0] (by unfold d; decide +kernel)
  have cases' : ∀ i, 0 < d i → (∃ j, ∀ k, sub 5 j k → k = i) ∨
      Fits (sub 5) (sub 4) embed i := by unfold d Fits; decide +kernel
  intro i hi x hx h t ht
  rcases cases' i hi with sink | fit
  · exact last sink hx h ht
  exact via four fit hx h ht

private lemma eight : Safe 3 (sub 8) := by
  let d : Fin 8 → ℤ := ![-1,0,0,0,1,1,0,0]
  apply safe_three_int d ![0,0,1,0,0,0,0,0] (by unfold d; decide +kernel)
  have cases' : ∀ i, 0 < d i → Fits (sub 8) (sub 4) embed i ∨
      Fits (sub 8) (sub 5) embed i := by unfold d Fits; decide +kernel
  intro i hi x hx h t ht
  rcases cases' i hi with f | f
  · exact via four f hx h ht
  exact via five f hx h ht

theorem safe : Safe 3 NonedgeSPN.edge := by
  let d : Fin 10 → ℤ := ![1,-1,0,-1,0,0,0,1,0,0]
  apply safe_three_int d (fun _ => 0) (by unfold d; decide +kernel)
  have cases' : ∀ i, 0 < d i → Fits NonedgeSPN.edge (sub 8) idx i ∨
      Fits NonedgeSPN.edge (sub 5) idx i := by unfold d Fits; decide +kernel
  intro i hi x hx h t ht
  rcases cases' i hi with f | f
  · exact via eight f hx h ht
  exact via five f hx h ht

theorem corrected : AlignedClosed.Scalar 3 NonedgeSPN.edge :=
  scalar_of_clipped le_rfl (fun k hk le => NonedgeSPN.free k hk (by omega))
    (fun x hx => safe x hx 1 zero_le_one)

end Ten
end
end LeanCH.DirectCapstone.NonedgeEnergy
