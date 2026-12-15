import checkpoints.ch3_through_47.PathDegree

/-! # Integer minimum degrees inside rows give a stronger global order bound -/

set_option autoImplicit false
namespace LeanCH.CH3Through47
open Finset
open scoped Classical
noncomputable section

namespace RowRatio
open PathPrune

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {t : ℝ}

/-- Local degree upper bounds may use the integrality of both arguments.
Only orders up to the required minimum degree occur. -/
def Local (r : ℕ) (t : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S] [DecidableEq S]
    (E : S → S → Prop) [DecidableRel E] (d : ℕ),
    Fintype.card S ≤ r → IsQFree E 3 → (∀ i, d ≤ (outN E i).card) →
    t * Fintype.card S + d ≤ (Fintype.card S : ℝ)

theorem rounded (test : ∀ m d : ℕ, 0 < m → m ≤ r →
    500000 * d + 171351 ≤ 171351 * m → t * m + d ≤ (m : ℝ)) : Local r t := by
  intro S _ _ _ E _ d le hf h
  exact test _ _ Fintype.card_pos le (order_342702 hf h)

theorem row (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r) (child : Local r t)
    (i) (T : Finset V) (sub : T ⊆ outN D i) :
    t * T.card ≤ ((reached D i T).card : ℝ) := by
  rcases T.eq_empty_or_nonempty with rfl | ne
  · simp
  let _ : Nonempty T := ne.to_subtype
  let E (x y : T) := D x.val y.val
  let _ : DecidableRel E := fun x y => inferInstanceAs (Decidable (D x.val y.val))
  obtain ⟨a, _, low⟩ := exists_min_image univ (fun x => (outN E x).card) univ_nonempty
  have le : Fintype.card T ≤ r := by
    rw [Fintype.card_coe, ← reg i]
    exact card_le_card sub
  have e := child T E _ le (isQFree_subtype hf (· ∈ T)) (fun x => low x (mem_univ _))
  have eq : (outN E a).image Subtype.val = outN D a.val ∩ T := by
    ext y
    simp only [mem_image, mem_inter, mem_outN, E]
    constructor
    · rintro ⟨z, h, rfl⟩
      exact ⟨h, z.property⟩
    exact fun h => ⟨⟨y, h.2⟩, h.1, rfl⟩
  rw [Fintype.card_coe, ← card_image_of_injective _ Subtype.val_injective, eq] at e
  have m := leave_mass hf (w := fun _ => 1) (fun _ => zero_le_one) sub a.property
  simp only [sum_const, nsmul_eq_mul, mul_one, reg] at m
  linarith only [e, m]

/-- The bound is valid at every order. The expansion ratio can be
chosen separately for each value of the minimum degree. -/
theorem order_bound [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (tp : 0 ≤ t) (child : Local r t) :
    2 * t * r ≤ (1 + t ^ 2) * ((Fintype.card V : ℝ) - 1 - 2 * r) := by
  obtain ⟨G, _, free, reg⟩ := exists_outReg_sub D hf deg
  have bound := ratio free (w := fun _ => 1) (b := fun _ => 0) (fun _ => zero_le_one) tp
    (fun i T sub => by simpa using row free reg child i T sub)
  rw [gap_mass free, arc_rows] at bound
  simp only [distinctMass, budget, reg, sum_const, card_univ, nsmul_eq_mul, mul_one,
    one_mul, mul_zero, add_zero] at bound
  have cp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  apply (mul_le_mul_iff_right₀ cp).mp
  linarith only [bound]

theorem through_fifteen [Nonempty V] (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (small : r ≤ 15) :
    3 * r < Fintype.card V := by
  have child : Local r (9 / 13) := by
    apply rounded
    intro m d _ lm c
    have hd : d ≤ 4 := by omega
    have hl : 3 * d + 1 ≤ m := by omega
    have h : 9 * m + 13 * d ≤ 13 * m := by omega
    linarith only [show 9 * (m : ℝ) + 13 * d ≤ 13 * m by exact_mod_cast h]
  have b := order_bound hf deg (by norm_num : (0 : ℝ) ≤ 9 / 13) child
  by_contra! hi
  linarith only [b, show (r : ℝ) ≤ 15 by exact_mod_cast small,
    show (Fintype.card V : ℝ) ≤ 3 * r by exact_mod_cast hi]

theorem through_twenty_eight [Nonempty V] (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (small : r ≤ 28) :
    3 * r ≤ Fintype.card V := by
  have child : Local r (19 / 28) := by
    apply rounded
    intro m d _ lm c
    have hd : d ≤ 9 := by omega
    have hl : 3 * d + 1 ≤ m := by omega
    have h : 19 * m + 28 * d ≤ 28 * m := by omega
    linarith only [show 19 * (m : ℝ) + 28 * d ≤ 28 * m by exact_mod_cast h]
  have b := order_bound hf deg (by norm_num : (0 : ℝ) ≤ 19 / 28) child
  by_contra! hi
  linarith only [b, show (r : ℝ) ≤ 28 by exact_mod_cast small,
    show (Fintype.card V : ℝ) + 1 ≤ 3 * r by exact_mod_cast hi]

theorem through_forty_seven [Nonempty V] (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (small : Fintype.card V ≤ 47) :
    3 * r < Fintype.card V := by
  by_cases le : r ≤ 15
  · exact through_fifteen hf deg le
  have h := through_twenty_eight (r := 16) hf (fun i => le_trans (by omega) (deg i)) (by decide)
  omega

theorem through_forty_one [Nonempty V] (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (small : r ≤ 41) :
    3 * r ≤ Fintype.card V + 1 := by
  have child : Local r (27 / 40) := by
    intro S _ _ _ E _ d le free h
    have c := through_forty_seven free h (le.trans (by omega))
    have b : 27 * Fintype.card S + 40 * d ≤ 40 * Fintype.card S := by omega
    linarith only [show 27 * (Fintype.card S : ℝ) + 40 * d ≤ 40 * Fintype.card S by exact_mod_cast b]
  have b := order_bound hf deg (by norm_num : (0 : ℝ) ≤ 27 / 40) child
  by_contra! hi
  have h : Fintype.card V + 2 ≤ 3 * r := by omega
  linarith only [b, show (r : ℝ) ≤ 41 by exact_mod_cast small,
    show (Fintype.card V : ℝ) + 2 ≤ 3 * r by exact_mod_cast h]

end RowRatio

end
end LeanCH.CH3Through47
