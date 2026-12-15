import checkpoints.direct_capstone.DirectCH.GapBalance
import checkpoints.direct_capstone.DirectCH.IntegralRows
import checkpoints.direct_capstone.DirectCH.DuplexDegree

/-! # Mean shortfall and the largest relative shortfall on regular rows -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {a₀ b₀ m : ℕ} {e : V → ℕ}

/-- An upper bound on each individual row deficiency. -/
def RowCaps (D : V → V → Prop) [DecidableRel D] (e : V → ℕ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, T.card ≤ (reached D i T).card + e i

def Ratio (D : V → V → Prop) [DecidableRel D] (a b : ℕ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, b * T.card ≤ b * (reached D i T).card + a * T.card

theorem mean (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (caps : RowCaps D e) (lt : a₀ < b₀) (frac : Ratio D a₀ b₀) :
    b₀ * Fintype.card V * (1 + 3 * r) ≤
      b₀ * Fintype.card V * Fintype.card V + a₀ * ∑ i, e i := by
  let c := (a₀ : ℝ) / (b₀ - (a₀ : ℝ))
  let u (_ : V) := (1 : ℝ)
  let x (i : V) := (e i : ℝ)
  have pos : 0 < (b₀ : ℝ) - a₀ := sub_pos.mpr (Nat.cast_lt.mpr lt)
  have rat : Limit D u u c x := by
    refine ⟨fun _ => one_pos,div_nonneg (Nat.cast_nonneg _) pos.le,?_,?_⟩
    · intro i T sub
      simp only [u,sum_const,nsmul_eq_mul,mul_one,c]
      have h : (b₀ : ℝ) * T.card ≤ b₀ * ((reached D i T).card : ℝ) + a₀ * (T.card : ℝ) :=
        by exact_mod_cast frac i T sub
      field_simp
      linarith only [h]
    intro i T sub
    simp only [u,x,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast caps i T sub
  have pay := total hf (fun _ => one_pos) rat
  rw [excess hf u] at pay
  simp only [u,x,c,PathPrune.budget,reg,sum_const,nsmul_eq_mul,card_univ,
    mul_one,one_mul,← Nat.cast_sum] at pay
  field_simp at pay
  have h : (b₀ : ℝ) * Fintype.card V * (1 + 3 * (r : ℝ)) ≤
      b₀ * (Fintype.card V : ℝ) * Fintype.card V + a₀ * (∑ i, e i : ℕ) := by
    linarith only [pay]
  exact_mod_cast h

/-- Every positive shortfall forces at least that much minimum
outdegree in the induced graph on its own cut. -/
theorem deficit_degree (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    {i : V} {T : Finset V} (sub : T ⊆ outN D i) (j : T) :
    T.card - (reached D i T).card ≤ (outN (fun x y : T => D x.val y.val) j).card := by
  let E (x y : T) := D x.val y.val
  let _ : DecidableRel E := fun x y => inferInstanceAs (Decidable (D x.val y.val))
  have eq : (outN E j).image Subtype.val = outN D j.val ∩ T := by
    ext y
    simp only [mem_image,mem_inter,mem_outN,E]
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨h,z.property⟩
    exact fun h => ⟨⟨y,h.2⟩,h.1,rfl⟩
  change _ ≤ (outN E j).card
  rw [← card_image_of_injective _ Subtype.val_injective,eq]
  have a := leave_mass hf (fun _ => zero_le_one) sub j.property
  simp only [sum_const,nsmul_eq_mul,mul_one,reg] at a
  have bound : T.card ≤ (outN D j.val ∩ T).card + (reached D i T).card := by
    exact_mod_cast (show (T.card : ℝ) ≤ (outN D j.val ∩ T).card + ((reached D i T).card : ℝ)
      by linarith only [a])
  omega

theorem common (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r) :
    Ratio D 342699 1000000 := by
  intro i T sub
  rcases T.eq_empty_or_nonempty with emp | ne
  · simp [emp]
  let _ : Nonempty T := ne.to_subtype
  have h := Duplex.degree_cap T (fun x y : T => D x.val y.val)
    (T.card - (reached D i T).card) (isQFree_subtype hf (· ∈ T)) (deficit_degree hf reg sub)
  rw [Fintype.card_coe] at h
  have le : 1000000 * (T.card - (reached D i T).card) ≤ 342699 * T.card :=
    by exact_mod_cast (show 1000000 * ((T.card - (reached D i T).card : ℕ) : ℝ) ≤
        342699 * (T.card : ℝ) by linarith only [h])
  omega

theorem capped (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (caps : RowCaps D e) (up : ∀ i, e i ≤ m) (sm : m ≤ 15) :
    Ratio D m (3 * m + 1) := by
  intro i T sub
  rcases T.eq_empty_or_nonempty with emp | ne
  · simp [emp]
  let _ : Nonempty T := ne.to_subtype
  let d := T.card - (reached D i T).card
  have dm : d ≤ m := (Nat.sub_le_iff_le_add'.mpr (caps i T sub)).trans (up i)
  have low := RowRatio.through_fifteen (isQFree_subtype hf (· ∈ T)) (deficit_degree hf reg sub)
    (dm.trans sm)
  rw [Fintype.card_coe] at low
  have le : 3 * d + 1 ≤ T.card := low
  have short : T.card ≤ (reached D i T).card + d := by unfold d; omega
  linarith only [Nat.mul_le_mul_left (3 * m + 1) short,Nat.mul_le_mul_left m le,dm]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
