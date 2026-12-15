import checkpoints.direct_capstone.DirectCH.RimScale
import checkpoints.direct_capstone.DirectCH.RimCost

/-! # A fourth-root bound for disjoint cycles in outgoing neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel.Graded
open Finset
open scoped Classical
noncomputable section

open PathPrune

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r k b d s p : ℕ} {S H : Finset V}

private lemma enough (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (sp : SparseRows D d) (hp : 0 < p) (hs : Fintype.card V ≤ s * 2 ^ b)
    {U : Finset V} {y : V → ℝ}
    (small : ∀ i, ∀ T ⊆ outN D i, Disjoint T H →
      p * (r + T.card) ≤ p * ((outN D i).card + (reached D i T).card) + T.card)
    (mid : ∀ T, Shortfall D r T → T.card ≤ s → T ⊆ U)
    (large : ∀ T, Shortfall D r T → s < T.card → T.card ≤ s * 2 ^ b → (d : ℝ) ≤ ∑ i ∈ T, y i)
    (z : V → ℝ) (nz : ∀ i, 0 ≤ z i) (hh : ∀ i ∈ H, 1 ≤ z i)
    (uu : ∀ i ∈ U, 1 / (p : ℝ) ≤ z i) (yy : ∀ i, y i ≤ z i)
    (i : V) (T : Finset V) (sub : T ⊆ outN D i) (paid : ∀ j ∈ T, z j < 1) :
    (r : ℝ) + T.card ≤ (outN D i).card + ((reached D i T).card : ℝ) + ∑ j ∈ T, z j := by
  by_cases bad : (outN D i).card + (reached D i T).card < r + T.card
  · have defic : Shortfall D r T := ⟨i,sub,bad⟩
    by_cases le : T.card ≤ s
    · have dis : Disjoint T H := disjoint_left.mpr fun j hj h => (paid j hj).not_ge (hh j h)
      have bound : (p : ℝ) * (r + (T.card : ℝ)) ≤
          p * ((outN D i).card + ((reached D i T).card : ℝ)) + T.card := by
        exact_mod_cast small i T sub dis
      have inc := mid T defic le
      have low := sum_le_sum (s := T) (fun j hj => uu j (inc hj))
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)] at low
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < p by positivity)
      linarith only [bound,low]
    have ne : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨j,hj,low⟩ := sp i T sub ne
    have m := leave_mass hf (fun _ => zero_le_one) sub hj
    simp only [sum_const,nsmul_eq_mul,mul_one] at m
    have hi := (large T defic (lt_of_not_ge le) ((card_le_univ T).trans hs)).trans
      (sum_le_sum fun j _ => yy j)
    linarith only [m,hi,show (r : ℝ) ≤ (outN D j).card by exact_mod_cast deg j,
      show ((outN D j ∩ T).card : ℝ) ≤ d by exact_mod_cast low]
  have le : (r : ℝ) + T.card ≤ (outN D i).card + ((reached D i T).card : ℝ) := by
    exact_mod_cast le_of_not_gt bad
  exact le.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => nz j))

/-- At the literal order threshold a counterexample contains k
vertex-disjoint rims. Centers may coincide or lie on other rims. -/
theorem many [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (hk : 0 < k) (hb : 16 ≤ b)
    (colors : Fintype.card V * k < 2 ^ b)
    (ord : (240 * (k * b) ^ 2) ^ 2 ≤ Fintype.card V) : Packed D k := by
  by_contra no
  let d := k * b
  let s := Nat.sqrt (Fintype.card V)
  let p := 16 * d
  have hd : 0 < d := Nat.mul_pos hk (by omega)
  have hp : 0 < p := Nat.mul_pos (by decide) hd
  have big : 240 * d ^ 2 ≤ s := Nat.le_sqrt.mpr (by simpa only [sq] using ord)
  have base : d ≤ s := le_trans (by nlinarith : d ≤ 240 * d ^ 2) big
  have pos := hd.trans_le base
  have hs : Fintype.card V ≤ s * 2 ^ b :=
    (Nat.le_mul_of_pos_right _ hk).trans (colors.le.trans (Nat.le_mul_of_pos_left _ pos))
  have sp : SparseRows D d := sparse hk (color_test hk colors) no
  obtain ⟨H,thin,small⟩ := dense_cover hf deg no colors p
  obtain ⟨U,area,mid⟩ := region hf deg size sp no pos
  obtain ⟨y,ny,bound,large⟩ := tail hf deg size sp no b pos base
  let z (i) := ((if i ∈ H then 1 else 0) : ℝ) + (if i ∈ U then 1 / (p : ℝ) else 0) + y i
  have raw (i) : 0 ≤ (if i ∈ U then 1 / (p : ℝ) else 0) := by split <;> positivity
  have paid (i) : 0 ≤ (if i ∈ H then (1 : ℝ) else 0) := by split <;> norm_num
  have nz (i) : 0 ≤ z i := add_nonneg (add_nonneg (paid i) (raw i)) (ny i)
  have cost : ∑ i, z i ≤ s := by
    have up := sum_bound hk hb (show d = k * b from rfl) big (Nat.sqrt_le_add _) thin area bound
    simpa [z,sum_add_distrib,p] using up
  have total := (pow_le_pow_left₀ (sum_nonneg fun i _ => nz i) cost 2).trans
    (show (s : ℝ) ^ 2 ≤ Fintype.card V by
      exact_mod_cast (show s ^ 2 ≤ Fintype.card V by simpa only [sq] using Nat.sqrt_le (Fintype.card V)))
  apply defeat hf deg size nz total
  refine enough hf deg sp hp hs small mid large z nz ?_ ?_ ?_
  · intro i hi
    unfold z
    rw [ite_eq_left hi]
    linarith only [raw i,ny i]
  · intro i hi
    unfold z
    rw [ite_eq_left hi]
    linarith only [paid i,ny i]
  exact fun i => le_add_of_nonneg_left (add_nonneg (paid i) (raw i))

end
end LeanCH.DirectCapstone.Wheel.Graded
