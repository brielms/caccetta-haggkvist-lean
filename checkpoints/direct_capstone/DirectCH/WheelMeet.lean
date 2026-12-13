import checkpoints.direct_capstone.DirectCH.WheelCross

/-! # Every set meeting all rims is larger than the shortest rim -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

private lemma fraction (free : Hits D ∅ q) :
    Thin D ∅ (1 - 2 / ((q : ℝ) + 1)) := by
  intro i T sub ne
  let B := outN D i \ (∅ : Finset V)
  let E (x y : B) := D x y
  let R := T.attach.image (fun x => (⟨x.1, sub x.2⟩ : B))
  have sz : R.card = T.card := by
    unfold R
    rw [card_image_of_injective _ (show Function.Injective
      (fun x : T => (⟨x.1, sub x.2⟩ : B)) from
        fun _ _ h => Subtype.ext (congrArg (fun v : B => v.val) h)), card_attach]
  have mem (x : B) : x ∈ R ↔ x.val ∈ T := by
    constructor
    · intro h
      obtain ⟨a, _, rfl⟩ := mem_image.mp h
      exact a.2
    intro h
    exact mem_image.mpr ⟨⟨x.1, h⟩, mem_attach _ _, rfl⟩
  have e : IsQFree E q := free i
  obtain ⟨j, hj, l⟩ := Reciprocal.smallRow e (fun _ => 1) (fun _ => one_pos) R
    (card_pos.mp (show 0 < R.card by rw [sz]; exact card_pos.mpr ne))
  have count : (outN E j ∩ R).card = (outN D j.val ∩ T).card := by
    apply card_bij (fun y _ => y.val)
    · intro y hy
      obtain ⟨h1,h2⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨mem_outN.mpr (show E j y from mem_outN.mp h1), (mem y).mp h2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    intro y hy
    obtain ⟨h1,h2⟩ := mem_inter.mp hy
    let z : B := ⟨y, sub h2⟩
    exact ⟨z, mem_inter.mpr ⟨mem_outN.mpr (show D j.val y from mem_outN.mp h1),
      (mem z).mpr h2⟩, rfl⟩
  refine ⟨j.val, (mem j).mp hj, ?_⟩
  simp only [sum_const, nsmul_eq_mul, mul_one, count, sz] at l
  rw [sub_sub_cancel, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact l

private theorem collision {n r k : ℝ} (np : 0 < n) (big : n ≤ 3 * r)
    (many : n + 2 * k ≤ k ^ 2) (kl : 2 ≤ k)
    (crossing : ((1 + (1 - 2 / k)) * n + k) * (1 + 3 * r - n) ≤
      (2 - (1 - 2 / k) - (1 - 2 / k) ^ 2) * r * k) : False := by
  have kp : 0 < k := by linarith
  have gap : ((2 * k - 2) * n + k ^ 2) * (1 + 3 * r - n) ≤ (6 * k - 4) * r := by
    field_simp at crossing
    linarith only [crossing]
  have nonneg : 0 ≤ (2 * k - 2) * n + k ^ 2 - (2 * k - 4 / 3) := by
    linarith only [mul_nonneg (show 0 ≤ 2 * k - 2 by linarith) np.le,
      mul_nonneg kp.le (sub_nonneg.mpr kl)]
  linarith only [gap, mul_le_mul_of_nonneg_left big nonneg, many, np, kp]

/-- In a counterexample each set H hitting all rims must be larger
than some rim, even if H is itself the support of a rim. -/
theorem Hits.smaller [Nonempty V] (hit : Hits D H (Fintype.card V + 10))
    (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) : ¬ Hits D ∅ (H.card - 1) := by
  intro no
  have many := hit.many hf deg size
  have hk : 2 ≤ H.card := by
    have np := Fintype.card_pos (α := V)
    by_contra! ht
    have : H.card = 0 ∨ H.card = 1 := by omega
    rcases this with h | h <;> rw [h] at many <;> norm_num at many
  have kl : 2 ≤ (H.card : ℝ) := by exact_mod_cast hk
  have thin := fraction no
  rw [show ((H.card - 1 : ℕ) : ℝ) + 1 = H.card by
    rw [Nat.cast_sub (by omega : 1 ≤ H.card), Nat.cast_one, sub_add_cancel]] at thin
  have eq := cross hf deg thin (sub_nonneg.mpr ((div_le_one (by positivity)).mpr kl)) hit.acyclic
  exact collision (n := Fintype.card V) (r := r) (k := H.card) (by exact_mod_cast Fintype.card_pos (α := V)) (by exact_mod_cast size)
    (by exact_mod_cast many) kl eq

end
end LeanCH.DirectCapstone.Wheel
