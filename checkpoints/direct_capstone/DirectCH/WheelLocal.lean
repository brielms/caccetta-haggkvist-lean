import checkpoints.direct_capstone.DirectCH.CubicPriceForms
import checkpoints.direct_capstone.DirectCH.RadiusGirth

/-! # Pricing vertices outside a set meeting short cycles in every outgoing row -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

/-- Each subset of an outgoing neighborhood remaining after removal of
the common set H has a vertex with small internal outdegree. -/
def Thin (D : V → V → Prop) [DecidableRel D] (H : Finset V) (a : ℝ) : Prop :=
  ∀ i, ∀ S ⊆ outN D i \ H, S.Nonempty → ∃ j ∈ S,
    ((outN D j ∩ S).card : ℝ) ≤ (1 - a) * S.card

/-- Every directed cycle of length at most q in an outgoing
neighborhood has one of its rim vertices in H. The center may lie in H. -/
def Hits (D : V → V → Prop) [DecidableRel D] (H : Finset V) (q : ℕ) : Prop :=
  ∀ i, IsQFree (fun j k : ↥(outN D i \ H) => D j k) q

private lemma on_set {S : Finset V} {i : V} (sub : S ⊆ outN D i \ H)
    (free : Hits D H q) : IsQFree (fun j k : S => D j k) q := by
  let f (j : S) : ↥(outN D i \ H) := ⟨j, sub j.2⟩
  have lift (l : ℕ) (j k : S) (h : hasWalk (fun x y : S => D x y) l j k) :
      hasWalk (fun x y : ↥(outN D i \ H) => D x y) l (f j) (f k) := by
    induction l generalizing j with
    | zero => exact congrArg f (show j = k from h)
    | succ l ih =>
      obtain ⟨x, jx, rest⟩ := h
      exact ⟨f x, jx, ih x rest⟩
  exact fun l h1 h2 j walk => free i l h1 h2 (f j) (lift l j j walk)

private lemma short (free : Hits D H q) (i : V) (S : Finset V)
    (sub : S ⊆ outN D i \ H) (ne : S.Nonempty) :
    ∃ j ∈ S, (outN D j ∩ S).card = 0 ∨
      q * (outN D j ∩ S).card + 1 < S.card + 10 * (outN D j ∩ S).card := by
  obtain ⟨j, hj, lo⟩ := exists_min_image S (fun j => (outN D j ∩ S).card) ne
  refine ⟨j, hj, ?_⟩
  rcases Nat.eq_zero_or_pos (outN D j ∩ S).card with h | h
  · exact Or.inl h
  let _ : Nonempty S := ⟨⟨j,hj⟩⟩
  let E (x y : S) := D x y
  have hf : IsQFree E q := on_set sub free
  have deg (x : S) : (outN D j ∩ S).card ≤ (outN E x).card := by
    refine (lo x x.property).trans_eq ?_
    symm
    apply card_bij (fun y _ => y.val)
    · exact fun y hy => mem_inter.mpr ⟨mem_outN.mpr (show E x y from mem_outN.mp hy), y.property⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    intro y hy
    exact ⟨⟨y, (mem_inter.mp hy).2⟩, mem_outN.mpr (show D x y from mem_outN.mp (mem_inter.mp hy).1), rfl⟩
  exact Or.inr (by simpa only [Fintype.card_coe] using ShortCycle.order_add_ten hf h deg)

theorem Hits.thin (free : Hits D H (q + 10)) (hq : 0 < q) :
    Thin D H (1 - 1 / (q : ℝ)) := by
  intro i S sub ne
  obtain ⟨j, hj, h⟩ := short free i S sub ne
  refine ⟨j, hj, ?_⟩
  rw [sub_sub_cancel, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rcases h with z | z
  · simp [z]
  rw [Nat.add_mul] at z
  rw [mul_comm]
  exact_mod_cast (show q * (outN D j ∩ S).card ≤ S.card by omega)

theorem Hits.acyclic (free : Hits D H (Fintype.card V + 10)) : Thin D H 1 := by
  intro i S sub ne
  obtain ⟨j, hj, h⟩ := short free i S sub ne
  have z : (outN D j ∩ S).card = 0 := by
    rcases h with h | h
    · exact h
    rw [Nat.add_mul] at h
    by_contra! bad
    have q := Nat.le_mul_of_pos_right (Fintype.card V) (Nat.pos_of_ne_zero bad)
    have := card_le_univ S
    omega
  exact ⟨j, hj, by simp [z]⟩

def taxed (H : Finset V) (a : ℝ) (i : V) := a * (1 : ℝ) + (-a) * part (fun _ => 1) H i

omit [Fintype V] in
lemma tax_sum (S H : Finset V) (a : ℝ) :
    (∑ j ∈ S, taxed H a j) = a * (S \ H).card := by
  rw [show S \ H = S.filter (fun j => j ∉ H) by ext; simp, card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  exact sum_congr rfl fun j _ => by by_cases h : j ∈ H <;> simp [taxed, part, h]

theorem Thin.local_price (thin : Thin D H a) (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (i : V) (T : Finset V) (st : T ⊆ outN D i) :
    (∑ j ∈ T, taxed H a j) ≤ (∑ _j ∈ reached D i T, (1 : ℝ)) +
      (((outN D i).card : ℝ) - r) := by
  rw [tax_sum]
  let S := T \ H
  have sub : S ⊆ outN D i \ H := fun x hx =>
    mem_sdiff.mpr ⟨st (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  rcases S.eq_empty_or_nonempty with h | ne
  · change a * (S.card : ℝ) ≤ _
    rw [h, card_empty, Nat.cast_zero, mul_zero]
    exact add_nonneg (sum_nonneg fun _ _ => zero_le_one)
      (sub_nonneg.mpr (Nat.cast_le.mpr (deg i)))
  obtain ⟨j, hj, small⟩ := thin i S sub ne
  have le := leave_mass (w := fun _ => 1) hf (fun _ => zero_le_one)
    (show S ⊆ outN D i from sdiff_subset.trans st) hj
  have inc : reached D i S ⊆ reached D i T := by
    intro k hk
    obtain ⟨g, l, hl, lk⟩ := reach_mem.mp hk
    exact reach_mem.mpr ⟨g, l, (mem_sdiff.mp hl).1, lk⟩
  have grow : ((reached D i S).card : ℝ) ≤ (reached D i T).card :=
    Nat.cast_le.mpr (card_le_card inc)
  change a * (S.card : ℝ) ≤ _
  simp only [sum_const, nsmul_eq_mul, mul_one] at le ⊢
  linarith only [small, le, grow, (Nat.cast_le.mpr (deg j) : (r : ℝ) ≤ (outN D j).card)]

end
end LeanCH.DirectCapstone.Wheel
