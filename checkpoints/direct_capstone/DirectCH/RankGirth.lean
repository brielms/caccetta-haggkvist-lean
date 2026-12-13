import checkpoints.direct_capstone.DirectCH.RankCuts

/-! # Short cycles survive the removal of a set spanning few arcs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A B : Finset V} {r q : ℕ}

/-- High girth bounds the allowance in the peeling order on A. -/
theorem peel_of_girth (free : IsQFree (fun i j : A => D i j) (q + 10)) (hq : 0 < q) :
    Peel D A (fun _ => A.card / q) := by
  intro S sub ne
  obtain ⟨j, hj, lo⟩ := exists_min_image S (fun i => (outN D i ∩ S).card) ne
  refine ⟨j, hj, ?_⟩
  rcases Nat.eq_zero_or_pos (outN D j ∩ S).card with e | pos
  · omega
  let _ : Nonempty S := ne.to_subtype
  let E (x y : S) := D x y
  let f (x : S) : A := ⟨x, sub x.property⟩
  have lift (l : ℕ) (x y : S) (h : hasWalk E l x y) :
      hasWalk (fun i j : A => D i j) l (f x) (f y) := by
    induction l generalizing x with
    | zero => exact congrArg f (show x = y from h)
    | succ l ih =>
      obtain ⟨z, xz, rest⟩ := h
      exact ⟨f z, xz, ih z rest⟩
  have hf : IsQFree E (q + 10) := fun l h1 h2 i w => free l h1 h2 (f i) (lift l i i w)
  have deg (x : S) : (outN D j ∩ S).card ≤ (outN E x).card := by
    refine (lo x x.property).trans_eq ?_
    symm
    apply card_bij (fun y _ => y.val)
    · exact fun y hy => mem_inter.mpr
        ⟨mem_outN.mpr (show E x y from mem_outN.mp hy), y.property⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    intro y hy
    exact ⟨⟨y, (mem_inter.mp hy).2⟩, mem_outN.mpr (show D x y from mem_outN.mp
      (mem_inter.mp hy).1), rfl⟩
  have h := ShortCycle.order_add_ten hf pos deg
  rw [Fintype.card_coe, Nat.add_mul] at h
  have := card_le_card sub
  rw [Nat.le_div_iff_mul_le hq, mul_comm]
  omega

theorem uniform_bound (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (part : A ∪ B = univ) (dis : Disjoint A B)
    {d : ℕ} (peel : Peel D A (fun _ => d)) :
    4 * A.card * A.card + 12 * B.card * B.card + 8 * A.card ≤
      12 * A.card * B.card + 36 * (arcs D B + A.card * d) := by
  have h := partition_bound (h := fun _ => d) hf deg size part dis peel
    (fun _ _ _ _ _ => le_rfl)
  simpa only [sum_const, smul_eq_mul] using h

private lemma partition_size [Nonempty V] (part : A ∪ B = univ) (dis : Disjoint A B) :
    A.card + B.card = Fintype.card V ∧ 0 < A.card + B.card := by
  have h := card_union_of_disjoint dis
  rw [part, card_univ] at h
  exact ⟨h.symm, h ▸ Fintype.card_pos (α := V)⟩

private lemma wide {a b e d : ℕ} (pos : 0 < a + b)
    (bound : 4 * a * a + 12 * b * b + 8 * a ≤ 12 * a * b + 36 * (e + a * d))
    (small : 72 * d ≤ a) (few : 165 * e ≤ (a + b) ^ 2 ∨ 21 * e ≤ b ^ 2) : False := by
  have t := Nat.mul_le_mul_left a small
  have u : 7 * a * a + 24 * b * b + 16 * a ≤ 24 * a * b + 72 * e := by
    linarith only [bound, t]
  by_cases z : a = 0
  · subst a
    have hb : 0 < b := by omega
    have p := Nat.mul_pos hb hb
    rcases few with f | f <;> nlinarith only [u, p, f]
  have ap : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero z
  rcases few with f | f
  · zify at u f
    linarith only [u, f, ap, sq_nonneg (19 * (a : ℤ) - 36 * b)]
  zify at u f
  linarith only [u, f, ap, sq_nonneg (7 * (a : ℤ) - 12 * b)]

theorem core_after_sparse [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (part : A ∪ B = univ) (dis : Disjoint A B)
    (few : 165 * arcs D B ≤ Fintype.card V ^ 2 ∨ 21 * arcs D B ≤ B.card ^ 2) :
    ∃ T ⊆ A, T.Nonempty ∧ ∀ i ∈ T, A.card < 72 * (outN D i ∩ T).card := by
  by_contra! bad
  have peel : Peel D A (fun _ => A.card / 72) := by
    intro S sub ne
    obtain ⟨x, hx, low⟩ := bad S sub ne
    refine ⟨x, hx, ?_⟩
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 72), mul_comm]
    exact low
  obtain ⟨eq, pos⟩ := partition_size part dis
  rw [← eq] at few
  exact wide pos (uniform_bound hf deg size part dis peel) (Nat.mul_div_le _ _) few

theorem short_after_sparse [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (part : A ∪ B = univ) (dis : Disjoint A B)
    (few : 165 * arcs D B ≤ Fintype.card V ^ 2 ∨ 21 * arcs D B ≤ B.card ^ 2) :
    ¬ IsQFree (fun i j : A => D i j) 82 := by
  intro free
  obtain ⟨T, sub, ne, high⟩ := core_after_sparse hf deg size part dis few
  obtain ⟨i, hi, low⟩ := peel_of_girth (q := 72) free (by decide) T sub ne
  change (outN D i ∩ T).card ≤ A.card / 72 at low
  have := high i hi
  omega

theorem after_feedback [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (part : A ∪ B = univ) (dis : Disjoint A B)
    (peel : Peel D A (fun _ => 0)) :
    12 * arcs D B > B.card ^ 2 ∧ 84 * arcs D B > Fintype.card V ^ 2 := by
  have h := uniform_bound hf deg size part dis peel
  obtain ⟨eq, pos⟩ := partition_size part dis
  rw [← eq]
  by_cases z : A.card = 0
  · rw [z] at h pos ⊢
    have hb : 0 < B.card := by omega
    constructor <;> nlinarith [Nat.mul_pos hb hb]
  have ap : (0 : ℤ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero z
  zify at h ⊢
  constructor
  · linarith only [h, ap, sq_nonneg (2 * (A.card : ℤ) - 3 * B.card)]
  linarith only [h, ap, sq_nonneg (5 * (A.card : ℤ) - 9 * B.card)]

theorem short_after_independent [Nonempty V] (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (part : A ∪ B = univ) (dis : Disjoint A B) (empty : arcs D B = 0) :
    ¬ IsQFree (fun i j : A => D i j) 46 := by
  intro free
  have h := uniform_bound hf deg size part dis (peel_of_girth (q := 36) free (by decide))
  rw [empty] at h
  have t := Nat.mul_le_mul_left A.card (Nat.mul_div_le A.card 36)
  have u : 3 * A.card * A.card + 12 * B.card * B.card + 8 * A.card ≤
      12 * A.card * B.card := by linarith only [h, t]
  have pos := (partition_size part dis).2
  by_cases z : A.card = 0
  · rw [z] at u pos
    nlinarith
  have ap : (0 : ℤ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero z
  zify at u
  linarith only [u, ap, sq_nonneg ((A.card : ℤ) - 2 * B.card)]

end
end LeanCH.DirectCapstone.RankOrder
