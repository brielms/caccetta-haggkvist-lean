import checkpoints.direct_capstone.DirectCH.ShortArcThree

/-! # Keeping half the triangle arcs in oriented graphs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortArc
open Finset
noncomputable section

variable {V U : Type} [Fintype V] [Fintype U] {D : V → V → Prop} {E : U → U → Prop}
    [DecidableRel D] [DecidableRel E] {w : V → ℝ} {v : U → ℝ} {c : ℝ}

open PathPrune.Separation
open scoped Classical

/-- In different fibers impose a change of bit exactly on arcs on
triangles. Within a fiber join the two vertices in both directions. -/
def split (D : V → V → Prop) (x y : V × Bool) : Prop :=
  if x.1 = y.1 then x.2 ≠ y.2 else D x.1 y.1 ∧ (returns D x.1 y.1 → x.2 ≠ y.2)

omit [Fintype V] [DecidableRel D] in
private lemma project {x y : V × Bool} (xy : split D x y) :
    x.1 = y.1 ∨ D x.1 y.1 := by
  unfold split at xy
  split_ifs at xy with h
  · exact .inl h
  exact .inr xy.1

omit [Fintype V] [DecidableRel D] in
private lemma ir (D : V → V → Prop) (x : V × Bool) : ¬split D x x := by simp [split]

omit [Fintype V] [DecidableRel D] in
private lemma triangle {x y z : V × Bool} (xy : split D x y) (yz : split D y z)
    (zx : split D z x) : x.2 ≠ y.2 := by
  unfold split at xy
  split_ifs at xy with h
  · exact xy
  refine xy.2 ⟨xy.1, ?_⟩
  rcases project yz with a | a <;> rcases project zx with b | b
  · exact (h (a.trans b).symm).elim
  · exact .inl (a ▸ b)
  · exact .inl (b ▸ a)
  exact .inr ⟨_, a, b⟩

omit [Fintype V] [DecidableRel D] in
private lemma within (hf : IsQFree D 2) (x y : V × Bool) :
    returns (split D) x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  constructor
  · rintro ⟨xy, yx | ⟨z, yz, zx⟩⟩
    · have eq : x.1 = y.1 := by
        rcases project xy with a | a
        · exact a
        rcases project yx with b | b
        · exact b.symm
        exact (isQFree_asym le_rfl hf a b).elim
      exact ⟨eq, by simpa only [split, eq, ite_true] using xy⟩
    have a := triangle xy yz zx
    have b := triangle yz zx xy
    have e := triangle zx xy yz
    cases hx : x.2 <;> cases hy : y.2 <;> cases hz : z.2 <;> simp_all only [ne_eq, not_true_eq_false]
  rintro ⟨h, ne⟩
  exact ⟨by simpa only [split, h, ite_true] using ne,
    .inl (by simpa only [split, h, ite_true] using ne.symm)⟩

omit [DecidableRel D] in
private lemma inside [DecidableRel (split D)] (hf : IsQFree D 2) (w : V → ℝ) (x : V × Bool) :
    out (returns (split D)) (fun p => w p.1) x = w x.1 := by
  simp only [out, outN, sum_filter, Fintype.sum_prod_type, within hf, Fintype.sum_bool]
  cases x.2 <;> simp

private lemma outside [DecidableRel (split D)] (hf : IsQFree D 2) (w : V → ℝ) (x : V × Bool) :
    out (split D) (fun p => w p.1) x =
      2 * out D w x.1 - out (returns D) w x.1 + w x.1 := by
  classical
  unfold out outN
  simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← show (∑ j, if x.1 = j then w j else 0) = w x.1 by simp,
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : x.1 = j
  · subst j
    have a := isQFree_irrefl (by decide) hf x.1
    have n : ¬returns D x.1 x.1 := fun h => a h.1
    cases e : x.2 <;> simp [split, a, n, e]
  by_cases a : returns D x.1 j
  · cases f : x.2 <;> simp [split, a, a.1, e, f] <;> ring
  by_cases h : D x.1 j
  · simp [split, e, a, h]
    ring
  simp [split, e, a, h]

/-- Arbitrary nonnegative weights on an oriented graph. -/
def Half (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ), IsQFree D 2 → (∀ i, 0 ≤ w i) →
    ∃ i, 2 * out D w i ≤ 2 * c * ((∑ j, w j) - w i) + out (returns D) w i

theorem Discount.half (h : Discount c) : Half c := by
  classical
  intro V _ _ D _ w hf nn
  obtain ⟨x, le⟩ := h (V × Bool) (split D) (fun p => w p.1) (ir D) (fun _ => nn _)
  rw [inside hf w, outside hf w, Fintype.sum_prod_type] at le
  simp only [Fintype.sum_bool, sum_add_distrib] at le
  exact ⟨x.1, by linarith only [le]⟩

theorem Half.degree (h : Half c) : Bound c := by
  intro V _ _ _ D _ r hf deg
  have f : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  obtain ⟨i, b⟩ := h V D (fun _ => 1) f (fun _ => zero_le_one)
  have empty : outN (returns D) i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨ij, ji | ⟨k, jk, ki⟩⟩ := mem_outN.mp hj
    · exact isQFree_asym le_rfl f ij ji
    exact isQFree_no_tri le_rfl hf ij jk ki
  simp only [out, empty, card_empty, Nat.cast_zero, sum_const, card_univ, nsmul_eq_mul, mul_one] at b
  linarith only [b, (Nat.cast_le.mpr (deg i) : (r : ℝ) ≤ (outN D i).card)]

theorem literal_iff_half : Literal ↔ Half (1 / 3) :=
  ⟨fun h => (literal_iff_discount.mp h).half, fun h => literal_iff_bound.mpr h.degree⟩

theorem strict_half :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 →
      PathPrune.cubic b = 0 → Half (b - η) := by
  obtain ⟨η, pos, h⟩ := strict_discount
  exact ⟨η, pos, fun b lo hi e => (h b lo hi e).half⟩

end
end LeanCH.DirectCapstone.ShortArc
