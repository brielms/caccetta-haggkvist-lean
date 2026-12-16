import checkpoints.direct_capstone.DirectCH.SharedPayment

/-! # Composition of weighted payments through complete joins -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SharedPayment
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {V : I → Type*}
    {D : I → I → Prop} {C : Sigma V → Sigma V → Prop} {H : ∀ i, V i → V i → Prop}

/-- Complete joins according to D, with possibly different internal graphs. -/
structure Blocks (C : Sigma V → Sigma V → Prop) (D : I → I → Prop)
    (H : ∀ i, V i → V i → Prop) : Prop where
  oriented : ∀ i j, D i j → ¬ D j i
  inner : ∀ i (x y : V i), C ⟨i, x⟩ ⟨i, y⟩ ↔ H i x y
  outer : ∀ i j, i ≠ j → ∀ (x : V i) (y : V j), C ⟨i, x⟩ ⟨j, y⟩ ↔ D i j

namespace Blocks

variable (h : Blocks C D H)
include h

private lemma inner_second (i) (x y : V i) :
    second C ⟨i, x⟩ ⟨i, y⟩ ↔ second (H i) x y := by
  constructor
  · rintro ⟨ne,miss,⟨j, z⟩,a,b⟩
    by_cases ij : i = j
    · subst j
      exact ⟨fun eq => ne (by rw [eq]),mt (h.inner i x y).mpr miss,
        z,(h.inner i x z).mp a,(h.inner i z y).mp b⟩
    exact (h.oriented i j ((h.outer i j ij x z).mp a) ((h.outer j i (Ne.symm ij) z y).mp b)).elim
  · rintro ⟨ne,miss,z,a,b⟩
    exact ⟨fun eq => ne (by simpa using eq),mt (h.inner i x y).mp miss,
      ⟨i, z⟩,(h.inner i x z).mpr a,(h.inner i z y).mpr b⟩

private lemma outer_second [∀ i, Nonempty (V i)] {i j} (ij : i ≠ j) (x : V i) (y : V j) :
    second C ⟨i, x⟩ ⟨j, y⟩ ↔ second D i j := by
  constructor
  · rintro ⟨_,miss,⟨k, z⟩,a,b⟩
    have no := mt (h.outer i j ij x y).mpr miss
    by_cases ik : i = k
    · subst k
      exact (no ((h.outer i j ij z y).mp b)).elim
    by_cases kj : k = j
    · subst k
      exact (no ((h.outer i j ij x z).mp a)).elim
    exact ⟨ij.symm,no,k,(h.outer i k ik x z).mp a,(h.outer k j kj z y).mp b⟩
  · rintro ⟨_,miss,k,a,b⟩
    have ik : i ≠ k := fun e => miss (e.symm ▸ b)
    have kj : k ≠ j := fun e => miss (e ▸ a)
    let z := Classical.arbitrary (V k)
    exact ⟨fun eq => ij.symm (congrArg Sigma.fst eq),mt (h.outer i j ij x y).mp miss,
      ⟨k, z⟩,(h.outer i k ik x z).mpr a,(h.outer k j kj z y).mpr b⟩

variable [Fintype I] [∀ i, Fintype (V i)] {p : I → ℝ} {q : ∀ i, V i → ℝ}

omit h in
private lemma split (M : Sigma V → Sigma V → ℝ) (A : I → I → ℝ)
    (B : ∀ i, V i → V i → ℝ) (diag : ∀ i, A i i = 0)
    (a : ∀ i (x y : V i), M ⟨i, x⟩ ⟨i, y⟩ = B i x y)
    (b : ∀ i j, i ≠ j → ∀ (x : V i) (y : V j), M ⟨i, x⟩ ⟨j, y⟩ = A i j)
    (p : I → ℝ) (hq : ∀ i, Law (q i)) (j) (y : V j) :
    col M (fun v => p v.1 * q v.1 v.2) ⟨j, y⟩ =
      col A p j + p j * col (B j) (q j) y := by
  classical
  have eq (i : I) :
      (∑ x : V i, p i * q i x * M ⟨i, x⟩ ⟨j, y⟩) =
        p i * A i j + if i = j then p j * col (B j) (q j) y else 0 := by
    by_cases h : i = j
    · subst i
      simp only [diag,mul_zero,ite_true,zero_add,a,col,mul_sum,mul_assoc]
    simp only [b i j h,ite_eq_right h,add_zero,← sum_mul,← mul_sum,(hq i).2,mul_one]
  rw [col,Fintype.sum_sigma]
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,col]

omit h in
theorem product_law (hp : Law p) (hq : ∀ i, Law (q i)) :
    Law (fun v : Sigma V => p v.1 * q v.1 v.2) := by
  refine ⟨fun v => mul_nonneg (hp.1 _) ((hq _).1 v.2),?_⟩
  rw [Fintype.sum_sigma]
  simp only [← mul_sum,fun i => (hq i).2,mul_one,hp.2]

variable [∀ i, Nonempty (V i)]

private lemma columns (p : I → ℝ) (hq : ∀ i, Law (q i)) (j) (y : V j) :
    col (drift C) (fun v => p v.1 * q v.1 v.2) ⟨j, y⟩ =
        col (drift D) p j + p j * col (drift (H j)) (q j) y ∧
    col (diff C) (fun v => p v.1 * q v.1 v.2) ⟨j, y⟩ =
        col (diff D) p j + p j * col (diff (H j)) (q j) y := by
  constructor
  · refine split (drift C) (drift D) (fun i => drift (H i)) ?_ ?_ ?_ p hq j y
    · intro i; simp [drift]
    · intro i x z; simp [drift,h.inner]
    · intro i l il x z; simp [drift,h.outer i l il,h.outer l i il.symm]
  · refine split (diff C) (diff D) (fun i => diff (H i)) ?_ ?_ ?_ p hq j y
    · intro i
      have ne : ¬ D i i := fun a => h.oriented i i a a
      simp [diff,second,ne]
    · intro i x z; simp [diff,h.inner,h.inner_second]
    · intro i l il x z; simp [diff,h.outer i l il,h.outer_second il]

/-- The outer and inner terms can cancel before taking the negative
part, so the margin can be strictly better than the bound. -/
theorem margin_ge (hp : Law p) (hq : ∀ i, Law (q i))
    {w : Sigma V → ℝ} (nw : ∀ v, 0 ≤ w v) :
    margin D p (fun i => ∑ x, w ⟨i, x⟩) +
      ∑ i, p i * margin (H i) (q i) (fun x => w ⟨i, x⟩) ≤
        margin C (fun v => p v.1 * q v.1 v.2) w := by
  unfold margin
  rw [Fintype.sum_sigma,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  obtain ⟨e,f⟩ := h.columns p hq j y
  rw [e,f,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (nw _)
  have pn := hp.1 j
  generalize col (drift D) p j = a
  generalize col (diff D) p j = b
  generalize col (drift (H j)) (q j) y = c
  generalize col (diff (H j)) (q j) y = d
  rw [mul_add]
  have fee : min 0 b + p j * min 0 d ≤ min 0 (b + p j * d) :=
    le_min (add_nonpos (min_le_left _ _) (mul_nonpos_of_nonneg_of_nonpos pn (min_le_left _ _)))
      (add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left (min_le_right _ _) pn))
  linarith only [fee]

/-- The same calculation closes the order inequality even if some
pieces individually have negative margins. -/
theorem order_of_total [DecidableRel C] (free : IsQFree C 3)
    (hp : Law p) (hq : ∀ i, Law (q i))
    (ok : 0 ≤ margin D p (fun i => (Fintype.card (V i) : ℝ)) +
      ∑ i, p i * margin (H i) (q i) (fun _ => 1))
    {r : ℕ} (deg : ∀ v, r ≤ (outN C v).card) : 3 * r < Fintype.card (Sigma V) := by
  refine SharedPayment.order free (product_law hp hq) (le_trans ?_
    (h.margin_ge hp hq (w := fun _ => 1) (fun _ => zero_le_one))) deg
  simpa using ok

end Blocks

end
end LeanCH.DirectCapstone.SharedPayment
