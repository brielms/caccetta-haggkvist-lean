import checkpoints.direct_capstone.DirectCH.CycleContacts

/-! # Counting across a family of shortest cycles

The same contact estimate adds over every ordered pair of parts.
For the literal minimum-degree conclusion even the weaker bound q+2
on the diagonal leaves a strict margin after summing.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
noncomputable section
namespace CycleContacts

variable {V I : Type*} {q : ℕ} {D : V → V → Prop} {A B : Fin (q + 1) → V}

/-- The two switches stay inside the chosen pair of cycles. Only these
three local implications are used in the count from A to B. -/
def Switches (D : V → V → Prop) (A B : Fin (q + 1) → V) : Prop :=
  (∀ i j, contact D A B i j → ∃ k, contact D B A j k ∧ k ≠ i) ∧
  (∀ i j, contact D B A j i → ∃ k, contact D A B i k ∧ k ≠ j) ∧
  ∀ i j, contact D A B i j → ∃ k, contact D B A k i

/-- Incomparability of neighborhoods restricted to the union of two
cycles is enough. There may be further vertices and arcs. -/
theorem switches_of_pair (hq : 3 ≤ q) (hf : IsQFree D q) (ha : Ring D A) (hb : Ring D B)
    (sep : ∀ i j, ∃ z, ((∃ k, z = A k) ∨ ∃ k, z = B k) ∧ D (A i) z ∧ ¬ D (B j) z)
    (sep' : ∀ i j, ∃ z, ((∃ k, z = A k) ∨ ∃ k, z = B k) ∧ D (B j) z ∧ ¬ D (A i) z)
    (rev : ∀ i j, ∃ z, ((∃ k, z = A k) ∨ ∃ k, z = B k) ∧ D z (A i) ∧ ¬ D z (B j)) :
    Switches D A B := by
  have turn {X Y : Fin (q + 1) → V} (hx : Ring D X) (hy : Ring D Y)
      (h : ∀ i j, ∃ z, ((∃ k, z = X k) ∨ ∃ k, z = Y k) ∧ D (Y j) z ∧ ¬ D (X i) z)
      (i j) (e : contact D X Y i j) : ∃ k, contact D Y X j k ∧ k ≠ i := by
    obtain ⟨z, mem, hz, no⟩ := h i j
    rcases mem with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k - 1, by simpa [contact] using hz, ?_⟩
      intro eq
      rw [sub_eq_iff_eq_add.mp eq] at no
      exact no (hx i)
    · have eq := hy.chordless hq hf (j := k - 1) (by rwa [sub_add_cancel])
      rw [sub_eq_iff_eq_add.mp eq.symm] at no
      exact (no e).elim
  refine ⟨turn ha hb sep', fun i j => turn hb ha ?_ j i, ?_⟩
  · intro j i
    obtain ⟨z, mem, hz, hn⟩ := sep i j
    exact ⟨z, mem.symm, hz, hn⟩
  intro i j e
  obtain ⟨z, mem, hz, no⟩ := rev (i + 1) (j + 1)
  rcases mem with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have eq := ha.chordless hq hf hz
    rw [eq] at no
    exact (no e).elim
  exact ⟨k, hz⟩

variable [DecidableRel D]

def arcCount (D : V → V → Prop) [DecidableRel D] (A B : Fin (q + 1) → V) : ℕ :=
  ∑ i, (univ.filter (contact D A B i)).card

lemma within (hq : 3 ≤ q) (hf : IsQFree D q) (ha : Ring D A) :
    arcCount D A A = q + 1 := by
  classical
  have single (i) : univ.filter (contact D A A i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, contact]
    exact ⟨fun h => (ha.chordless hq hf h).symm, by rintro rfl; exact ha _⟩
  simp [arcCount, single]

theorem between (hq : 3 ≤ q) (hf : IsQFree D q) (ha : Ring D A) (hb : Ring D B)
    (hs : Switches D A B) : arcCount D A B ≤ q + 2 :=
  count_between_cycles hq hf ha hb hs.1 hs.2.1 hs.2.2

variable [Fintype V] [Fintype I]

theorem row_partition (e : (I × Fin (q + 1)) ≃ V) (x : V) :
    (outN D x).card = ∑ b : I, (univ.filter fun j => D x (e (b, j + 1))).card := by
  classical
  let shift := Equiv.prodCongr (Equiv.refl I) (Equiv.addRight (1 : Fin (q + 1)))
  let f := shift.trans e
  have h := Fintype.sum_equiv f (fun a => if D x (f a) then 1 else 0)
    (fun v => if D x v then 1 else 0 : V → ℕ) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  simp only [outN, card_filter]
  exact h.symm

theorem partition_count (e : (I × Fin (q + 1)) ≃ V) :
    (∑ x, (outN D x).card) =
      ∑ a : I, ∑ b : I, arcCount D (fun i => e (a, i)) (fun j => e (b, j)) := by
  rw [← Fintype.sum_equiv e (fun a => (outN D (e a)).card) (fun x => (outN D x).card)
    (fun _ => rfl), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [row_partition (D := D) e]
  exact sum_comm

/-- Any number of equal-length cycles is allowed. Pairwise switches
yield a uniform upper bound strictly below the CH threshold. -/
theorem order_of_partition [Nonempty V] (hq : 3 ≤ q) (hf : IsQFree D q)
    (e : (I × Fin (q + 1)) ≃ V)
    (rings : ∀ a, Ring D (fun i => e (a, i)))
    (switch : ∀ a b, a ≠ b → Switches D (fun i => e (a, i)) (fun j => e (b, j)))
    {r : ℕ} (ho : ∀ x, r ≤ (outN D x).card) :
    q * r < Fintype.card V := by
  let k := Fintype.card I
  have hn : Fintype.card V = k * (q + 1) := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have lower : Fintype.card V * r ≤ ∑ x, (outN D x).card := by
    simpa using sum_le_sum (s := univ) (fun i _ => ho i)
  have upper : (∑ x, (outN D x).card) ≤ k * (k * (q + 2)) := by
    rw [partition_count e]
    have cap (a b : I) : arcCount D (fun i => e (a, i)) (fun j => e (b, j)) ≤ q + 2 := by
      by_cases he : a = b
      · subst b; rw [within hq hf (rings a)]; omega
      exact between hq hf (rings a) (rings b) (switch _ _ he)
    simpa [k] using sum_le_sum (s := univ) (fun a _ =>
      sum_le_sum (s := univ) (fun b _ => cap a b))
  have hpos : 0 < k := Nat.pos_of_ne_zero (by
    intro h
    rw [h, zero_mul] at hn
    exact Fintype.card_pos.ne hn.symm)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card V))
  calc
    Fintype.card V * (q * r) = q * (Fintype.card V * r) := by ring
    _ ≤ q * (k * (k * (q + 2))) := Nat.mul_le_mul_left q (lower.trans upper)
    _ < Fintype.card V * Fintype.card V := by
      rw [hn]
      nlinarith [show 0 < k * k from Nat.mul_pos hpos hpos]

end CycleContacts

/-- Literal CH for loopless graphs with a partition into directed
cycles of length q+1 satisfying the indicated local switches. -/
theorem literal_CH_of_cycle_partition {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    {I : Type*} [Fintype I] (e : (I × Fin (CH.ceilDiv n r + 1)) ≃ Fin n)
    (rings : ∀ a, CycleContacts.Ring (chAdj G n) (fun i => e (a, i)))
    (switch : ∀ a b, a ≠ b → CycleContacts.Switches (chAdj G n)
      (fun i => e (a, i)) (fun j => e (b, j))) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hno
  have h := CycleContacts.order_of_partition hq (ch_noCycle_to_isQFree hloop hno) e
    rings switch (ch_minOutdeg_to_finset_card hmin)
  rw [Fintype.card_fin] at h
  unfold CH.ceilDiv at h
  have hdiv := Nat.div_add_mod (n + r - 1) r
  rw [mul_comm] at hdiv
  have := Nat.mod_lt (n + r - 1) hr
  omega

end
end LeanCH.DirectCapstone
