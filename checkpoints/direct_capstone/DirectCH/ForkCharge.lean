import checkpoints.direct_capstone.DirectCH.ForkCount

/-! # Assigning independent triples to common targets of their pairs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

open RankOrder

/-- The vertices unconnected to all three members of the triple. -/
def extra (D : V → V → Prop) [DecidableRel D] (x y z : V) :=
  pool D x y ∩ holes D z

/-- A charge uses one position at the ordered pair (x,y). -/
def price (D : V → V → Prop) [DecidableRel D] (c : ℕ) (x y z : V) :=
  (pool D x y \ outN D z).card + c * (extra D x y z).card

/-- For arbitrary pools, weighted Seymour gives c = 1. Pools with
a sink in each nonempty subset admit c = 0. -/
def Choice (D : V → V → Prop) [DecidableRel D] (c : ℕ) : Prop :=
  ∀ x, ∀ y ∈ holes D x, ∀ S ⊆ pool D x y, S.Nonempty →
    ∃ z ∈ S, (S ∩ outN D z).card ≤ c * (S ∩ holes D z).card

lemma choice_one (hf : IsQFree D 3) : Choice D 1 := by
  intro _ _ _ S _ live
  obtain ⟨z, hz, le⟩ := weighted_choice hf (fun _ => zero_le_one) live
  simp only [exitsIn, gapsIn, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le] at le
  exact ⟨z, hz, by simpa only [one_mul] using le⟩

lemma choice_zero (sink : ∀ x, ∀ y ∈ holes D x, Peel D (pool D x y) (fun _ => 0)) :
    Choice D 0 := by
  intro x y h S sub live
  obtain ⟨z, hz, low⟩ := sink x y h S sub live
  exact ⟨z, hz, by simpa only [inter_comm S, zero_mul] using low⟩

def remaining (D : V → V → Prop) [DecidableRel D] (w : V → V → ℕ) :=
  ∑ x, ∑ y ∈ holes D x, ((core D x y).card - w x y)

def paid (D : V → V → Prop) [DecidableRel D] (c : ℕ) (w : V → V → ℕ) (x y z : V) : ℕ :=
  if y ∈ holes D x ∧ z ∈ pool D x y ∧ price D c x y z + w x y ≤ (core D x y).card then 1 else 0

variable {c : ℕ} {w : V → V → ℕ}

theorem capacity (choose : Choice D c) : volume (paid D c w) ≤ remaining D w := by
  unfold volume remaining
  refine sum_le_sum fun x _ => ?_
  rw [← univ_inter (holes D x), ← filter_mem_eq_inter, sum_filter]
  refine sum_le_sum fun y _ => ?_
  by_cases gap : y ∈ holes D x
  · simp only [paid, gap, true_and, ↓reduceIte, ← card_filter]
    let S := univ.filter fun z => z ∈ pool D x y ∧ price D c x y z + w x y ≤ (core D x y).card
    change S.card ≤ _
    have sub : S ⊆ pool D x y := fun _ h => (mem_filter.mp h).2.1
    rcases S.eq_empty_or_nonempty with e | live
    · simp [e]
    obtain ⟨z, hz, le⟩ := choose x y gap S sub live
    have p := (mem_filter.mp hz).2.2
    have a : (S \ outN D z).card ≤ (pool D x y \ outN D z).card :=
      card_le_card (sdiff_subset_sdiff sub (by exact le_rfl))
    have b : (S ∩ holes D z).card ≤ (extra D x y z).card :=
      card_le_card (inter_subset_inter_right sub)
    have f := (le.trans (Nat.mul_le_mul_left _ b))
    have := card_inter_add_card_sdiff S (outN D z)
    unfold price at p
    omega
  simp [paid, gap]

def unpaid (D : V → V → Prop) [DecidableRel D] (c : ℕ) (w : V → V → ℕ) (x y z : V) : ℕ :=
  if tri D x y z = 1 ∧ (core D x y).card < price D c x y z + w x y ∧
    (core D y z).card < price D c y z x + w y z ∧ (core D z x).card < price D c z x y + w z x
  then 1 else 0

private lemma rotate_gap {x y z : V} (h : tri D x y z = 1) :
    y ∈ holes D x ∧ z ∈ pool D x y ∧ tri D y z x = 1 := by
  simp only [tri, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h ⊢
  refine ⟨h.1, h.2, (mem_inter.mp h.2).2, ?_⟩
  have flip {u v : V} (g : v ∈ holes D u) : u ∈ holes D v := by
    obtain ⟨_, ne, a, b⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_univ _, ne.symm, b, a⟩
  exact mem_inter.mpr ⟨flip h.1, flip (mem_inter.mp h.2).1⟩

theorem allocation (choose : Choice D c) :
    triples D ≤ volume (unpaid D c w) + 3 * remaining D w := by
  have local_le (x y z : V) : tri D x y z ≤ unpaid D c w x y z +
      (paid D c w x y z + paid D c w y z x + paid D c w z x y) := by
    by_cases h : tri D x y z = 1
    · obtain ⟨a, b, h'⟩ := rotate_gap h
      obtain ⟨e, f, h''⟩ := rotate_gap h'
      obtain ⟨l, k, _⟩ := rotate_gap h''
      simp only [paid, unpaid, h, a, b, e, f, l, k, true_and]
      split_ifs <;> omega
    have zero : tri D x y z = 0 := by unfold tri at *; split <;> simp_all
    rw [zero]
    exact Nat.zero_le _
  have u : volume (tri D) ≤ volume (fun x y z =>
      unpaid D c w x y z + (paid D c w x y z + paid D c w y z x + paid D c w z x y)) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => local_le x y z
  rw [tri_count] at u
  have t := three (paid D c w)
  have a := capacity (w := w) choose
  simp only [volume, sum_add_distrib] at t u a ⊢
  omega

end
end LeanCH.DirectCapstone.Forks
