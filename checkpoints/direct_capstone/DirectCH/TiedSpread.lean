import checkpoints.direct_capstone.DirectCH.TiedLift
import checkpoints.direct_capstone.DirectCH.TiedPartition

/-! # An interval quotient on the tied vertices reaches every label

The prices need not be positive at every tied vertex. If a set containing
all the tied vertices has a quotient onto a tight interval, the masses of
its predecessor windows are constant. Every class therefore has positive
mass. The projection from the positive vertices fixes even the prescribed
labels of the zero-price vertices in that set.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset UnitLoads.Pressure LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open Fin.NatCast
open scoped Fin.CommRing
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r d : ℕ} {p : V → ℝ} {c : V → Label d} {T : Finset V}

/-- A complete join on every ordered pair of classes related in the
interval, and no arcs across any other two distinct classes. -/
structure IntervalOn (D : V → V → Prop) (T : Finset V) (c : V → Label d) : Prop where
  onto : ∀ a, ∃ i ∈ T, c i = a
  join : ∀ i ∈ T, ∀ j ∈ T, c i ≠ c j → (D i j ↔ step (c i) (c j))

namespace IntervalOn
open ActiveInterval

lemma window_constant (hd : 0 < d) (f : Label d → ℝ)
    (mono : ∀ a, f (start a) ≤ f a) (a b) : f a = f b := by
  have one (x) : f (x + 1) ≤ f x := by
    rw [← three_starts hd]
    exact (mono _).trans ((mono _).trans (mono x))
  have many (y) (n : ℕ) : f (y + (n : Label d)) ≤ f y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (one _).trans ih
  have le (x y) : f x ≤ f y := by
    have h := many y (x - y).val
    have eq : ((x - y).val : Label d) = x - y := by
      rw [Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt (Fin.isLt _)]
    rwa [eq, add_sub_cancel] at h
  exact le_antisymm (le a b) (le b a)

variable (C : Data D r p) (M : IntervalOn D T c) (hd : 0 < d) (sub : active p ⊆ T)
include C M hd sub

/-- Every class has exactly the same total probability. -/
theorem equal_mass (a b : Label d) :
    ∑ i ∈ cell p c a, p i = ∑ i ∈ cell p c b, p i := by
  let f (h : Label d) := ∑ i ∈ before p c h, p i
  have mono (h) : f (start h) ≤ f h := by
    have eq : before p c (start h) = away p c h := by
      ext i
      have left : i ∈ before p c (start h) ↔ i ∈ active p ∧ step (c i) (start h) := mem_filter
      have right : i ∈ away p c h ↔ i ∈ active p ∧ Far (c i) h := mem_filter
      rw [left, right, before_start hd]
    unfold f
    rw [eq]
    exact class_mass_on C sub M.join h (M.onto h)
  have total (h) : (∑ i ∈ cell p c h, p i) + f h + f (start h) + f (start (start h)) = 1 := by
    have all : ∑ i ∈ active p, p i = 1 := (C.supported p fun _ e => e).trans C.dual.total
    rw [← all]
    simp only [cell, f, before, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [before_twice hd, before_start hd]
    by_cases e : c i = h
    · simp [e, Far, no_self (Interval.free d)]
    by_cases g : step (c i) h
    · simp [e, g, Far, asym (Interval.free d) g]
    by_cases k : step h (c i) <;> simp [e, g, k, Far]
  have aa := total a
  have bb := total b
  linarith only [aa, bb, window_constant hd f mono a b, window_constant hd f mono (start a) (start b),
    window_constant hd f mono (start (start a)) (start (start b))]

theorem on_active : ActiveInterval D p c := by
  refine ⟨fun a => ?_, fun i hi j hj => M.join i (sub hi) j (sub hj)⟩
  obtain ⟨i, hi⟩ := C.nonempty
  have pos : 0 < ∑ k ∈ cell p c a, p k := by
    rw [equal_mass C M hd sub a (c i)]
    exact sum_pos' (fun k _ => C.dual.nn k) ⟨i, mem_filter.mpr ⟨hi, rfl⟩, mem_active.mp hi⟩
  obtain ⟨k, hk⟩ := nonempty_of_sum_ne_zero pos.ne'
  exact ⟨k, (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩

theorem extend : ∃ f : V → Label d, Function.Surjective f ∧
    (∀ t ∈ T, f t = c t) ∧ ∀ i j, D i j → f i = f j ∨ step (f i) (f j) := by
  have full := on_active C M hd sub
  choose f hf using place C full hd
  refine ⟨f, fun a => ?_, fun t ht => ?_, fun i j e => placed_arc C (hf i) (hf j) e⟩
  · obtain ⟨i, hi, e⟩ := full.onto a
    exact ⟨i, ((hf i).fixed hi).symm.trans e⟩
  by_cases activeT : t ∈ active p
  · exact ((hf t).fixed activeT).symm
  have left (u) (hu : u ∈ hits D p c t) : u = c t ∨ step u (c t) := by
    obtain ⟨i, hi, it, rfl⟩ := mem_hits.mp hu
    exact or_iff_not_imp_left.mpr fun ne => (M.join i (sub hi) t ht ne).mp it
  exact unique_end hd (left _ ((hf t).last activeT)) (left _ (hf t).first)

end IntervalOn
end
end LeanCH.DirectCapstone.TiedNeighborhoods
