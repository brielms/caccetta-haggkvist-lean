import checkpoints.direct_capstone.DirectCH.SeymourCutTies
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Cyclic classification from a successor orbit

At a periodic vertex, three consecutive rows of the orbit partition all
targets other than the initial vertex. Counting one column over a period
forces all vertices onto that orbit. Three steps replace one target in
the outgoing row, yielding the cyclic order of a tight interval.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact

open Finset Function SeymourCuts TiedNeighborhoods
open LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

namespace Orbit

variable {V : Type*}

private lemma periodic [Fintype V] [Nonempty V] (f : V → V) :
    ∃ x, 0 < minimalPeriod f x := by
  let u := Classical.arbitrary V
  have pair : ∃ a b : ℕ, a < b ∧ f^[a] u = f^[b] u := by
    obtain ⟨i, j, diff, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card V + 1) => f^[k.val] u) (by simp)
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact ⟨i.val, j.val, lt, eq⟩
    exact ⟨j.val, i.val, gt, eq.symm⟩
  obtain ⟨a, b, lt, eq⟩ := pair
  have h : IsPeriodicPt f (b - a) (f^[a] u) := by
    change f^[b - a] (f^[a] u) = _
    rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, eq]
  exact ⟨_, h.minimalPeriod_pos (by omega)⟩

private lemma rotate_sum {f : V → V} {x : V} {n : ℕ} (back : f^[n] x = x)
    (u : V → ℕ) :
    (∑ i ∈ range n, u (f (f^[i] x))) = ∑ i ∈ range n, u (f^[i] x) := by
  have h := sum_range_succ' (fun i => u (f^[i] x)) n
  rw [sum_range_succ, back] at h
  simp only [iterate_succ_apply', iterate_zero_apply] at h
  omega

variable [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D] {f : V → V}

private def hit (D : V → V → Prop) [DecidableRel D] (t x : V) : ℕ :=
  if D x t then 1 else 0

private lemma triple (hf : IsQFree D 3)
    (out : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → outN D (f i) = holes D i)
    (miss : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → holes D (f i) = inN D i)
    {x : V} (pos : 0 < minimalPeriod f x) (t : V) :
    hit D t x + hit D t (f x) + hit D t (f (f x)) + (if x = t then 1 else 0) = 1 := by
  have hx : ∃ k : ℕ, 0 < k ∧ f^[k] x = x := ⟨_, pos, iterate_minimalPeriod⟩
  have fx : ∃ k : ℕ, 0 < k ∧ f^[k] (f x) = f x := by
    refine ⟨_, pos, ?_⟩
    rw [← iterate_succ_apply, iterate_succ_apply', iterate_minimalPeriod]
  have first : D (f x) t ↔ t ≠ x ∧ ¬ D x t ∧ ¬ D t x := by
    rw [← mem_outN (adj := D) (u := f x) (v := t), out x hx]
    simp [holes]
  have second : D (f (f x)) t ↔ D t x := by
    rw [← mem_outN (adj := D) (u := f (f x)) (v := t), out _ fx, miss _ hx, mem_inN]
  by_cases eq : x = t
  · subst t
    simp [hit, first, second, no_self hf]
  by_cases e : D x t
  · simp [hit, eq, first, second, e, asym hf e]
  by_cases r : D t x <;> simp [hit, eq, Ne.symm eq, first, second, e, r]

private lemma columns (hf : IsQFree D 3)
    (out : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → outN D (f i) = holes D i)
    (miss : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → holes D (f i) = inN D i)
    {x : V} (pos : 0 < minimalPeriod f x) (t : V) :
    3 * (∑ i ∈ range (minimalPeriod f x), hit D t (f^[i] x)) +
      (∑ i ∈ range (minimalPeriod f x), if f^[i] x = t then 1 else 0) =
        minimalPeriod f x := by
  have period := minimalPeriod_pos_iff_mem_periodicPts.mp pos
  have h := sum_congr (s₁ := range (minimalPeriod f x)) rfl fun i _ =>
    triple hf out miss (x := f^[i] x) (by rwa [minimalPeriod_apply_iterate period]) t
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    rotate_sum (f := f) (x := x) iterate_minimalPeriod (fun y => hit D t (f y)),
    rotate_sum (f := f) (x := x) iterate_minimalPeriod (hit D t)] at h
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
  omega

private lemma single_cycle [Nonempty V] (hf : IsQFree D 3) (edge : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → D i (f i))
    (out : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → outN D (f i) = holes D i)
    (miss : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → holes D (f i) = inN D i) :
    ∃ d : ℕ, 0 < d ∧ (∀ y, minimalPeriod f y = 3 * d + 1) ∧
      Fintype.card V = 3 * d + 1 := by
  obtain ⟨x, pos⟩ := periodic f
  have once : (∑ i ∈ range (minimalPeriod f x), if f^[i] x = x then 1 else 0) = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr pos)]
    · simp
    intro i hi ne
    exact ite_eq_right (fun h => ne ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) pos).mp h))
  let d := ∑ i ∈ range (minimalPeriod f x), hit D x (f^[i] x)
  have size : 3 * d + 1 = minimalPeriod f x := by
    have h := columns hf out miss pos x
    rwa [once] at h
  have hd : 0 < d := by
    by_contra! no
    have one : minimalPeriod f x = 1 := by omega
    have fixed : f x = x := minimalPeriod_eq_one_iff_isFixedPt.mp one
    exact distinct hf (edge x ⟨_, pos, iterate_minimalPeriod⟩) fixed.symm
  let g (i : Fin (minimalPeriod f x)) := f^[i.val] x
  have onto : Surjective g := by
    intro y
    by_contra empty
    have zero : (∑ i ∈ range (minimalPeriod f x), if f^[i] x = y then 1 else 0) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (fun eq => empty ⟨⟨i, mem_range.mp hi⟩, eq⟩)
    have h := columns hf out miss pos y
    rw [zero] at h
    omega
  have inj : Injective g := fun i j e =>
    Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp e)
  refine ⟨d, hd, fun y => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := onto y
    exact (minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp pos) i.val).trans
      size.symm
  rw [← Fintype.card_congr (Equiv.ofBijective g ⟨inj, onto⟩), Fintype.card_fin, size]

private lemma after_three (hf : IsQFree D 3)
    (out : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → outN D (f i) = holes D i)
    (miss : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → holes D (f i) = inN D i)
    (period : ∀ x, 0 < minimalPeriod f x) (i y : V) :
    D (f^[3] i) y ↔ (D i y ∨ i = y) ∧ f i ≠ y := by
  have a := triple hf out miss (period i) y
  have b := triple hf out miss (period (f i)) y
  have eq : hit D y (f^[3] i) + (if f i = y then 1 else 0) =
      hit D y i + (if i = y then 1 else 0) := by
    change hit D y (f (f (f i))) + _ = _
    omega
  have ne : D i y → i ≠ y := distinct hf
  unfold hit at eq
  split_ifs at eq <;> first | omega | tauto

variable {d : ℕ}

omit [Fintype V] [DecidableEq V] in
private lemma period_three (size : ∀ x, minimalPeriod f x = 3 * d + 1) (x : V) :
    minimalPeriod (f^[3]) x = 3 * d + 1 := by
  have gcd : Nat.gcd (3 * d + 1) 3 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, show (3 * d + 1) % 3 = 1 by omega]
    decide
  rw [minimalPeriod_iterate_eq_div_gcd (by decide : (3 : ℕ) ≠ 0), size, gcd, Nat.div_one]

private lemma backwards (hf : IsQFree D 3)
    (out : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → outN D (f i) = holes D i)
    (miss : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → holes D (f i) = inN D i)
    (hd : 0 < d) (size : ∀ x, minimalPeriod f x = 3 * d + 1)
    (x : V) (k : ℕ) (hk : k < 3 * d + 1) :
    D ((f^[3])^[k] x) x ↔ 1 ≤ k ∧ k ≤ d := by
  have pos (y : V) : 0 < minimalPeriod f y := by rw [size]; omega
  have close : (f^[3])^[d] (f x) = x := by
    rw [← iterate_mul, ← iterate_succ_apply, Nat.succ_eq_add_one, ← size x, iterate_minimalPeriod]
  induction k with
  | zero => simp [no_self hf]
  | succ k ih =>
    have eq : (f^[3])^[k] x = x ↔ k = 0 :=
      iterate_eq_iterate_iff_of_lt_minimalPeriod (f := f^[3]) (x := x) (m := k) (n := 0)
        (by rw [period_three size]; omega)
        (by rw [period_three size]; omega)
    have last : f ((f^[3])^[k] x) = x ↔ k = d := by
      have comm : f ((f^[3])^[k] x) = (f^[3])^[k] (f x) := by
        rw [← iterate_mul, ← iterate_succ_apply' f (3 * k) x, iterate_succ_apply]
      rw [comm]
      exact (congrArg (fun y => (f^[3])^[k] (f x) = y) close.symm).to_iff.trans
        (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := f^[3]) (x := f x) (m := k) (n := d)
          (by rw [period_three size]; omega) (by rw [period_three size]; omega))
    have prev : D ((f^[3])^[k] x) x ↔ 1 ≤ k ∧ k ≤ d := ih (by omega)
    rw [iterate_succ_apply', after_three hf out miss pos]
    simp only [prev, eq, ne_eq, last]
    omega

end Orbit

/-- Only the periodic vertices need the two neighborhood identities.
The column counts first force every vertex onto a single periodic orbit.
The reverse order of the third iterate is the interval labelling. -/
theorem tight_of_successor {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 3) (f : V → V)
    (edge : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → D i (f i))
    (out : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → outN D (f i) = holes D i)
    (miss : ∀ i, (∃ k : ℕ, 0 < k ∧ f^[k] i = i) → holes D (f i) = inN D i) :
    TightInterval D := by
  obtain ⟨d, hd, size, card⟩ := Orbit.single_cycle hf edge out miss
  let x := Classical.arbitrary V
  let g := f^[3]
  have per (y : V) : minimalPeriod g y = 3 * d + 1 := Orbit.period_three size y
  let u (i : Label d) := g^[i.val] x
  have inj : Injective u := by
    intro i j e
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod (f := g) (x := x)
      (by rw [per]; exact i.isLt) (by rw [per]; exact j.isLt)).mp e)
  have bij : Bijective u := (Fintype.bijective_iff_injective_and_card u).mpr
    ⟨inj, by rw [Fintype.card_fin, card]⟩
  let e : Label d ≃ V := Equiv.ofBijective u bij
  let neg : Label d ≃ Label d := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  have move (i j : Label d) : g^[(i - j).val] (e j) = e i := by
    change g^[(i - j).val] (g^[j.val] x) = g^[i.val] x
    rw [← iterate_add_apply, ← iterate_mod_minimalPeriod_eq, per,
      ← Fin.val_add, sub_add_cancel]
  refine ⟨d, hd, e.symm.trans neg, fun y z => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective y
  obtain ⟨j, rfl⟩ := e.surjective z
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change D (e i) (e j) ↔ step (-i) (-j)
  have arc (a b : Label d) : step a b ↔ 1 ≤ (b - a).val ∧ (b - a).val ≤ d := by
    rw [Fin.val_sub, show 3 * d + 1 - a.val + b.val = b.val + (3 * d + 1) - a.val by omega]
    rfl
  rw [arc, neg_sub_neg, ← move i j]
  exact Orbit.backwards hf out miss hd size _ _ (i - j).isLt

end
end LeanCH.DirectCapstone.Contact
