import checkpoints.direct_capstone.DirectCH.VisitBound

/-! # Short cycles meeting a prescribed set many times -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} {n k q : ℕ} {S T : Finset V}

namespace Visits

private lemma route {x y : V} (h : walk D T n k x y) :
    ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ (∀ i < n, D (f i) (f (i + 1))) ∧
      (∑ i ∈ range n, if f (i + 1) ∈ T then 1 else 0) = k ∧
      ∀ i j, i ≤ j → j ≤ n → ∃ d ≤ k, walk D T (j - i) d (f i) (f j) := by
  induction n generalizing x k with
  | zero =>
    refine ⟨fun _ => x, rfl, h.1, fun _ hi => by omega, by simp [h.2], ?_⟩
    intro i j _ le
    rw [show j = 0 by omega, Nat.zero_sub]
    exact ⟨0, Nat.zero_le _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨u, r, xu, eq, tail⟩ := h
    obtain ⟨f, start, finish, step, cost, sub⟩ := ih tail
    let g : ℕ → V := fun i => Nat.casesOn i x f
    refine ⟨g, rfl, finish, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · change D x (f 0)
        rwa [start]
      exact step i (by omega)
    · rw [sum_range_succ']
      change (∑ i ∈ range n, if f (i + 1) ∈ T then 1 else 0) +
        (if f 0 ∈ T then 1 else 0) = k
      rw [cost, start, add_comm, ← eq]
    rintro (_ | i) (_ | j) le hi
    · exact ⟨0, Nat.zero_le _, rfl, rfl⟩
    · obtain ⟨d, hd, w⟩ := sub 0 j (by omega) (by omega)
      rw [start, Nat.sub_zero] at w
      exact ⟨(if u ∈ T then 1 else 0) + d, by omega, u, d, xu, rfl, w⟩
    · omega
    obtain ⟨d, hd, w⟩ := sub i j (by omega) (by omega)
    rw [Nat.succ_sub_succ_eq_sub]
    exact ⟨d, by omega, w⟩

/-- The last endpoint coincides with the starting vertex. The image of
positions 1 through n is the vertex set of the simple directed cycle. -/
def Cycle (D : V → V → Prop) (S : Finset V) : Prop :=
  ∃ f : ℕ → V, 0 < S.card ∧ f S.card = f 0 ∧
    (∀ i < S.card, D (f i) (f (i + 1))) ∧ (range S.card).image (fun i => f (i + 1)) = S

/-- Choose a shortest closed walk using at most k visits. Any repetition
would give a shorter admissible walk between repeated positions. -/
theorem cycle_of_few (hf : IsQFree D q) (fail : ¬ Many D T k) :
    ∃ C, Cycle D C ∧ q < C.card ∧ (C ∩ T).card ≤ k := by
  classical
  unfold Many at fail
  push Not at fail
  let P := fun n => 1 ≤ n ∧ ∃ d ≤ k, ∃ x, walk D T n d x x
  have e : ∃ n, P n := fail
  let l := Nat.find e
  obtain ⟨hl, d, hk, x, w⟩ := (show P l from Nat.find_spec e)
  have big : q < l := lt_of_not_ge fun h => hf l hl h x w.underlying.1
  obtain ⟨f, start, finish, step, cost, sub⟩ := route w
  let g := fun i => f (i + 1)
  let C := (range l).image g
  have diff (i j) (lt : i < j) (hj : j < l) (eq : g i = g j) : False := by
    obtain ⟨a, ha, path⟩ := sub (i + 1) (j + 1) (by omega) hj
    change f (i + 1) = f (j + 1) at eq
    rw [← eq] at path
    have min : l ≤ j + 1 - (i + 1) := Nat.find_min' e ⟨by omega, a, ha.trans hk, _, path⟩
    omega
  have inj : Set.InjOn g ↑(range l) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt | he | gt
    · exact (diff i j lt (mem_range.mp hj) eq).elim
    · exact he
    exact (diff j i gt (mem_range.mp hi) eq.symm).elim
  have size : C.card = l := (card_image_of_injOn inj).trans (card_range _)
  refine ⟨C, ⟨f, by omega, by rw [size, start, finish], by rwa [size], by rw [size]⟩,
    by omega, ?_⟩
  have eq : C ∩ T = C.filter fun i => i ∈ T := by ext; simp
  rw [eq, card_filter, show C = (range l).image g from rfl, sum_image inj]
  exact cost.le.trans hk

end Visits

variable [Fintype V] [Nonempty V] [DecidableRel D] {w : V → ℝ}
open Visits

/-- Deleting a set of high total weight forces some cycle to spend
at most k positions outside it. The least price of a surviving vertex
can count toward the deletion budget, including the case of equality. -/
theorem First.cycle_concentration (F : First D q w) (hk : 2 ≤ k) (lt : k < q)
    (ne : S.Nonempty)
    (heavy : ∀ i ∉ S, (∑ j, w j) ≤ (∑ j ∈ S, w j) + w i + k) :
    ∃ C, Cycle D C ∧ q < C.card ∧ (C \ S).card ≤ k := by
  have proper : Sᶜ ≠ univ := by
    obtain ⟨i, hi⟩ := ne
    exact fun eq => (mem_compl.mp (show i ∈ Sᶜ by rw [eq]; exact mem_univ _)) hi
  have few : ¬ Many D Sᶜ k := by
    intro h
    obtain ⟨i, hi, strict⟩ := F.strict_visit hk lt proper h
    linarith only [strict, heavy i (mem_compl.mp hi), S.sum_add_sum_compl w]
  obtain ⟨C, cycle, big, small⟩ := cycle_of_few F.free few
  exact ⟨C, cycle, big, by rwa [show C \ S = C ∩ Sᶜ by ext; simp]⟩

/-- Each price plus the least other price is strictly below the
one-step budget. In particular both ends of every degree-two row
have strictly more than the minimum price. -/
theorem First.price_pair (F : First D q w) (x : V) :
    ∃ i, i ≠ x ∧ w x + w i + ((q : ℝ) - 1) < ∑ j, w j := by
  have hq := F.cutoff
  by_contra! bad
  obtain ⟨C, _, big, few⟩ := F.cycle_concentration (by omega : 2 ≤ q - 1) (by omega)
    (singleton_nonempty x) (fun i no => by
      rw [sum_singleton, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      exact bad i (by simpa using no))
  have lower := card_sdiff_add_card_inter C {x}
  have bound := card_le_card (show C ∩ {x} ⊆ ({x} : Finset V) from inter_subset_right)
  rw [card_singleton] at bound
  omega

/-- If a set pays for all but one of its vertices, every one of
its vertices must fit on the same shortest cycle. -/
theorem First.common_cycle (F : First D q w) (size : 2 ≤ S.card) (cap : S.card < q)
    (heavy : ∀ i ∉ S, (∑ j, w j) ≤ (∑ j ∈ S, w j) + w i + (q + 1 - (S.card : ℝ))) :
    ∃ C, Cycle D C ∧ C.card = q + 1 ∧ S ⊆ C := by
  obtain ⟨C, cycle, big, few⟩ := F.cycle_concentration (by omega : 2 ≤ q + 1 - S.card)
    (by omega) (card_pos.mp (by omega : 0 < S.card)) (fun i no => by
      rw [Nat.cast_sub (by omega : S.card ≤ q + 1), Nat.cast_add, Nat.cast_one]
      exact heavy i no)
  have parts := card_sdiff_add_card_inter C S
  have top := card_le_card (show C ∩ S ⊆ S from inter_subset_right)
  have eq : C ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨C, cycle, by omega, fun i hi => (mem_inter.mp (show i ∈ C ∩ S by rw [eq]; exact hi)).1⟩

/-- At the least price every predecessor has at least three exits.
This also applies to any price within the slack q − W of the minimum. -/
theorem First.no_low_head (F : First D q w) {x y : V} (e : D x y)
    (low : ∀ i, w y ≤ w i + ((q : ℝ) - ∑ j, w j)) : 3 ≤ (outN D x).card := by
  by_contra! lt
  have eq : (outN D x).card = 2 := le_antisymm (by omega) (F.branch x)
  have mem := mem_outN.mpr e
  have size := card_erase_add_one mem
  obtain ⟨z, hz⟩ := card_eq_one.mp (show ((outN D x).erase y).card = 1 by omega)
  have mass := F.fits.2 x
  rw [← add_sum_erase _ w mem, hz, sum_singleton] at mass
  obtain ⟨i, _, strict⟩ := F.price_pair z
  linarith only [strict, low i, mass]

/-- From every outgoing neighborhood one can omit all targets
whose total price is at most the minimum plus q − W. Some cycle
still has at most q − 1 vertices outside the remaining targets. -/
theorem First.robust_contacts (F : First D q w) (x : V) (R : Finset V) (sub : R ⊆ outN D x)
    (cheap : ∀ i, (∑ j ∈ R, w j) ≤ w i + ((q : ℝ) - ∑ j, w j)) :
    ∃ C, Cycle D C ∧ q < C.card ∧ (C \ (outN D x \ R)).card ≤ q - 1 ∧
      2 ≤ (C ∩ (outN D x \ R)).card := by
  have hq := F.cutoff
  have h := F.fits.2 x
  have sum := sum_sdiff sub (f := w)
  have ne : (outN D x \ R).Nonempty := by
    obtain ⟨z, _, hz⟩ := F.price_pair x
    by_contra none
    rw [not_nonempty_iff_eq_empty.mp none, sum_empty] at sum
    linarith only [cheap z, sum, h, hz, F.pos x]
  obtain ⟨C, c, big, few⟩ := F.cycle_concentration (by omega : 2 ≤ q - 1) (by omega) ne
    (fun i _ => by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      linarith only [sum, h, cheap i])
  have eq := card_sdiff_add_card_inter C (outN D x \ R)
  exact ⟨C, c, big, few, by omega⟩

end
end LeanCH.DirectCapstone.UnitLoads
