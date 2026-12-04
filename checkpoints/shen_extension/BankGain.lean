import checkpoints.shen_extension.FloorInduction

/-!
# The gain of a bank, and a graph family that has a reducing bank

Erase a bank `B` from a graph on `U` and lower the quota by one. Row by row:

* a row outside `B` with fewer than `t` heads loses one unit of quota and
  its heads in `B`, so its shortfall changes by `(heads in B) - 1`;
* a row outside `B` with at least `t` heads and no head in `B` costs nothing
  before or after;
* a row outside `B` with at least `t` heads and `h ≥ 1` heads in `B` is short
  by at most `h - 1` afterwards.

Summed (`bank_gain`):

    shortfall_{t-1}(U - B) + |U - B| + (shortfall of the rows of B)
        ≤ shortfall_t(U) + (arcs from outside into B) + (full rows that miss B).

So `B` is reducing as soon as the arcs into `B` plus the full rows that miss
`B` come to less than `|U - B|` plus the shortfall inside `B`
(`reducing_of_gain`). In particular it is reducing when the heads in `B`
split the outside rows: at most one head each, a head for every full row,
and one short row inside `B` (`reducing_of_partition`).

No cycle condition enters; the statements hold for every cutoff.

The last section is a proved instance. The circulant on `3 t + 1` points
with steps `1 .. t`, with one point removed, has no closed walk of length
at most three, and `{t, 2 t, 3 t}` is a reducing triple in it for every `t`.
-/

namespace LeanCH.BR.FloorInduction
open Finset BRq2 BRq3 Closure.DeficitLevels BankAverage

/-- A bank of `q` labels whose removal, with the quota lowered by one,
strictly lowers the shortfall. -/
def Reducing (q t : ℕ) (E : CH.Digraph) (U : Finset ℕ) : Prop :=
  ∃ B ⊆ U, B.card = q ∧ total (t-1) E (U \ B) + 1 ≤ total t E U

/-- **The top size from a reducing bank.** -/
theorem top_of_reducing {q t : ℕ} (hq : 1 ≤ q) (ht : 2 ≤ t)
    (law : ShortfallFloor q (t-1) (t-1)) {E : CH.Digraph} {U : Finset ℕ}
    (size : U.card = q * t) (free : QFree E U q) (bank : Reducing q t E U) :
    t ≤ total t E U := by
  obtain ⟨B, sub, card, drop⟩ := bank
  have left : (U \ B).card = q * (t-1) := by
    rw [card_sdiff_of_subset sub, card, size]
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp [Nat.mul_succ]
  have room : 1 ≤ q * (t-1) := Nat.mul_pos hq (by omega)
  have base := law E (U \ B) (card_pos.mp (by omega)) (by omega)
    (free.mono_set sdiff_subset)
  omega

/-- The triangle case: the floor on `3 t` labels follows from the floor one
quota down once every graph that is not a host has a reducing triple. -/
theorem triangle_top {t : ℕ} (ht : 2 ≤ t) (law : ShortfallFloor 3 (t-1) (t-1))
    {E : CH.Digraph} {U : Finset ℕ} (size : U.card = 3 * t) (free : QFree E U 3)
    (bank : (∃ u ∈ U, (outN E U u).card < t) → Reducing 3 t E U) : t ≤ total t E U := by
  have live : U.Nonempty := card_pos.mp (by omega)
  by_cases host : ∀ u ∈ U, t ≤ (outN E U u).card
  · have := triangle_of_floor free host live ht law
    omega
  · push Not at host
    exact top_of_reducing (by decide) ht law size free (bank host)

/-- info: 'LeanCH.BR.FloorInduction.top_of_reducing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms top_of_reducing
/-- info: 'LeanCH.BR.FloorInduction.triangle_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangle_top

end LeanCH.BR.FloorInduction

namespace LeanCH.BR.BankGain
open Finset BRq2 BRq3 Closure.DeficitLevels BankAverage FloorInduction

/-- The heads of a row split into those outside the bank and those inside it. -/
theorem outN_split {E : CH.Digraph} {U B : Finset ℕ} (sub : B ⊆ U) (u : ℕ) :
    (outN E U u).card = (outN E (U \ B) u).card + (outN E B u).card := by
  classical
  have cover : outN E U u = outN E (U \ B) u ∪ outN E B u := by
    ext z
    simp only [mem_union, mem_outN, mem_sdiff]
    constructor
    · rintro ⟨zu, h⟩
      by_cases zb : z ∈ B
      · exact Or.inr ⟨zb, h⟩
      · exact Or.inl ⟨⟨zu, zb⟩, h⟩
    · rintro (⟨⟨zu, _⟩, h⟩ | ⟨zb, h⟩)
      · exact ⟨zu, h⟩
      · exact ⟨sub zb, h⟩
  rw [cover, card_union_of_disjoint]
  rw [disjoint_left]
  intro z h1 h2
  exact (mem_sdiff.mp (mem_outN.mp h1).1).2 (mem_outN.mp h2).1

/-- One row outside the bank. -/
theorem row_gain {E : CH.Digraph} {U B : Finset ℕ} {t : ℕ} (sub : B ⊆ U) (u : ℕ) :
    cost (t-1) E (U \ B) u + 1 ≤ cost t E U u + ((outN E B u).card +
      (if t ≤ (outN E U u).card ∧ (outN E B u).card = 0 then 1 else 0)) := by
  have s := outN_split (E := E) sub u
  unfold cost
  split <;> omega

/-- The rows outside the bank that have at least `t` heads and none in the bank. -/
def missed (t : ℕ) (E : CH.Digraph) (U B : Finset ℕ) : Finset ℕ :=
  (U \ B).filter (fun u => t ≤ (outN E U u).card ∧ (outN E B u).card = 0)

/-- The gain inequality with the two outside terms kept row by row. -/
theorem bank_gain_rows {E : CH.Digraph} {U B : Finset ℕ} {t : ℕ} (sub : B ⊆ U) :
    total (t-1) E (U \ B) + (U \ B).card + ∑ u ∈ B, cost t E U u ≤
      total t E U + ∑ u ∈ U \ B, ((outN E B u).card +
        (if t ≤ (outN E U u).card ∧ (outN E B u).card = 0 then 1 else 0)) := by
  classical
  have rows : ∑ u ∈ U \ B, (cost (t-1) E (U \ B) u + 1) ≤
      ∑ u ∈ U \ B, (cost t E U u + ((outN E B u).card +
        (if t ≤ (outN E U u).card ∧ (outN E B u).card = 0 then 1 else 0))) :=
    sum_le_sum fun u _ => row_gain sub u
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at rows
  have lhs : total (t-1) E (U \ B) = ∑ u ∈ U \ B, cost (t-1) E (U \ B) u := rfl
  have split : ∑ u ∈ U \ B, cost t E U u + ∑ u ∈ B, cost t E U u = total t E U := by
    unfold total
    exact sum_sdiff sub
  omega

/-- **The gain of a bank.** -/
theorem bank_gain {E : CH.Digraph} {U B : Finset ℕ} {t : ℕ} (sub : B ⊆ U) :
    total (t-1) E (U \ B) + (U \ B).card + ∑ u ∈ B, cost t E U u ≤
      total t E U + ∑ u ∈ U \ B, (outN E B u).card + (missed t E U B).card := by
  classical
  have rows := bank_gain_rows (E := E) (t := t) sub
  rw [sum_add_distrib] at rows
  have miss : ∑ u ∈ U \ B, (if t ≤ (outN E U u).card ∧ (outN E B u).card = 0 then 1 else 0) =
      (missed t E U B).card := by
    unfold missed
    rw [card_filter]
  omega

/-- A bank is reducing when the arcs into it and the full rows that miss it
come to less than the rows outside plus the shortfall inside. -/
theorem reducing_of_gain {q t : ℕ} {E : CH.Digraph} {U B : Finset ℕ}
    (sub : B ⊆ U) (card : B.card = q)
    (gain : ∑ u ∈ U \ B, (outN E B u).card + (missed t E U B).card + 1 ≤
      (U \ B).card + ∑ u ∈ B, cost t E U u) : Reducing q t E U :=
  ⟨B, sub, card, by
    have := bank_gain (E := E) (t := t) sub
    omega⟩

/-- **A bank whose heads split the outside rows is reducing.** Every row
outside has at most one head in the bank, every row outside with at least
`t` heads has one, and some row of the bank is short. -/
theorem reducing_of_partition {q t : ℕ} {E : CH.Digraph} {U B : Finset ℕ}
    (sub : B ⊆ U) (card : B.card = q)
    (once : ∀ u ∈ U \ B, (outN E B u).card ≤ 1)
    (hit : ∀ u ∈ U \ B, t ≤ (outN E U u).card → (outN E B u).card ≠ 0)
    (short : ∃ b ∈ B, (outN E U b).card < t) : Reducing q t E U := by
  classical
  obtain ⟨b, bB, low⟩ := short
  have rows := bank_gain_rows (E := E) (t := t) sub
  have each : ∑ u ∈ U \ B, ((outN E B u).card +
      (if t ≤ (outN E U u).card ∧ (outN E B u).card = 0 then 1 else 0)) ≤
      ∑ _u ∈ U \ B, 1 := by
    refine sum_le_sum fun u um => ?_
    have o := once u um
    split
    · rename_i both
      exact absurd both.2 (hit u um both.1)
    · omega
  rw [sum_const, smul_eq_mul, mul_one] at each
  have inside : cost t E U b ≤ ∑ u ∈ B, cost t E U u :=
    single_le_sum (f := fun u => cost t E U u) (fun _ _ => Nat.zero_le _) bB
  have pos : 1 ≤ cost t E U b := by
    unfold cost
    omega
  exact ⟨B, sub, card, by omega⟩

/-! ### A proved instance: the circulant with one point removed -/

/-- The circulant on the residues modulo `3 t + 1` with steps `1 .. t`,
written on the labels `0 .. 3 t`. -/
def circ (t : ℕ) : CH.Digraph :=
  fun u v => decide (u < v ∧ v ≤ u + t ∨ (u ≤ 3 * t ∧ v + 3 * t + 1 ≤ u + t))

theorem circ_arc {t u v : ℕ} :
    circ t u v = true ↔ (u < v ∧ v ≤ u + t ∨ (u ≤ 3 * t ∧ v + 3 * t + 1 ≤ u + t)) := by
  unfold circ
  exact decide_eq_true_iff

/-- A walk of `m` arcs advances by between `m` and `m t` steps around the cycle. -/
theorem circ_walk {t : ℕ} {W : Finset ℕ} {a b m : ℕ} (w : Walk (circ t) W a b m) :
    ∃ k s, b + k * (3 * t + 1) = a + s ∧ m ≤ s ∧ s ≤ m * t := by
  induction w with
  | refl a => exact ⟨0, 0, by simp, le_refl _, by simp⟩
  | @step a b c n _ hab _ ih =>
    obtain ⟨k, s, eq, lo, hi⟩ := ih
    have top : (n + 1) * t = n * t + t := Nat.succ_mul n t
    rcases circ_arc.mp hab with ⟨lt, le⟩ | ⟨small, wrap⟩
    · exact ⟨k, s + (b - a), by omega, by omega, by omega⟩
    · refine ⟨k + 1, s + (b + 3 * t + 1 - a), ?_, by omega, by omega⟩
      have : (k + 1) * (3 * t + 1) = k * (3 * t + 1) + (3 * t + 1) := Nat.succ_mul k _
      omega

/-- The circulant has no closed walk of length at most three, on any label set. -/
theorem circ_free (t : ℕ) (W : Finset ℕ) : QFree (circ t) W 3 := by
  intro a l one three w
  obtain ⟨k, s, eq, lo, hi⟩ := circ_walk w
  have cap : l * t ≤ 3 * t := Nat.mul_le_mul_right t three
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · simp at eq
    omega
  · have : 3 * t + 1 ≤ k * (3 * t + 1) := Nat.le_mul_of_pos_left _ pos
    omega

/-- **The instance.** In the circulant with the point `0` removed, the
triple `{t, 2 t, 3 t}` is reducing, for every `t`. -/
theorem circ_reducing {t : ℕ} (ht : 1 ≤ t) : Reducing 3 t (circ t) (Icc 1 (3 * t)) := by
  classical
  have three : ({t, 2 * t, 3 * t} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]
      omega
    · simp only [mem_insert, mem_singleton]
      omega
  have one : ∀ u ∈ Icc 1 (3 * t) \ ({t, 2 * t, 3 * t} : Finset ℕ),
      (outN (circ t) ({t, 2 * t, 3 * t} : Finset ℕ) u).card = 1 := by
    intro u um
    simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton] at um
    obtain ⟨⟨lo, hi⟩, out⟩ := um
    rw [card_eq_one]
    by_cases c1 : u < t
    · refine ⟨t, ?_⟩
      ext z
      simp only [mem_outN, mem_insert, mem_singleton, circ_arc]
      omega
    by_cases c2 : u < 2 * t
    · refine ⟨2 * t, ?_⟩
      ext z
      simp only [mem_outN, mem_insert, mem_singleton, circ_arc]
      omega
    · refine ⟨3 * t, ?_⟩
      ext z
      simp only [mem_outN, mem_insert, mem_singleton, circ_arc]
      omega
  refine reducing_of_partition ?_ three (fun u um => (one u um).le)
    (fun u um _ => by rw [one u um]; exact one_ne_zero) ⟨3 * t, by simp, ?_⟩
  · intro z
    simp only [mem_insert, mem_singleton, mem_Icc]
    omega
  · have sub : outN (circ t) (Icc 1 (3 * t)) (3 * t) ⊆ Icc 1 (t - 1) := by
      intro z zm
      obtain ⟨zu, arc⟩ := mem_outN.mp zm
      have := circ_arc.mp arc
      simp only [mem_Icc] at zu ⊢
      omega
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega

/-- End to end, with the floor one quota down as the only premise: the
circulant with one point removed has shortfall at least `t`. -/
theorem circ_floor {t : ℕ} (ht : 2 ≤ t) (law : ShortfallFloor 3 (t-1) (t-1)) :
    t ≤ total t (circ t) (Icc 1 (3 * t)) :=
  top_of_reducing (by decide) ht law (by simp) (circ_free t _) (circ_reducing (by omega))

/-- No premise left: seven points, steps one and two, one point removed. -/
theorem circ_two : 2 ≤ total 2 (circ 2) (Icc 1 6) :=
  circ_floor (t := 2) (by decide) (floor_one 3)

/-- info: 'LeanCH.BR.BankGain.bank_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bank_gain
/-- info: 'LeanCH.BR.BankGain.reducing_of_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reducing_of_gain
/-- info: 'LeanCH.BR.BankGain.reducing_of_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reducing_of_partition
/-- info: 'LeanCH.BR.BankGain.circ_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circ_free
/-- info: 'LeanCH.BR.BankGain.circ_reducing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circ_reducing
/-- info: 'LeanCH.BR.BankGain.circ_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circ_floor
/-- info: 'LeanCH.BR.BankGain.circ_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circ_two
end LeanCH.BR.BankGain
