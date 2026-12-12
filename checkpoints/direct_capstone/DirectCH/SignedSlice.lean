import checkpoints.direct_capstone.DirectCH.PairedCuts

/-! # Signed tests at shifts proportional to total mass

At cutoff at least three, opposite signs must be adjacent in a rank-one
nonedge test. Along an arc joining two labels of one sign, the absolute
weight of opposite-sign successors can only decrease. Grouping by sign and
this weight reduces any strict signed failure to a clipped scalar failure
on a single induced subgraph. Mixed signs give a strict drop in order.
The argument covers every ratio l with l² + 1 ≤ ql, including one.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.SignedSlice

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {q : ℕ} {D : V → V → Prop} [DecidableRel D]
  {x : V → ℝ} {l t : ℝ}

private def side (r : ℝ) : ℝ := if r < 0 then -1 else 1

private lemma side_mul (r : ℝ) : side r * r = |r| := by
  unfold side
  split
  · rw [abs_of_neg ‹_›, neg_one_mul]
  · rw [abs_of_nonneg (le_of_not_gt ‹_›), one_mul]

private lemma mul_abs_side (r : ℝ) : |r| * side r = r := by
  unfold side
  split
  · rw [abs_of_neg ‹_›]; ring
  · rw [abs_of_nonneg (le_of_not_gt ‹_›), mul_one]

private lemma side_sq (r : ℝ) : side r ^ 2 = 1 := by
  unfold side
  split <;> norm_num

private lemma same (u v : ℝ) (h : side u = side v) : |u| * |v| = u * v := by
  rw [← side_mul u, ← side_mul v, h]
  linear_combination u * v * side_sq v

private lemma opposite (u v : ℝ) (h : side u ≠ side v) : |u| * |v| = -(u * v) := by
  have he : side u = -side v := by
    unfold side at *
    split_ifs at * <;> first | contradiction | norm_num
  rw [← side_mul u, ← side_mul v, he]
  linear_combination -u * v * side_sq v

private def live (x : V → ℝ) : Finset V := univ.filter fun i => x i ≠ 0

private lemma active {i : V} (hi : i ∈ live x) : x i ≠ 0 := (mem_filter.mp hi).2

private lemma restrict (x : V → ℝ) (f : V → ℝ) (zero : ∀ i, x i = 0 → f i = 0) :
    ∑ i ∈ live x, f i = ∑ i, f i := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact zero _ (by simpa [live] using hi)

private def cross (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (i j : V) : ℝ :=
  if D i j ∧ side (x i) ≠ side (x j) then |x j| else 0

private def key (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (i : V) : ℝ × ℝ :=
  (side (x i), ∑ j ∈ live x, cross D x i j)

private def lower (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (c : ℝ × ℝ) (j : V) : ℝ :=
  if c.1 = side (x j) ∧ (key D x j).2 < c.2 then |x j| else 0

private def shift (q : ℕ) (t : ℝ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (c : ℝ × ℝ) : ℝ :=
  c.1 * t + (q : ℝ) * (c.2 - ∑ j ∈ live x, lower D x c j)

private def classes (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) :=
  (live x).image (key D x)

private def block (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (c : ℝ × ℝ) :=
  (live x).filter fun i => key D x i = c

private def mass (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (c : ℝ × ℝ) :=
  ∑ i ∈ block D x c, |x i|

private lemma grouped (D : V → V → Prop) [DecidableRel D] (x f : V → ℝ) :
    ∑ c ∈ classes D x, ∑ i ∈ block D x c, f i = ∑ i ∈ live x, f i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem (key D x) hi) f

private lemma joined (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    {i j : V} (hi : i ∈ live x) (hj : j ∈ live x) (h : side (x i) ≠ side (x j)) :
    D i j ∨ D j i := by
  by_contra! n
  have pos := mul_pos (abs_pos.mpr (active hi)) (abs_pos.mpr (active hj))
  rw [opposite _ _ h] at pos
  exact (not_lt.mpr (hn i j (fun e => h (e ▸ rfl)) n.1 n.2)) (neg_pos.mp pos)

private lemma down (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    {i j : V} (hi : i ∈ live x) (e : D i j) (s : side (x i) = side (x j)) :
    (key D x j).2 ≤ (key D x i).2 := by
  refine sum_le_sum fun k hk => ?_
  unfold cross
  by_cases h : D j k ∧ side (x j) ≠ side (x k)
  · have neq : side (x i) ≠ side (x k) := s ▸ h.2
    have edge : D i k := (joined hn hi hk neq).resolve_right fun z =>
      hf 3 (by decide) hq i ⟨j, e, k, h.1, i, z, rfl⟩
    rw [ite_eq_left h, ite_eq_left ⟨edge, neq⟩]
  rw [ite_eq_right h]
  split <;> simp

private def transfer (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (i j : V) : ℝ :=
  |x i| * (cross D x i j - lower D x (key D x i) j)

private lemma pair (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    {i j : V} (hi : i ∈ live x) (hj : j ∈ live x) :
    transfer D x i j + transfer D x j i =
      (if key D x j = key D x i then |x i| * |x j| else 0) - x i * x j := by
  have si : (key D x i).1 = side (x i) := rfl
  have sj : (key D x j).1 = side (x j) := rfl
  by_cases h : side (x i) = side (x j)
  · have eq : key D x j = key D x i ↔ (key D x j).2 = (key D x i).2 :=
      ⟨fun u => congrArg Prod.snd u, fun u => Prod.ext h.symm u⟩
    rcases lt_trichotomy (key D x j).2 (key D x i).2 with t | t | t
    · simp only [transfer, cross, lower, si, sj, h, eq, t, t.ne, not_lt.mpr t.le,
        ne_eq, not_true_eq_false, and_false, true_and, ↓reduceIte]
      linear_combination -(same _ _ h)
    · simp only [transfer, cross, lower, si, sj, h, eq, t, lt_self_iff_false,
        ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      linear_combination -(same _ _ h)
    · simp only [transfer, cross, lower, si, sj, h, eq, t, t.ne', not_lt.mpr t.le,
        ne_eq, not_true_eq_false, and_false, true_and, ↓reduceIte]
      linear_combination -(same _ _ h)
  have neq : key D x j ≠ key D x i := fun e => h (congrArg Prod.fst e.symm)
  rcases joined hn hi hj h with e | e
  · have e' : ¬ D j i := fun t => hf 2 (by decide) (by omega) i ⟨j, e, i, t, rfl⟩
    simp [transfer, cross, lower, si, sj, neq, h, Ne.symm h, e, e', opposite _ _ h]
  · have e' : ¬ D i j := fun t => hf 2 (by decide) (by omega) j ⟨i, e, j, t, rfl⟩
    simp [transfer, cross, lower, si, sj, neq, h, Ne.symm h, e, e']
    linear_combination opposite _ _ h

private lemma class_diagonal (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) :
    (∑ i ∈ live x, ∑ j ∈ live x,
      if key D x j = key D x i then |x i| * |x j| else 0) =
      ∑ c ∈ classes D x, mass D x c ^ 2 := by
  rw [← grouped D x]
  refine sum_congr rfl fun c _ => ?_
  rw [mass, sq, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2, mul_sum, block, sum_filter]

private lemma balance (t : ℝ) (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j) :
    2 * (∑ c ∈ classes D x, mass D x c * shift q t D x c) =
      (q : ℝ) * (∑ c ∈ classes D x, mass D x c ^ 2) -
      (q : ℝ) * (∑ i, x i) ^ 2 + 2 * t * ∑ i, x i := by
  have total : ∑ i ∈ live x, x i = ∑ i, x i := restrict x x (fun _ hi => hi)
  have h := sum_congr (s₁ := live x) rfl fun i hi =>
    sum_congr (s₁ := live x) rfl fun j hj => pair hq hf hn hi hj
  simp only [sum_add_distrib, sum_sub_distrib] at h
  rw [class_diagonal, ← sum_mul_sum, total,
    sum_comm (f := fun i j => transfer D x j i)] at h
  have val :
      (∑ c ∈ classes D x, mass D x c * shift q t D x c) =
        ∑ i ∈ live x, (x i * t + (q : ℝ) * ∑ j ∈ live x, transfer D x i j) := by
    rw [← grouped D x]
    refine sum_congr rfl fun c _ => ?_
    rw [mass, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← (mem_filter.mp hi).2]
    unfold shift transfer
    rw [← mul_sum, sum_sub_distrib, mul_add, ← mul_assoc, show (key D x i).1 =
      side (x i) from rfl, mul_abs_side]
    change _ + _ * (_ * ((∑ j ∈ live x, cross D x i j) - _)) = _
    ring
  rw [val, sum_add_distrib, ← sum_mul, total, ← mul_sum]
  linear_combination (q : ℝ) * h

private lemma quotient (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (dir : t = 0 ∨ ∃ i, 0 < x i * t) :
    (∑ c ∈ classes D x, mass D x c ^ 2) + t ^ 2 ≤
      (∑ c ∈ classes D x, (max (shift q t D x c) 0) ^ 2) + (∑ i, x i) ^ 2 +
      (t - l * ∑ i, x i) ^ 2 / (l * ((q : ℝ) - l)) := by
  have lp : 0 ≤ l := by
    by_contra! neg
    nlinarith only [hl, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) neg.le, sq_nonneg l]
  let cost := (t - l * ∑ i, x i) ^ 2 / (l * ((q : ℝ) - l))
  have factor : 1 ≤ l * ((q : ℝ) - l) := by linarith only [hl]
  have mul_cost : l * ((q : ℝ) - l) * cost = (t - l * ∑ i, x i) ^ 2 :=
    mul_div_cancel₀ _ (by linarith only [factor])
  by_cases high : (∑ i, x i) ^ 2 + cost ≤ ∑ c ∈ classes D x, mass D x c ^ 2
  · have bound (c : ℝ × ℝ) :
        l * (2 * (mass D x c * shift q t D x c)) ≤
          l ^ 2 * mass D x c ^ 2 + (max (shift q t D x c) 0) ^ 2 := by
      have h0 : 0 ≤ mass D x c := sum_nonneg fun _ _ => abs_nonneg _
      have step := mul_le_mul_of_nonneg_left (le_max_left (shift q t D x c) 0) (mul_nonneg lp h0)
      nlinarith only [step, sq_nonneg (l * mass D x c - max (shift q t D x c) 0)]
    have h := sum_le_sum (s := classes D x) fun c _ => bound c
    rw [← mul_sum, ← mul_sum, balance t hq hf hn, sum_add_distrib, ← mul_sum] at h
    have charge := mul_nonneg (sub_nonneg.mpr factor) (sub_nonneg.mpr high)
    change _ ≤ _ + cost
    nlinarith only [h, charge, mul_cost]
  change _ ≤ _ + cost
  have enough : t ^ 2 ≤ ∑ c ∈ classes D x, (max (shift q t D x c) 0) ^ 2 := by
    rcases dir with h0 | ⟨a, ha⟩
    · rw [h0, zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    let S := (live x).filter fun i => 0 < side (x i) * t
    have hex : S.Nonempty := by
      have a0 : x a ≠ 0 := left_ne_zero_of_mul ha.ne'
      have pos : 0 < side (x a) * t := pos_of_mul_pos_right
        (by rw [← mul_assoc, mul_abs_side]; exact ha : 0 < |x a| * (side (x a) * t))
        (abs_nonneg _)
      exact ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, a0⟩, pos⟩⟩
    obtain ⟨i, hi, least⟩ := exists_min_image S (fun j => (key D x j).2) hex
    obtain ⟨hi', pos⟩ := mem_filter.mp hi
    have zero : ∑ j ∈ live x, lower D x (key D x i) j = 0 := by
      refine sum_eq_zero fun j hj => ?_
      unfold lower
      apply ite_eq_right
      rintro ⟨eq, lt⟩
      have he : side (x i) = side (x j) := eq
      exact lt.not_ge (least j (mem_filter.mpr ⟨hj, he ▸ pos⟩))
    have lo : side (x i) * t ≤ max (shift q t D x (key D x i)) 0 := by
      refine le_trans ?_ (le_max_left _ _)
      rw [shift, zero, sub_zero]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
        by unfold cross; split <;> simp))
    have sqle := pow_le_pow_left₀ pos.le lo 2
    rw [mul_pow, side_sq, one_mul] at sqle
    exact le_trans sqle
      (single_le_sum (f := fun c => max (shift q t D x c) 0 ^ 2)
        (fun _ _ => sq_nonneg _) (mem_image_of_mem (key D x) hi'))
  linarith only [enough, le_of_not_ge high]

private lemma row_entry (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    {i j : V} (hi : i ∈ live x) :
    side (x i) * (if D i j then x j else 0) + cross D x i j ≤
      (if key D x j = key D x i then (if D i j then |x j| else 0) else 0) +
      lower D x (key D x i) j := by
  have si : (key D x i).1 = side (x i) := rfl
  have nonneg : 0 ≤ lower D x (key D x i) j := by unfold lower; split <;> simp
  by_cases e : D i j
  · by_cases h : side (x i) = side (x j)
    · rcases (down hq hf hn hi e h).eq_or_lt with eq | lt
      · have he : key D x j = key D x i := Prod.ext h.symm eq
        simp only [e, he, cross, h, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        simpa only [h, side_mul] using le_add_of_nonneg_right (a := |x j|) nonneg
      · have he : key D x j ≠ key D x i := fun v => lt.ne (congrArg Prod.snd v)
        simp [cross, lower, he, e, si, h, lt, side_mul]
    · have hh : side (x i) = -side (x j) := by
        unfold side at *
        split_ifs at * <;> first | contradiction | norm_num
      have le : 0 ≤ (if key D x j = key D x i then (if D i j then |x j| else 0) else 0) := by
        split_ifs <;> simp
      rw [ite_eq_left e, cross, ite_eq_left ⟨e, h⟩, hh, neg_mul, side_mul, neg_add_cancel]
      exact add_nonneg le nonneg
  · simp [e, cross, nonneg]

private def localLoad (D : V → V → Prop) [DecidableRel D] (x : V → ℝ)
    (S : Finset V) (i : V) : ℝ := ∑ j ∈ S, if D i j then |x j| else 0

private def residual (q : ℕ) (t : ℝ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (i : V) :=
  t - (q : ℝ) * ∑ j ∈ outN D i, x j

private lemma compare_row (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    {c : ℝ × ℝ} {i : V} (hi : i ∈ block D x c) :
    max (max (shift q t D x c) 0 - (q : ℝ) * localLoad D x (block D x c) i) 0 ^ 2 ≤
      residual q t D x i ^ 2 := by
  obtain ⟨active_i, hc⟩ := mem_filter.mp hi
  subst c
  have he := sum_le_sum (s := live x) fun j _ => row_entry hq hf hn (j := j) active_i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, restrict x _ (by
    intro j hj
    simp [hj]), ← sum_outN_eq] at he
  have comp : shift q t D x (key D x i) - (q : ℝ) * localLoad D x (block D x (key D x i)) i ≤
      side (x i) * residual q t D x i := by
    unfold shift residual localLoad block
    rw [sum_filter]
    change side (x i) * _ + (q : ℝ) * ((∑ j ∈ live x, cross D x i j) - _) - _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have lo : 0 ≤ localLoad D x (block D x (key D x i)) i :=
    sum_nonneg fun _ _ => by split <;> simp
  have clip : max (max (shift q t D x (key D x i)) 0 -
      (q : ℝ) * localLoad D x (block D x (key D x i)) i) 0 ≤
      |side (x i) * residual q t D x i| := by
    apply max_le _ (abs_nonneg _)
    rw [sub_le_iff_le_add]
    refine max_le (sub_le_iff_le_add.mp (comp.trans (le_abs_self _))) ?_
    exact add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) lo)
  have h := pow_le_pow_left₀ (le_max_right _ _) clip 2
  rwa [sq_abs, mul_pow, side_sq, one_mul] at h

private def losses (q : ℕ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ)
    (S : Finset V) (t : ℝ) : ℝ :=
  ∑ i ∈ S, max (t - (q : ℝ) * localLoad D x S i) 0 ^ 2

private lemma failing_block (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (dir : t = 0 ∨ ∃ i, 0 < x i * t)
    (bad : normUsqShift q D x t +
      (t - l * ∑ i, x i) ^ 2 / (l * ((q : ℝ) - l)) < 0) :
    ∃ c ∈ classes D x,
      losses q D x (block D x c) (max (shift q t D x c) 0) + mass D x c ^ 2 <
      (∑ i ∈ block D x c, x i ^ 2) + max (shift q t D x c) 0 ^ 2 := by
  have energy : (∑ i, residual q t D x i ^ 2) + (∑ i, x i) ^ 2 +
      (t - l * ∑ i, x i) ^ 2 / (l * ((q : ℝ) - l)) < (∑ i, x i ^ 2) + t ^ 2 := by
    unfold normUsqShift at bad
    unfold residual
    linarith only [bad]
  have live_le : (∑ i ∈ live x, residual q t D x i ^ 2) ≤ ∑ i, residual q t D x i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have step : (∑ c ∈ classes D x, losses q D x (block D x c) (max (shift q t D x c) 0)) ≤
      ∑ i ∈ live x, residual q t D x i ^ 2 := by
    rw [← grouped D x]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ hi => compare_row hq hf hn hi
  apply exists_lt_of_sum_lt
  rw [sum_add_distrib, sum_add_distrib, grouped, restrict x _ (by
    intro i hi
    simp [hi])]
  linarith only [step, live_le, energy, quotient hq hf hn hl dir]

omit [Fintype V] in
private lemma shift_pos {S : Finset V} {t : ℝ}
    (h : losses q D x S t + (∑ i ∈ S, |x i|) ^ 2 < (∑ i ∈ S, x i ^ 2) + t ^ 2)
    (ht : 0 ≤ t) : 0 < t := by
  rcases ht.eq_or_lt with e | e
  · have hn : 0 ≤ losses q D x S t := sum_nonneg fun _ _ => sq_nonneg _
    have hb : (∑ i ∈ S, x i ^ 2) ≤ (∑ i ∈ S, |x i|) ^ 2 := by
      rw [sq, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [← sq_abs (x i), sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) hi) (abs_nonneg _)
    subst t
    linarith
  exact e

omit [Fintype V] in
private lemma two (hq : 3 ≤ q) (hf : IsQFree D q) {S : Finset V} {t : ℝ}
    (hs : S.Nonempty) (ht : 0 < t)
    (h : losses q D x S t + (∑ i ∈ S, |x i|) ^ 2 < (∑ i ∈ S, x i ^ 2) + t ^ 2) :
    2 ≤ S.card := by
  by_contra! not_two
  have pos := card_pos.mpr hs
  obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  simp [losses, localLoad, isQFree_irrefl (by omega : 1 ≤ q) hf i, ht.le, sq_abs] at h
  linarith

omit [Fintype V] in
private lemma induced {S : Finset V} {t : ℝ}
    (h : losses q D x S t + (∑ i ∈ S, |x i|) ^ 2 < (∑ i ∈ S, x i ^ 2) + t ^ 2) :
    normUsqShiftPos (q : ℝ) (fun i j : S => D i j) (fun i => |x i|) t < 0 := by
  have row (i : S) :
      (∑ j ∈ outN (fun i j : S => D i j) i, |x j|) = localLoad D x S i := by
    rw [sum_outN_eq]
    exact sum_coe_sort S (fun j => if D i j then |x j| else 0)
  unfold normUsqShiftPos
  simp_rw [row, sq_abs]
  rw [sum_coe_sort S (fun i => max (t - (q : ℝ) * localLoad D x S i) 0 ^ 2),
    sum_coe_sort S (fun i => |x i|), sum_coe_sort S (fun i => x i ^ 2)]
  unfold losses at h
  linarith only [h]

/-- A signed failure after the shift penalty yields a positive clipped failure on
one induced subgraph. Every price there is the absolute value of its original
price, and the original prices on that subgraph have a common strict sign. -/
theorem exists_penalized_failure (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (dir : t = 0 ∨ ∃ i, 0 < x i * t)
    (bad : normUsqShift q D x t +
      (t - l * ∑ i, x i) ^ 2 / (l * ((q : ℝ) - l)) < 0) :
    ∃ S : Finset V, 2 ≤ S.card ∧
      ((∀ i ∈ S, 0 < x i) ∨ (∀ i ∈ S, x i < 0)) ∧
      ∃ t : ℝ, 0 < t ∧
        normUsqShiftPos (q : ℝ) (fun i j : S => D i j) (fun i => |x i|) t < 0 := by
  obtain ⟨c, hc, h⟩ := failing_block hq hf hn hl dir bad
  have ht := shift_pos h (le_max_right _ _)
  obtain ⟨i, hi, hi'⟩ := mem_image.mp hc
  have hs : (block D x c).Nonempty := ⟨i, mem_filter.mpr ⟨hi, hi'⟩⟩
  refine ⟨block D x c, two hq hf hs ht h, ?_, _, ht, induced h⟩
  have eq (j : V) (hj : j ∈ block D x c) : side (x j) = side (x i) :=
    congrArg Prod.fst ((mem_filter.mp hj).2.trans hi'.symm)
  by_cases e : x i < 0
  · right
    intro j hj
    by_contra ne
    have test := eq j hj
    norm_num [side, e, ne] at test
  left
  intro j hj
  have hne := active (mem_filter.mp hj).1
  rcases lt_or_gt_of_ne hne with lt | gt
  · have test := eq j hj
    norm_num [side, e, lt] at test
  exact gt

/-- A signed failure at an admissible shift yields a positive clipped failure on
one induced subgraph. Every price there is the absolute value of its original
price, and the original prices on that subgraph have a common strict sign. -/
theorem exists_window_failure (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (bad : normUsqShift q D x (l * ∑ i, x i) < 0) :
    ∃ S : Finset V, 2 ≤ S.card ∧
      ((∀ i ∈ S, 0 < x i) ∨ (∀ i ∈ S, x i < 0)) ∧
      ∃ t : ℝ, 0 < t ∧
        normUsqShiftPos (q : ℝ) (fun i j : S => D i j) (fun i => |x i|) t < 0 := by
  have dir : l * (∑ i, x i) = 0 ∨ ∃ i, 0 < x i * (l * ∑ j, x j) := by
    by_cases h : ∑ i, x i = 0
    · exact .inl (by rw [h, mul_zero])
    right
    have lp : 0 < l := by
      by_contra! neg
      linarith only [hl, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) neg, sq_nonneg l]
    by_contra! no
    have e := sum_nonpos (s := univ) fun i _ => no i
    rw [← sum_mul, mul_left_comm, ← sq] at e
    exact (mul_pos lp (sq_pos_of_ne_zero h)).not_ge e
  exact exists_penalized_failure hq hf hn hl dir (by simpa using bad)

/-- At the fixed slice the shift equals the signed total. -/
theorem exists_clipped_failure (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    (bad : normUsqShift q D x (∑ i, x i) < 0) :
    ∃ S : Finset V, 2 ≤ S.card ∧
      ((∀ i ∈ S, 0 < x i) ∨ (∀ i ∈ S, x i < 0)) ∧
      ∃ t : ℝ, 0 < t ∧
        normUsqShiftPos (q : ℝ) (fun i j : S => D i j) (fun i => |x i|) t < 0 := by
  have hl : (1 : ℝ) ^ 2 + 1 ≤ (q : ℝ) * 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  exact exists_window_failure hq hf hn hl (by simpa using bad)

/-- For mixed signs the new support is strictly smaller. -/
theorem exists_proper_clipped_failure (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    (hp : ∃ i, 0 < x i) (hm : ∃ i, x i < 0)
    (bad : normUsqShift q D x (∑ i, x i) < 0) :
    ∃ S : Finset V, 2 ≤ S.card ∧ S.card < Fintype.card V ∧
      ((∀ i ∈ S, 0 < x i) ∨ (∀ i ∈ S, x i < 0)) ∧
      ∃ t : ℝ, 0 < t ∧
        normUsqShiftPos (q : ℝ) (fun i j : S => D i j) (fun i => |x i|) t < 0 := by
  obtain ⟨S, hS, sign, w⟩ := exists_clipped_failure hq hf hn bad
  refine ⟨S, hS, ?_, sign, w⟩
  rw [← card_univ]
  apply card_lt_card
  refine ⟨subset_univ S, fun incl => ?_⟩
  rcases sign with pos | neg
  · obtain ⟨i, hi⟩ := hm
    exact (pos i (incl (mem_univ i))).asymm hi
  obtain ⟨i, hi⟩ := hp
  exact hi.asymm (neg i (incl (mem_univ i)))

/-- Hence at the first order where fractional copositivity could fail, a
signed rank-one obstruction to the slice cannot have mixed signs. -/
theorem nonneg_of_smaller (hq : 3 ≤ q) (hf : IsQFree D q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j)
    (hp : ∃ i, 0 < x i) (hm : ∃ i, x i < 0)
    (prior : ∀ m, 2 ≤ m → m < Fintype.card V → MSubFracCopos q m) :
    0 ≤ normUsqShift q D x (∑ i, x i) := by
  by_contra! bad
  obtain ⟨S, hs, lt, sign, t, ht, h⟩ := exists_proper_clipped_failure hq hf hn hp hm bad
  have pos (i : S) : 0 < |x i| := by
    rcases sign with p | n
    · exact abs_pos.mpr (p i i.property).ne'
    exact abs_pos.mpr (n i i.property).ne
  have card : Fintype.card S = S.card := Fintype.card_coe _
  exact h.not_ge (DegreeProduct.clipped_of_frac (by omega) (card ▸ hs)
    (by rw [card]; exact prior _ hs lt) (isQFree_subtype hf (· ∈ S)) _ pos _ ht.le)

end

end LeanCH.DirectCapstone.SignedSlice
