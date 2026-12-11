import checkpoints.direct_capstone.DirectCH.SeymourPressure
import checkpoints.direct_capstone.DirectCH.IndependentPair
import checkpoints.direct_capstone.DirectCH.InverseCuts

/-! # Propagation of weighted Seymour deficits through two incoming layers -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset SeymourDeletion
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {a b p : V → ℝ}

namespace Pressure

def outgoing (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ outN D i, p j

def incoming (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ inN D i, p j

def loss (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (i : V) : ℝ :=
  1 - (p i + outgoing D p i + 2 * incoming D p i)

def gap (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (i : V) : ℝ :=
  2 * incoming D p i + loss D p i

structure Dual (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  slack : ∀ i, 0 ≤ loss D p i

theorem exists_dual [Nonempty V] (free : IsQFree D 3) : ∃ p, Dual D p := by
  obtain ⟨w, nn, total, rows⟩ := reverse_dual (revAdj D) (isQFree_revAdj free)
  refine ⟨w, nn, total, fun i => ?_⟩
  have h := rows i
  rw [score_load, total] at h
  change w i + 2 * incoming D w i + outgoing D w i - 1 ≤ 0 at h
  unfold loss
  linarith only [h]

namespace Dual
variable (P : Dual D p)
include P

omit [DecidableEq V] in
lemma in_nn (i) : 0 ≤ incoming D p i := sum_nonneg fun j _ => P.nn j

omit [DecidableEq V] in
lemma out_nn (i) : 0 ≤ outgoing D p i := sum_nonneg fun j _ => P.nn j

omit [DecidableEq V] in
lemma gap_nn (i) : 0 ≤ gap D p i :=
  add_nonneg (mul_nonneg (by norm_num) (P.in_nn i)) (P.slack i)

/-- The parents of x, x itself, y and the children of y are disjoint.
This gives a one-step inequality even for a dual with slack. -/
theorem step (free : IsQFree D 3) {x y : V} (e : D x y) :
    p x + incoming D p x ≤ gap D p y := by
  have no := isQFree_irrefl (by decide) free
  have bad := isQFree_asym (by decide) free e
  have ne : x ≠ y := fun eq => no y (eq ▸ e)
  have dis : Disjoint (insert x (inN D x)) (insert y (outN D y)) := by
    apply disjoint_left.mpr
    intro z h g
    rw [mem_insert, mem_inN] at h
    rw [mem_insert, mem_outN] at g
    rcases h with rfl | zx
    · exact g.elim ne bad
    rcases g with rfl | yz
    · exact bad zx
    exact isQFree_no_tri le_rfl free e yz zx
  have le := sum_le_sum_of_subset_of_nonneg
    (subset_univ (insert x (inN D x) ∪ insert y (outN D y))) (fun j _ _ => P.nn j)
  rw [sum_union dis, sum_insert (by simp [mem_inN, no]), sum_insert (by simp [mem_outN, no]),
    P.total] at le
  unfold gap loss incoming outgoing
  linarith only [le]

theorem predecessor (free : IsQFree D 3) {x y : V} (e : D x y) :
    1 - 2 * gap D p y ≤ outgoing D p x + loss D p x := by
  have s := P.step free e
  unfold loss at *
  linarith only [s, P.nn x]

end Dual

variable (T : Tight D 3 a b) (P : Dual D p)
include T P

omit [DecidableEq V] in
private lemma total_out : (∑ i, b i * outgoing D p i) = 1 :=
  (T.load_cost p).trans P.total

private lemma second_layer (y x : V) (e : D x y) :
    let t := gap D p y
    let L := ∑ i, b i * loss D p i
    let U := inN D y
    (1 - 4 * t) * (1 - ∑ j ∈ inN D x ∩ U, b j) ≤ L + 2 * t + 2 * loss D p x := by
  let t := gap D p y
  let g := fun j => outgoing D p j + loss D p j
  let U := inN D y
  let R := inN D x \ U
  have pos (j) : 0 ≤ g j := add_nonneg (P.out_nn j) (P.slack j)
  have lower : (1 - 2 * t) * (∑ j ∈ U, b j) ≤ ∑ j ∈ U, b j * g j := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (P.predecessor T.right.free (mem_inN.mp hj)) (T.left.pos j).le
  have up : gap D p x ≤ 2 * t + loss D p x := by
    have le : p x + incoming D p x ≤ t := P.step T.right.free e
    unfold gap
    linarith only [le, P.nn x]
  have step : (1 - 4 * t - 2 * loss D p x) * (∑ j ∈ R, b j) ≤ ∑ j ∈ R, b j * g j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have lo : 1 - 2 * gap D p x ≤ g j :=
      P.predecessor T.right.free (mem_inN.mp (mem_sdiff.mp hj).1)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [lo, up]) (T.left.pos j).le
  have dis : Disjoint U R := disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  have total := sum_le_sum_of_subset_of_nonneg (subset_univ (U ∪ R))
    (f := fun j => b j * g j) (fun j _ _ => mul_nonneg (T.left.pos j).le (pos j))
  rw [sum_union dis] at total
  have full : (∑ i, b i * g i) = 1 + ∑ i, b i * loss D p i := by
    simp only [g, mul_add, sum_add_distrib, total_out T P]
  rw [full] at total
  have cap := sum_le_sum_of_subset_of_nonneg (show R ⊆ inN D x from sdiff_subset)
    (fun j _ _ => (T.left.pos j).le)
  rw [T.col] at cap
  have split : (∑ i ∈ R, b i) = 1 - ∑ i ∈ inN D x ∩ U, b i := by
    have eq : inN D x \ (inN D x ∩ U) = R := by
      ext i
      simp only [R, mem_sdiff, mem_inter]
      tauto
    have h := sum_sdiff (show inN D x ∩ U ⊆ inN D x from inter_subset_left) (f := b)
    rw [eq, T.col] at h
    exact eq_sub_of_add_eq h
  have one : (∑ i ∈ U, b i) = 1 := T.col y
  rw [one] at lower
  dsimp only
  change (1 - 4 * t) * (1 - ∑ i ∈ inN D x ∩ U, b i) ≤ _ + 2 * t + _
  rw [← split]
  linarith only [lower, step, total,
    mul_le_mul_of_nonneg_left cap (P.slack x)]

/-- A small deficit at y forces nearly full outgoing p-mass
through two successive layers. The first layer has b-mass one.
The average fresh mass at the second step exceeds one half. -/
theorem two_layer_cost (y : V) :
    1 < 8 * gap D p y + 6 * (∑ i, b i * loss D p i) := by
  let U := inN D y
  let t := gap D p y
  let L := ∑ i, b i * loss D p i
  have ln : 0 ≤ L := sum_nonneg fun i _ => mul_nonneg (T.left.pos i).le (P.slack i)
  change 1 < 8 * t + 6 * L
  by_cases big : 1 ≤ 4 * t
  · linarith only [big, ln]
  have one : (∑ i ∈ U, b i) = 1 := T.col y
  have ne : U.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad, sum_empty] at one
    norm_num at one
  have inner := PairSelection.internal_strict (isQFree_revAdj T.right.free) T.left.pos U ne
  have eq (i) : ∑ j ∈ U, PairSelection.pay (revAdj D) b i j =
      ∑ j ∈ inN D i ∩ U, b j := by
    have mem : inN D i ∩ U = U.filter (fun j => D j i) := by
      ext j
      simp only [mem_inter, mem_inN, mem_filter, and_comm]
    rw [mem, sum_filter]
    rfl
  simp only [eq, one, one_pow] at inner
  have cost (x : V) (hx : x ∈ U) :
      (1 - 4 * t) * (b x - b x * ∑ j ∈ inN D x ∩ U, b j) ≤
      b x * (L + 2 * t) + 2 * (b x * loss D p x) := by
    have h := second_layer T P y x (mem_inN.mp hx)
    change (1 - 4 * t) * (1 - ∑ j ∈ inN D x ∩ U, b j) ≤ L + 2 * t + 2 * loss D p x at h
    linarith only [mul_le_mul_of_nonneg_left h (T.left.pos x).le]
  have all := sum_le_sum cost
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, one] at all
  have bound : (∑ i ∈ U, b i * loss D p i) ≤ L :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun i _ _ => mul_nonneg (T.left.pos i).le (P.slack i))
  linarith only [all, bound, mul_lt_mul_of_pos_left inner (sub_pos.mpr (lt_of_not_ge big))]

omit [DecidableEq V] in
private lemma total_in : ∑ i, a i * incoming D p i = 1 := by
  calc
    _ = ∑ j, p j * ∑ i ∈ outN D j, a i := by
      simp only [incoming, inN, outN, sum_filter, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by split <;> ring
    _ = _ := by simp only [T.row, mul_one, P.total]

/-- The same dual controls all choices of the relative scale and all
pointwise majorants of the two price vectors. -/
theorem simultaneous (z : V → ℝ) {t : ℝ} (_ht : 0 < t)
    (za : ∀ i, a i ≤ z i) (zb : ∀ i, t * b i ≤ z i) (up : ∃ i, a i < z i) :
    let Y := (∑ i, z i) - ∑ i, a i
    let L := ∑ i, b i * loss D p i
    let R := (∑ i, z i) - (2 + t) - ∑ i, p i * z i
    Y < 8 * R + 6 * Y * L ∧ t * L ≤ R := by
  let y := fun i => z i - a i
  let L := ∑ i, b i * loss D p i
  let R := (∑ i, z i) - (2 + t) - ∑ i, p i * z i
  have yn (i) : 0 ≤ y i := sub_nonneg.mpr (za i)
  have cost : (∑ i, y i * gap D p i) ≤ R ∧ t * L ≤ R := by
    have eq : (∑ i, z i) = (∑ i, p i * z i) +
        t * (∑ i, b i * outgoing D p i) +
        2 * (∑ i, a i * incoming D p i) +
        (∑ i, (z i - t * b i) * outgoing D p i) +
        2 * (∑ i, y i * incoming D p i) + ∑ i, z i * loss D p i := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold y loss
      ring
    have extra := sum_nonneg (s := univ) (fun i _ =>
      mul_nonneg (sub_nonneg.mpr (zb i)) (P.out_nn i))
    have paid := sum_nonneg (s := univ) (fun i _ => mul_nonneg (yn i) (P.in_nn i))
    rw [total_out T P, total_in T P] at eq
    have save (f : V → ℝ) (le : ∀ i, f i ≤ z i) :
        (∑ i, f i * loss D p i) ≤ ∑ i, z i * loss D p i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le i) (P.slack i)
    unfold R L
    constructor
    · simp only [gap, mul_add, mul_left_comm _ (2 : ℝ), sum_add_distrib, ← mul_sum]
      linarith only [eq, extra, save y (fun i => sub_le_self _ (T.right.pos i).le)]
    rw [mul_sum]
    simp_rw [← mul_assoc t]
    linarith only [eq, extra, paid, save _ zb]
  have strict : (∑ i, y i) < ∑ i, y i * (8 * gap D p i + 6 * L) := by
    have each (i) : y i ≤ y i * (8 * gap D p i + 6 * L) :=
      le_mul_of_one_le_right (yn i) (two_layer_cost T P i).le
    obtain ⟨i, hi⟩ := up
    exact sum_lt_sum (fun j _ => each j) ⟨i, mem_univ i,
      lt_mul_of_one_lt_right (show 0 < y i from sub_pos.mpr hi) (two_layer_cost T P i)⟩
  have form : (∑ i, y i * (8 * gap D p i + 6 * L)) =
      8 * (∑ i, y i * gap D p i) + 6 * (∑ i, y i) * L := by
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [form, show ∑ i, y i = (∑ i, z i) - ∑ i, a i from sum_sub_distrib z a] at strict
  exact ⟨strict.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left cost.1 (by norm_num : (0 : ℝ) ≤ 8)) _),
    cost.2⟩

end Pressure

/-- At cutoff three the two inverse prices have a quantitative
separation even when W = 3. The bound is scale-sensitive. -/
theorem Tight.imbalance_bound [Nonempty V] (T : Tight D 3 a b) :
    let M := (∑ i, |a i - b i|) / 2
    ∃ i, M < (8 + 6 * M) * (M - (3 - ∑ j, a j) - max (a i) (b i)) := by
  classical
  obtain ⟨p, P⟩ := Pressure.exists_dual T.right.free
  let z := fun i => max (a i) (b i)
  let M := (∑ i, |a i - b i|) / 2
  have mn : 0 ≤ M := div_nonneg (sum_nonneg fun i _ => abs_nonneg _) (by norm_num)
  have eq : (∑ i, z i) - (∑ i, a i) = M := by
    have h (i) : |a i - b i| = 2 * z i - a i - b i := by
      unfold z
      rcases le_total (a i) (b i) with e | e
      · rw [max_eq_right e, abs_of_nonpos (sub_nonpos.mpr e)]; ring
      rw [max_eq_left e, abs_of_nonneg (sub_nonneg.mpr e)]; ring
    unfold M
    simp only [h, sum_sub_distrib, ← mul_sum]
    linarith only [T.mass]
  obtain ⟨y, hy⟩ := T.different
  have h := Pressure.simultaneous T P z (t := 1) zero_lt_one (fun _ => le_max_left _ _)
    (fun i => by rw [one_mul]; exact le_max_right _ _) ⟨y, hy.trans_le (le_max_right _ _)⟩
  dsimp only at h
  rw [eq, one_mul] at h
  obtain ⟨i, _, best⟩ := exists_min_image univ z univ_nonempty
  have low : z i ≤ ∑ j, p j * z j := by
    have hsum := sum_le_sum (s := univ) fun j hj =>
      mul_le_mul_of_nonneg_left (best j hj) (P.nn j)
    rwa [← sum_mul, P.total, one_mul] at hsum
  refine ⟨i, ?_⟩
  change M < (8 + 6 * M) * (M - (3 - ∑ j, a j) - z i)
  have bnd := mul_le_mul_of_nonneg_left h.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) mn)
  apply h.1.trans_le
  have le : (∑ i, z i) - (2 + 1) - ∑ j, p j * z j ≤ M - (3 - ∑ j, a j) - z i := by
    linarith only [eq, low]
  exact le_trans (add_le_add_right bnd _) (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left le (by positivity))

end
end LeanCH.DirectCapstone.UnitLoads
