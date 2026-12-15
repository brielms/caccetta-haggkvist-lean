import checkpoints.direct_capstone.DirectCH.DuplexBoundary
import checkpoints.direct_capstone.DirectCH.DuplexRaise

/-! # A cap on every near-minimum selection -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
open Adaptive
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}



private lemma good_sizes (F : Data D w d) (S : Selection D w T)
    (big : 277 / 1000 ≤ mass w (T i)) :
    194 / 1000 ≤ mass w (good D w T i) ∧ mass w (good D w T i) ≤ 253 / 1000 := by
  have dis : Disjoint (outN D i \ T i) (reached D i (T i)) :=
    disjoint_left.mpr fun _ a b =>
      (mem_gaps.mp (reach_mem.mp b).1).2.1 (mem_outN.mp (mem_sdiff.mp a).1)
  have sz : mass w (extSet D T i) =
      d - mass w (T i) + mass w (reached D i (T i)) := by
    rw [← F.reg i]
    unfold mass extSet
    rw [sum_union dis, sum_sdiff_eq_sub (S.sub i)]
  have cap := exceptional_small F S (by linarith only [big] : 0 < mass w (T i))
  have rem : mass w (good D w T i) + mass w (exceptional D w T i) =
      mass w (extSet D T i) := sum_sdiff (filter_subset _ _)
  have sub := inc F (show good D w T i ⊆ extSet D T i from sdiff_subset)
  have hi := F.hi
  have lo := F.lo
  have ub := S.upper i
  have lb := F.rate (S.sub i)
  have bound := (inc F (S.sub i)).trans (F.reg i).le
  unfold goal at lo
  unfold cutoff at ub
  unfold c beta at hi ub lb
  constructor <;> linarith only [big, cap, rem, sub, sz, bound, hi, lo, ub, lb]

private lemma unselected (F : Data D w d) (S : Selection D w T)
    (big : 277 / 1000 ≤ mass w (T i)) (hk : k ∈ good D w T i) :
    mass w (T i) + load w T k ≤ mass w (inN D k) + mass w (T i \ inN D k) := by
  let P := univ.filter fun j => k ∈ T j
  have sub : P ⊆ inN D k := fun j hj =>
    mem_inN.mpr (mem_outN.mp (S.sub j (mem_filter.mp hj).2))
  have dis : Disjoint (T i ∩ inN D k) P := by
    refine disjoint_left.mpr fun j hj g => ?_
    have hi := (inc F (S.sub j)).trans ((F.reg j).le.trans F.hi)
    unfold beta at hi
    have rel : 15 / 1000 * mass w (T j) ≤ 535 / 10000 * mass w (T i) := by
      linarith only [hi,big]
    have no := (small_child F S (by linarith only [big]) (mem_inter.mp hj).1 rel).2
    exact disjoint_left.mp no (mem_filter.mp g).2 hk
  have upper := inc F (union_subset (inter_subset_right (s₁ := T i)) sub)
  have eq : load w T k = mass w P := by rw [load,← sum_filter]; rfl
  rw [eq]
  unfold mass at upper ⊢
  rw [sum_union dis] at upper
  linarith only [upper,sum_inter_add_sum_sdiff (T i) (inN D k) w]

/-- Most targets receive from almost the entire selected set, and none
of those particular incoming arcs can themselves be selected. -/
theorem cap (F : Data D w d) (S : Selection D w T) (H : Front D w h)
    (pick : ∀ i, T i = (outN D i).filter fun j => h i j < cutoff) (i : V) :
    mass w (T i) ≤ 277 / 1000 := by
  by_contra! big
  obtain ⟨inf,sup⟩ := good_sizes F S big.le
  let r := mass w (T i)
  let Z := good D w T i
  let b := (1 + c) * r - c * (1 - goal)
  have le (k) (hk : k ∈ Z) :
      b ≤ (mass w (inN D k) - c * mass w (SeymourCuts.holes D k) - load w T k) +
        (1 + c) * mass w (T i \ inN D k) := by
    have part : mass w (inN D k) + d + mass w (SeymourCuts.holes D k) + w k = 1 := by
      rw [← F.reg k]
      exact (SeymourCuts.mass F.free w k).trans F.total
    have nn : 0 ≤ load w T k := sum_nonneg fun j _ => by split <;> [exact F.nn _; exact le_rfl]
    have a := unselected F S big.le hk
    unfold b r c beta
    linarith only [a,nn,part,F.lo,F.pos k]
  have u := sum_le_sum (s := Z) fun k hk => mul_le_mul_of_nonneg_left (le k hk) (F.nn k)
  simp only [mul_add, sum_add_distrib, mul_left_comm (w _) (1+c), ← mul_sum, ← sum_mul] at u
  have cost : (∑ k ∈ Z, w k * mass w (T i \ inN D k)) ≤ 29/1000 * r^2 := by
    refine le_trans ?_ (totals F S i).2
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun k _ _ =>
      mul_nonneg (F.nn k) (sum_nonneg fun j _ => F.nn j)
  have hi := (inc F (S.sub i)).trans ((F.reg i).le.trans F.hi)
  have bound : mass w Z * b ≤ 9 / 10000 + (1+c) * (29/1000 * r^2) :=
    u.trans (add_le_add (pressure F H pick Z sup)
      (mul_le_mul_of_nonneg_left cost (by linarith only [c_pos])))
  change 277/1000 < r at big
  change r ≤ beta at hi
  have bp : 0 ≤ b := by unfold b c beta goal; linarith only [big]
  have m := (mul_le_mul_of_nonneg_right inf bp).trans bound
  unfold b c beta goal at m
  unfold beta at hi
  linarith only [m, big, mul_nonneg (sub_nonneg.mpr big.le) (sub_nonneg.mpr hi)]

end
end LeanCH.DirectCapstone.PathPrune.Duplex
