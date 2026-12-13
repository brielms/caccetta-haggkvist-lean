import checkpoints.direct_capstone.DirectCH.CrossCollision

/-! # Strict exterior expansion by separation of outgoing neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace CrossCut
open UnitLoads
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {w b c a d : V → ℝ} {X Y : Finset (V × V)}
    {S : Finset V} {i : V}

/-- A proper positive support satisfying all weak inequalities is
tight everywhere. The distinguished row absorbs the mass correction. -/
private lemma rigid [Nonempty V] (no : ¬ ShiftFailure q (Fintype.card V))
    (hq : 2 ≤ q) (hf : IsQFree D q) (pos : ∀ i, 0 < w i)
    (weak : ∀ i, (∑ j, w j) ≤ w i + q * ∑ j ∈ outN D i, w j)
    (v : V) : w v + q * (∑ j ∈ outN D v, w j) ≤ ∑ j, w j := by
  by_contra! strict
  let gap := w v + q * (∑ j ∈ outN D v, w j) - ∑ j, w j
  have hp : 0 < gap := sub_pos.mpr strict
  obtain ⟨u, zero, inc⟩ := prescribe_except hq D v (fun _ => 1)
  let f := fun i => u i + q * ∑ j ∈ outN D i, u j
  obtain ⟨z, _, high⟩ := exists_max_image univ (fun i => -u i / w i) univ_nonempty
  let s := max (max 0 (-u z / w z)) (-f v / gap) + 1
  have first : max 0 (-u z / w z) < s := (le_max_left _ _).trans_lt (lt_add_one _)
  have second : -f v / gap < s := (le_max_right _ _).trans_lt (lt_add_one _)
  have hs := (le_max_left _ _).trans_lt first
  have hw (i : V) : 0 < s * w i + u i := by
    have h := (high i (mem_univ i)).trans_lt ((le_max_right _ _).trans_lt first)
    linarith only [(div_lt_iff₀ (pos i)).mp h]
  apply no (shiftFailure hf _ hw ?_)
  intro i
  simp only [sum_add_distrib, ← mul_sum, zero, add_zero]
  by_cases iv : i = v
  · subst i
    have raised := (div_lt_iff₀ hp).mp second
    unfold f gap at raised
    linarith only [raised]
  linarith only [inc i iv, mul_le_mul_of_nonneg_left (weak i) hs.le]

/-- Any common exterior allowance for a nonsingleton proper set
has strict surplus. Otherwise every member uses the whole allowance
and no outside vertex separates their outgoing neighborhoods. -/
theorem strict_exterior [Nonempty V] (P : ShiftFirst D q)
    (many : 2 ≤ S.card) (small : S.card < Fintype.card V)
    {B : Finset V} (sub : ∀ x ∈ S, outN D x \ S ⊆ B) :
    let w := weights D q
    (∑ j, w j) + 1 < (∑ j ∈ S, w j) + q * ∑ j ∈ B, w j := by
  intro w
  have pw : ∀ j, 0 < w j := weights_positive P
  have qp : (0 : ℝ) < q := Nat.cast_pos.mpr (by have := P.hq; omega)
  let G (x y : S) := D x y
  let _ : DecidableRel G := fun x y => inferInstanceAs (Decidable (D x y))
  let u (x : S) := w x
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
  let _ : Nonempty S := ⟨⟨v, hv⟩⟩
  have split (x : S) :
      u x + q * (∑ j ∈ outN G x, u j) + q * (∑ j ∈ outN D x.val \ S, w j) =
        (∑ j, w j) + 1 := by
    have inside : (∑ j ∈ outN G x, u j) = ∑ j ∈ outN D x.val ∩ S, w j := by
      rw [outN, sum_filter, sum_coe_sort S (fun j => if D x.val j then w j else 0)]
      rw [← sum_filter, show S.filter (D x.val) = outN D x.val ∩ S by ext; simp [mem_outN, and_comm]]
    rw [inside, add_assoc, ← mul_add, sum_inter_add_sum_sdiff]
    exact sub_eq_iff_eq_add'.mp (P.row_sum x.val)
  by_contra! fail
  have weak (x : S) : (∑ j, u j) ≤ u x + q * ∑ j ∈ outN G x, u j := by
    rw [sum_coe_sort S w]
    have le := sum_le_sum_of_subset_of_nonneg (sub x x.property) (f := w) (fun j _ _ => (pw j).le)
    linarith only [split x, fail, mul_le_mul_of_nonneg_left le qp.le]
  obtain ⟨j, js, x, xs, y, ys, miss, hit⟩ := P.reverse.split_heads S many small
  let t : S := ⟨x, xs⟩
  have low := rigid (D := G) (P.least _ (by simpa using small))
    (by have := P.hq; omega) (isQFree_subtype P.free (fun j => j ∈ S))
    (fun i => pw i) weak t
  rw [sum_coe_sort S w] at low
  have bj := sub y ys (mem_sdiff.mpr ⟨mem_outN.mpr hit, js⟩)
  have lt : (∑ k ∈ outN D t.val \ S, w k) < ∑ k ∈ B, w k := by
    have gone : j ∉ outN D t.val \ S := fun h => miss (show D x j from mem_outN.mp (mem_sdiff.mp h).1)
    have le := sum_le_sum_of_subset_of_nonneg (insert_subset bj (sub x xs))
      (f := w) (fun k _ _ => (pw k).le)
    rw [sum_insert (show j ∉ outN D x \ S from gone)] at le
    exact (lt_add_of_pos_left _ (pw j)).trans_le le
  linarith only [split t, low, fail, mul_lt_mul_of_pos_left lt qp]

private lemma step_band (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    {j k : V} (ij : D i j) (jk : D j k) (miss : ¬ D i k) : (i, k) ∈ band D q 1 := by
  have hq := P.hq
  obtain h | ⟨r, lt, walk⟩ := sat k i
  · exact (miss h).elim
  have rev : hasWalk D (q - 1) k i := by
    have eq : r = q - 1 := by
      by_contra no
      exact P.free (r + 2) (by omega) (by omega) i ⟨j, ij, k, jk, walk⟩
    exact eq ▸ walk
  exact in_band P.free (positions_mem.mpr ⟨le_rfl, by omega⟩) ⟨j, ij, k, jk, rfl⟩ rev

/-- A set U inside the cut S can bound the cost of all of S if it
does not send an arc to the rest of S. Only U pays the child cost. -/
theorem terminal_bound [Nonempty V] (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    (sub : S ⊆ outN D i) {U : Finset V} (ne : U.Nonempty) (inc : U ⊆ S)
    (sink : ∀ x ∈ U, ∀ y ∈ S, D x y → y ∈ U) :
    let w := weights D q
    let deficit := (∑ j ∈ S, w j) - cost (hasWalk D 1) (band D q 1) w i S
    w i + q * deficit ≤ (∑ j ∈ U, w j) ∧
      (2 ≤ U.card → w i + q * deficit < ∑ j ∈ U, w j) := by
  intro w deficit
  let R := targets (hasWalk D 1) (band D q 1) i S
  have no : i ∉ U := fun h => isQFree_irrefl (by have := P.hq; omega) P.free i (mem_outN.mp (sub (inc h)))
  have outer (x) (hx : x ∈ U) : outN D x \ U ⊆ (outN D i \ S) ∪ R := by
    intro j hj
    obtain ⟨xj, js⟩ := mem_sdiff.mp hj
    have off : j ∉ S := fun h => js (sink x hx j h (mem_outN.mp xj))
    by_cases seen : D i j
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_outN.mpr seen, off⟩)
    exact mem_union_right _ (mem_targets.mpr
      ⟨step_band P sat (mem_outN.mp (sub (inc hx))) (mem_outN.mp xj) seen,
        x, inc hx, j, mem_outN.mp xj, rfl⟩)
  have dis : Disjoint (outN D i \ S) R := by
    apply disjoint_left.mpr
    intro j h k
    exact (mem_gaps.mp (band_mem.mp (mem_targets.mp k).1).1).2.1 (mem_outN.mp (mem_sdiff.mp h).1)
  let B := (outN D i \ S) ∪ R
  have total : (∑ j ∈ B, w j) = (∑ j ∈ outN D i, w j) - deficit := by
    unfold B
    rw [sum_union dis, sum_sdiff_eq_sub sub]
    change _ = _ - ((∑ j ∈ S, w j) - ∑ j ∈ R, w j)
    ring
  have row : w i + q * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := P.row_sum i
  have h (many : 2 ≤ U.card) : w i + q * deficit < ∑ j ∈ U, w j := by
    have gap := strict_exterior P many (card_lt_univ_of_notMem no) outer
    change (∑ j, w j) + 1 < (∑ j ∈ U, w j) + q * ∑ j ∈ B, w j at gap
    rw [total] at gap
    linarith only [gap, row]
  refine ⟨?_, h⟩
  by_cases many : 2 ≤ U.card
  · exact (h many).le
  obtain ⟨x, eq⟩ := card_eq_one.mp (show U.card = 1 by have := card_pos.mpr ne; omega)
  subst U
  have ux := outer x (mem_singleton_self x)
  rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (show x ∉ outN D x from fun hx =>
    isQFree_irrefl (by have := P.hq; omega) P.free x (mem_outN.mp hx))] at ux
  have le : (∑ j ∈ outN D x, w j) ≤ (∑ j ∈ B, w j) :=
    sum_le_sum_of_subset_of_nonneg ux fun j _ _ => (weights_positive P j).le
  have rx : w x + q * (∑ j ∈ outN D x, w j) - (∑ j, w j) = 1 := P.row_sum x
  rw [sum_singleton]
  rw [total] at le
  linarith only [rx, row, mul_le_mul_of_nonneg_left le (Nat.cast_nonneg q)]

/-- For a nonsingleton set the first-band inequality has no equality
case. This uses the reverse separation field of the same first failure. -/
theorem strict_band [Nonempty V] (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    (many : 2 ≤ S.card) (sub : S ⊆ outN D i) :
    let w := weights D q
    w i + (q - 1 : ℝ) * (∑ j ∈ S, w j) <
      q * cost (hasWalk D 1) (band D q 1) w i S := by
  intro w
  have lt := (terminal_bound P sat sub (card_pos.mp (by omega : 0 < S.card))
    (Subset.refl S) (fun _ _ _ hy _ => hy)).2 many
  unfold w
  linarith only [lt]

end CrossCut
end
end LeanCH.DirectCapstone.SquareRate
