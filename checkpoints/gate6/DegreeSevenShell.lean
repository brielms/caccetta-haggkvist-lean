import checkpoints.shen_extension.PublicResults
import checkpoints.shen_extension.ReachTransition
import LeanCH.BR.CH.Side.ScFinsetEnumeration
import LeanCH.BR.BRPrefixRetention

namespace LeanCH.BR.DegreeSevenShell

open Finset BRq2 BRq3 BR45

variable {D : CH.Digraph} {W : Finset ℕ}

/-- The public degree-one-through-nine theorem on an arbitrary finite induced carrier. -/
theorem induced_size {T : Finset ℕ} {r : ℕ} (free : QFree D T 3) (live : T.Nonempty)
    (pos : 0 < r) (small : r ≤ 9) (deg : ∀ z ∈ T, r ≤ (outN D T z).card) :
    3 * r + 1 ≤ T.card := by
  classical
  by_contra! h
  have sub : T ⊆ range (T.sup id + 1) := fun z hz => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) hz))
  obtain ⟨e, _, _, into, onto⟩ := CH.Side.sc_finset_enumeration sub
  let E : CH.Digraph := fun i j => D (e i) (e j)
  have lift {i j k} (w : Walk E (range T.card) i j k) : Walk D T (e i) (e j) k := by
    induction w with
    | refl => exact .refl _
    | step inside hit _ ih => exact .step (into _ (mem_range.mp inside)) hit ih
  have clean : QFree E (range T.card) 3 := fun _ _ hp hlen w => free _ _ hp hlen (lift w)
  have loopless : CH.Loopless E T.card := by
    intro i hi
    change D (e i) (e i) = false
    exact Bool.eq_false_iff.mpr (loopfree free (by decide) (into i hi))
  have degree : CH.MinOutdegreeAtLeast E T.card r := by
    intro i hi
    let S := outN E (range T.card) i
    have covers : outN D T (e i) ⊆ S.image e := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := onto z (outN_subset hz)
      exact mem_image.mpr ⟨j, mem_outN.mpr ⟨mem_range.mpr hj, (mem_outN.mp hz).2⟩, rfl⟩
    obtain ⟨Z, keep, count⟩ := exists_subset_card_eq
      ((deg _ (into i hi)).trans ((card_le_card covers).trans card_image_le))
    refine ⟨Z.toList, by simpa using count, Z.nodup_toList, ?_⟩
    intro j hj
    obtain ⟨hv, hit⟩ := mem_outN.mp (keep (mem_toList.mp hj))
    exact ⟨mem_range.mp hv, hit⟩
  obtain ⟨l, cycle, time⟩ := LeanCH.Results.degree_one_to_nine E (card_pos.mpr live) pos small loopless degree
  have bound : CH.ceilDiv T.card r ≤ 3 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
  exact ShenReachTransition.no_cycle_of_free clean ⟨l, cycle, time.trans bound⟩

/-- A small induced triangle-free graph contains a row below one third of its order. -/
theorem low_induced_row {T : Finset ℕ} (free : QFree D T 3) (live : T.Nonempty)
    (small : T.card ≤ 27) : ∃ z ∈ T, 3 * (outN D T z).card + 1 ≤ T.card := by
  by_contra! bad
  have hn := card_pos.mpr live
  let r := (T.card + 2) / 3
  have lower := induced_size free live (show 0 < r by dsimp [r]; omega)
    (show r ≤ 9 by dsimp [r]; omega) (fun z hz => by have := bad z hz; dsimp [r]; omega)
  dsimp [r] at lower
  omega

/-- The out-neighborhoods of any chosen small set of successors constrain the
indegree of their common predecessor in the same host. -/
theorem high_successor_cap {v k : ℕ} {T : Finset ℕ} (free : QFree D W 3) (mem : v ∈ W)
    (sub : T ⊆ outN D W v) (live : T.Nonempty) (small : T.card ≤ 27)
    (quota : ∀ z ∈ T, k ≤ (outN D W z).card) :
    (inN D W v).card + 1 + T.card + k ≤ W.card + (T.card - 1) / 3 := by
  classical
  obtain ⟨z, hz, light⟩ := low_induced_row (free.mono_set (sub.trans outN_subset)) live small
  have hzv := sub hz
  have ht : T ⊆ (ball D W v 2).erase v := by
    intro x hx
    have hy := sub hx
    exact mem_erase.mpr ⟨fun eq => loopfree free (by decide) mem (eq ▸ (mem_outN.mp hy).2),
      ball_mono_radius (by decide : 1 ≤ 2) ((mem_ball_one mem).mpr (Or.inr hy))⟩
  have hs := outN_prefix_erase_root free mem (by decide : 1 + 1 ≤ 3)
    ((mem_ball_one mem).mpr (Or.inr hzv))
  have both := card_le_card (union_subset ht (hs.trans outN_subset))
  have meet : T ∩ outN D W z = outN D T z := by
    ext i
    simp only [mem_inter, mem_outN]
    exact ⟨fun ⟨hi, _, edge⟩ => ⟨hi, edge⟩, fun ⟨hi, edge⟩ => ⟨hi, outN_subset (sub hi), edge⟩⟩
  have sides := card_union_add_card_inter T (outN D W z)
  rw [meet] at sides
  have outside : inN D W v ⊆ W \ ball D W v 2 := fun _ hi =>
    mem_sdiff.mpr ⟨(mem_inN.mp hi).1, fun hit => no_back_arc free mem hit (by decide) (mem_inN.mp hi).2⟩
  have outsideCount := card_le_card outside
  rw [card_sdiff_of_subset ball_subset] at outsideCount
  have ballSize := card_le_card (ball_subset (D := D) (W := W) (u := v) (k := 2))
  rw [card_erase_of_mem (self_mem_ball mem)] at both
  have positive := card_pos.mpr live
  have enough := quota z hz
  omega

/-- A numerical indegree cap from `s` retained successors with a common row quota. -/
def rowCap (n s k : ℕ) : ℕ := n + (s - 1) / 3 - (1 + s + k)

theorem indegree_cap {v k s : ℕ} (free : QFree D W 3) (mem : v ∈ W)
    (pos : 0 < s) (small : s ≤ 27) (enough : s ≤ (outN D W v).card)
    (quota : ∀ z ∈ W, k ≤ (outN D W z).card) : (inN D W v).card ≤ rowCap W.card s k := by
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq enough
  have h := high_successor_cap free mem sub (card_pos.mp (size ▸ pos)) (size ▸ small)
    (fun z hz => quota z (outN_subset (sub hz)))
  rw [size] at h
  unfold rowCap
  omega

/-- Double counting the actual arcs in a two-class host with different row
quotas gives a capacity inequality on the two class sizes. -/
theorem two_class_capacity {A B : Finset ℕ} {d l : ℕ} (free : QFree D (A ∪ B) 3)
    (dis : Disjoint A B) (positive : 0 < l) (le : l ≤ d) (small : d ≤ 27)
    (high : ∀ x ∈ A, d ≤ (outN D (A ∪ B) x).card)
    (low : ∀ x ∈ B, l ≤ (outN D (A ∪ B) x).card) :
    A.card * d + B.card * l ≤ A.card * rowCap (A.card + B.card) d l +
      B.card * rowCap (A.card + B.card) l l := by
  have floor (x : ℕ) (hx : x ∈ A ∪ B) : l ≤ (outN D (A ∪ B) x).card :=
    (mem_union.mp hx).elim (fun ha => le.trans (high x ha)) (low x)
  have capsA (x : ℕ) (hx : x ∈ A) := indegree_cap free (mem_union_left B hx)
    (positive.trans_le le) small (high x hx) floor
  have capsB (x : ℕ) (hx : x ∈ B) := indegree_cap free (mem_union_right A hx)
    positive (le.trans small) (low x hx) floor
  have sums : ∑ x ∈ A ∪ B, (outN D (A ∪ B) x).card =
      ∑ x ∈ A ∪ B, (inN D (A ∪ B) x).card := Compose.ThinRigid.sum_out_eq_sum_in D (A ∪ B)
  rw [sum_union dis, sum_union dis] at sums
  have ho := add_le_add (sum_le_sum high) (sum_le_sum low)
  have hi := add_le_add (sum_le_sum capsA) (sum_le_sum capsB)
  simpa [card_union_of_disjoint dis] using ho.trans (sums.le.trans hi)

/-- The arcs ending in the low class and those internal to the high class
account for every row quota, together with the low-to-high arcs. -/
theorem incoming_ledger {A B : Finset ℕ} {d l : ℕ} (dis : Disjoint A B)
    (high : ∀ x ∈ A, d ≤ (outN D (A ∪ B) x).card)
    (low : ∀ x ∈ B, l ≤ (outN D (A ∪ B) x).card) :
    A.card * d + B.card * l ≤ (∑ x ∈ A, (outN D A x).card) +
      ∑ x ∈ B, ((inN D (A ∪ B) x).card + (outN D A x).card) := by
  have outSplit (z) : (outN D (A ∪ B) z).card = (outN D A z).card + (outN D B z).card := by
    rw [outN_union, card_union_of_disjoint (dis.mono outN_subset outN_subset)]
  have inSplit (z) : (inN D (A ∪ B) z).card = (inN D A z).card + (inN D B z).card := by
    unfold inN
    rw [filter_union, card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]
  have ab : (∑ x ∈ A, (outN D B x).card) = ∑ x ∈ B, (inN D A x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => D i j = true)
  have bb : (∑ x ∈ B, (outN D B x).card) = ∑ x ∈ B, (inN D B x).card :=
    Compose.ThinRigid.sum_out_eq_sum_in D B
  have ho := add_le_add (sum_le_sum high) (sum_le_sum low)
  simp only [outSplit, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ab, bb] at ho
  simp only [inSplit, sum_add_distrib]
  omega

/-- The elementary oriented-graph bound on arcs internal to any carrier. -/
theorem internal_arcs {A : Finset ℕ} (free : QFree D A 3) :
    2 * (∑ x ∈ A, (outN D A x).card) + A.card ≤ A.card * A.card := by
  have row (z : ℕ) (mem : z ∈ A) : (outN D A z).card + (inN D A z).card + 1 ≤ A.card := by
    have dis : Disjoint (outN D A z) (inN D A z) := disjoint_left.mpr fun x ho hi =>
      digonfree free (by decide) mem (outN_subset ho) (mem_outN.mp ho).2 (mem_inN.mp hi).2
    have sub : outN D A z ∪ inN D A z ⊆ A.erase z := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_erase.mpr ⟨fun eq => loopfree free (by decide) mem (eq ▸ (mem_outN.mp h).2), outN_subset h⟩
      · exact mem_erase.mpr ⟨fun eq => loopfree free (by decide) mem (eq ▸ (mem_inN.mp h).2), (mem_inN.mp h).1⟩
    have h := card_le_card sub
    rw [card_union_of_disjoint dis, card_erase_of_mem mem] at h
    have positive := card_pos.mpr (show A.Nonempty from ⟨z, mem⟩)
    omega
  have sums := sum_le_sum row
  have eqn : (∑ x ∈ A, (outN D A x).card) = ∑ x ∈ A, (inN D A x).card :=
    Compose.ThinRigid.sum_out_eq_sum_in D A
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, ← eqn] at sums
  omega

/-- A six-vertex high class and a five-vertex low class cannot have row quotas
six and two respectively. Their total of 46 arcs exceeds the ledger bound of 45. -/
theorem no_six_five_host {A B : Finset ℕ} (free : QFree D (A ∪ B) 3) (dis : Disjoint A B)
    (a : A.card = 6) (b : B.card = 5)
    (high : ∀ x ∈ A, 6 ≤ (outN D (A ∪ B) x).card)
    (low : ∀ x ∈ B, 2 ≤ (outN D (A ∪ B) x).card) : False := by
  have size : (A ∪ B).card = 11 := by rw [card_union_of_disjoint dis, a, b]
  have floor (x : ℕ) (hx : x ∈ A ∪ B) : 2 ≤ (outN D (A ∪ B) x).card :=
    (mem_union.mp hx).elim (fun ha => (by decide : 2 ≤ 6).trans (high x ha)) (low x)
  have cap (x : ℕ) (hx : x ∈ B) : (inN D (A ∪ B) x).card + (outN D A x).card ≤ 6 := by
    have host := mem_union_right A hx
    by_cases empty : (outN D A x).card = 0
    · have bound := indegree_cap free host (by decide : 0 < 2) (by decide) (low x hx) floor
      rw [size] at bound
      simpa [empty, rowCap] using bound
    · have sub : outN D A x ⊆ outN D (A ∪ B) x := outN_mono (subset_union_left (s₁ := A) (s₂ := B)) x
      have atMost := card_le_card (outN_subset (D := D) (W := A) (y := x))
      have bound := high_successor_cap free host sub (card_pos.mp (by omega)) (by omega)
        (fun z hz => high z (outN_subset hz))
      omega
  have ledger := incoming_ledger dis high low
  have caps := sum_le_sum cap
  have inside := internal_arcs (free.mono_set (subset_union_left (s₁ := A) (s₂ := B)))
  rw [a, b] at ledger
  rw [a] at inside
  simp [b] at caps
  omega

/-- Retain exactly the low-class quota on each low row, preserving all high
rows and the exclusion of short cycles. -/
theorem trim_low {A B : Finset ℕ} {d l : ℕ} (free : QFree D (A ∪ B) 3)
    (dis : Disjoint A B) (high : ∀ x ∈ A, d ≤ (outN D (A ∪ B) x).card)
    (low : ∀ x ∈ B, l ≤ (outN D (A ∪ B) x).card) :
    ∃ E, QFree E (A ∪ B) 3 ∧ (∀ x ∈ A, d ≤ (outN E (A ∪ B) x).card) ∧
      ∀ x ∈ B, (outN E (A ∪ B) x).card = l := by
  classical
  choose heads keep size using fun x hx => exists_subset_card_eq (low x hx)
  let S := fun x => if h : x ∈ B then heads x h else outN D (A ∪ B) x
  have sub (x) : S x ⊆ outN D (A ∪ B) x := by
    by_cases hx : x ∈ B
    · simpa [S, hx] using keep x hx
    · simp [S, hx]
  let E : CH.Digraph := fun x y => decide (y ∈ S x)
  have edges (x y) : E x y = true ↔ y ∈ S x := decide_eq_true_iff
  have rows (x) : outN E (A ∪ B) x = S x := by
    ext y
    rw [mem_outN, edges]
    exact ⟨And.right, fun hy => ⟨outN_subset (sub x hy), hy⟩⟩
  refine ⟨E, qfree_sub (fun x y h => (mem_outN.mp (sub x ((edges x y).mp h))).2) free, ?_, ?_⟩
  · intro x hx
    have no := disjoint_left.mp dis hx
    simpa [rows, S, no] using high x hx
  · intro x hx
    simpa [rows, S, hx] using size x hx

/-- The indegree count rules out the seven-by-seven host with quotas seven
and three. A low row must send to the high class by induced CH on the low class. -/
theorem no_seven_seven_host {A B : Finset ℕ} (free : QFree D (A ∪ B) 3) (dis : Disjoint A B)
    (a : A.card = 7) (b : B.card = 7)
    (high : ∀ x ∈ A, 7 ≤ (outN D (A ∪ B) x).card)
    (low : ∀ x ∈ B, 3 ≤ (outN D (A ∪ B) x).card) : False := by
  obtain ⟨E, safe, hi, lo⟩ := trim_low free dis high low
  have size : (A ∪ B).card = 14 := by rw [card_union_of_disjoint dis, a, b]
  have floor (x : ℕ) (hx : x ∈ A ∪ B) : 3 ≤ (outN E (A ∪ B) x).card :=
    (mem_union.mp hx).elim (fun ha => (by decide : 3 ≤ 7).trans (hi x ha)) (fun hb => (lo x hb).ge)
  let credit := fun x => (inN E (A ∪ B) x).card + (outN E A x).card
  have caps (x : ℕ) (hx : x ∈ B) : credit x ≤ 7 ∧ ((outN E A x).Nonempty → credit x < 7) := by
    have host := mem_union_right A hx
    have sub : outN E A x ⊆ outN E (A ∪ B) x := outN_mono subset_union_left x
    have upper := (card_le_card sub).trans (lo x hx).le
    by_cases live : (outN E A x).Nonempty
    · have bound := high_successor_cap safe host sub live (by omega) (fun z hz => hi z (outN_subset hz))
      dsimp [credit]
      have p := card_pos.mpr live
      omega
    · have bound := indegree_cap safe host (by decide : 0 < 3) (by decide) (lo x hx).ge floor
      rw [size] at bound
      have empty := not_nonempty_iff_eq_empty.mp live
      exact ⟨by simpa [credit, empty, rowCap] using bound, fun h => (live h).elim⟩
  have escape : ∃ x ∈ B, (outN E A x).Nonempty := by
    by_contra! no
    have closed (x : ℕ) (hx : x ∈ B) : 3 ≤ (outN E B x).card := by
      have h := lo x hx
      rw [outN_union, no x hx, empty_union] at h
      exact h.ge
    have h := induced_size (safe.mono_set (show B ⊆ A ∪ B from subset_union_right))
      (card_pos.mp (by omega)) (by decide : 0 < 3) (by decide) closed
    omega
  obtain ⟨x, hx, live⟩ := escape
  have summed : (∑ y ∈ B, credit y) < ∑ _ ∈ B, 7 :=
    sum_lt_sum (fun y hy => (caps y hy).1) ⟨x, hx, (caps x hx).2 live⟩
  have ledger := incoming_ledger dis hi (fun x hx => (lo x hx).ge)
  have inside := internal_arcs (safe.mono_set (show A ⊆ A ∪ B from subset_union_left))
  rw [a, b] at ledger
  rw [a] at inside
  simp [b] at summed
  change _ ≤ _ + ∑ x ∈ B, credit x at ledger
  omega

/-- In the seven-by-eight host, each low row satisfies `4(indegree+x) ≤ 28+x`,
where `x` counts its high heads. The high class has total indegree at most 35. -/
theorem no_seven_eight_host {A B : Finset ℕ} (free : QFree D (A ∪ B) 3) (dis : Disjoint A B)
    (a : A.card = 7) (b : B.card = 8)
    (high : ∀ x ∈ A, 7 ≤ (outN D (A ∪ B) x).card)
    (low : ∀ x ∈ B, 4 ≤ (outN D (A ∪ B) x).card) : False := by
  obtain ⟨E, safe, hi, lo⟩ := trim_low free dis high low
  have size : (A ∪ B).card = 15 := by rw [card_union_of_disjoint dis, a, b]
  have floor (x : ℕ) (hx : x ∈ A ∪ B) : 4 ≤ (outN E (A ∪ B) x).card :=
    (mem_union.mp hx).elim (fun ha => (by decide : 4 ≤ 7).trans (hi x ha)) (fun hb => (lo x hb).ge)
  let credit := fun x => (inN E (A ∪ B) x).card + (outN E A x).card
  have cap (x : ℕ) (hx : x ∈ B) : 4 * credit x ≤ 28 + (outN E A x).card := by
    have host := mem_union_right A hx
    have sub : outN E A x ⊆ outN E (A ∪ B) x := outN_mono subset_union_left x
    have upper := (card_le_card sub).trans (lo x hx).le
    by_cases live : (outN E A x).Nonempty
    · have bound := high_successor_cap safe host sub live (by omega) (fun z hz => hi z (outN_subset hz))
      have pos := card_pos.mpr live
      dsimp [credit]
      omega
    · have bound := indegree_cap safe host (by decide : 0 < 4) (by decide) (lo x hx).ge floor
      rw [size] at bound
      have empty := not_nonempty_iff_eq_empty.mp live
      have bound' : (inN E (A ∪ B) x).card ≤ 7 := by simpa [rowCap] using bound
      simpa [credit, empty] using (Nat.mul_le_mul_left 4 bound')
  have highCap (x : ℕ) (hx : x ∈ A) : (inN E (A ∪ B) x).card ≤ 5 := by
    have bound := indegree_cap safe (mem_union_left B hx) (by decide : 0 < 7) (by decide) (hi x hx) floor
    simpa [size, rowCap] using bound
  have rect : (∑ x ∈ A ∪ B, (outN E A x).card) = ∑ x ∈ A, (inN E (A ∪ B) x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => E i j = true)
  rw [sum_union dis] at rect
  have highSum := sum_le_sum highCap
  have lowSum := sum_le_sum cap
  have ledger := incoming_ledger dis hi (fun x hx => (lo x hx).ge)
  have inside := internal_arcs (safe.mono_set (show A ⊆ A ∪ B from subset_union_left))
  rw [a, b] at ledger
  rw [a] at inside
  simp [a] at highSum
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, b] at lowSum
  change _ ≤ _ + ∑ x ∈ B, credit x at ledger
  omega

/-- Positive endpoints at distance at most `k` in a triangle-free host, for `k ≤ 3`. -/
noncomputable def positiveBall (D : CH.Digraph) (W : Finset ℕ) (v k : ℕ) := (ball D W v k).erase v

/-- The vertices at distance exactly two. -/
noncomputable def secondShell (D : CH.Digraph) (W : Finset ℕ) (v : ℕ) :=
  positiveBall D W v 2 \ outN D W v

private theorem profile_numbers {d b c : ℕ} (small : d ≤ 7)
    (cut : b + c + 3 ≤ 2 * d) (first : 3 * d + 1 ≤ d + 3 * b)
    (second : 3 * d + 1 ≤ d + b + 3 * c)
    (capacity : d * d + b * (b + 3 - d) ≤ d * rowCap (d + b) d (b + 3 - d) +
      b * rowCap (d + b) (b + 3 - d) (b + 3 - d)) :
    (d = 6 ∧ b = 5) ∨ (d = 7 ∧ (b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8)) := by
  have upper : b ≤ 11 := by omega
  interval_cases d <;> interval_cases b <;> norm_num [rowCap] at *

/-- Every failure at a minimum-degree root of degree at most seven has degree
seven and exactly five or six second neighbors. -/
theorem strict_root_profiles {v d : ℕ} (free : QFree D W 3) (mem : v ∈ W)
    (minimum : ∀ z ∈ W, d ≤ (outN D W z).card) (atRoot : (outN D W v).card = d)
    (small : d ≤ 7) (strict : (positiveBall D W v 3).card + 3 ≤ 3 * d) :
    d = 7 ∧ ((secondShell D W v).card = 5 ∨ (secondShell D W v).card = 6) := by
  classical
  let A := outN D W v
  let H := positiveBall D W v 2
  let B := secondShell D W v
  let C := ball D W v 3 \ ball D W v 2
  change A.card = d at atRoot
  have keep : A ⊆ H := by
    intro x hx
    have hy := mem_outN.mp hx
    exact mem_erase.mpr ⟨fun eq => loopfree free (by decide) mem (eq ▸ hy.2),
      ball_mono_radius (by decide : 1 ≤ 2) ((mem_ball_one mem).mpr (Or.inr hx))⟩
  have cover : A ∪ B = H := union_sdiff_of_subset keep
  have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have size : H.card = d + B.card := by rw [← cover, card_union_of_disjoint dis, atRoot]
  have sh : H ⊆ W := fun _ hx => ball_subset (mem_of_mem_erase hx)
  have csize : H.card + C.card = (positiveBall D W v 3).card := by
    change ((ball D W v 2).erase v).card + (ball D W v 3 \ ball D W v 2).card =
      ((ball D W v 3).erase v).card
    have grow := card_le_card (ball_mono_radius (D := D) (W := W) (u := v) (by decide : 2 ≤ 3))
    have nonzero := card_pos.mpr (show (ball D W v 2).Nonempty from ⟨v, self_mem_ball mem⟩)
    rw [card_sdiff_of_subset (ball_mono_radius (by decide : 2 ≤ 3)),
      card_erase_of_mem (self_mem_ball mem), card_erase_of_mem (self_mem_ball mem)]
    omega
  have cut : B.card + C.card + 3 ≤ 2 * d := by omega
  have alive : A.Nonempty := card_pos.mp (by omega)
  have high (z : ℕ) (hz : z ∈ A) : d ≤ (outN D H z).card :=
    (minimum z (outN_subset hz)).trans (card_le_card (outN_prefix_erase_root free mem
      (by decide : 1+1 ≤ 3) ((mem_ball_one mem).mpr (Or.inr hz))))
  have lost (z : ℕ) (hz : z ∈ H) : d ≤ (outN D H z).card + C.card :=
    (minimum z (sh hz)).trans ((card_le_card (outN_prefix_loss free mem (by decide : 2+1 ≤ 3) hz)).trans
      (card_union_le _ _))
  obtain ⟨x, hx, thin⟩ := low_induced_row (free.mono_set (show A ⊆ W from outN_subset)) alive (by omega)
  have tall := high x hx
  rw [← cover, outN_union] at tall
  have split := card_union_le (outN D A x) (outN D B x)
  have bmax := card_le_card (outN_subset (D := D) (W := B) (y := x))
  have first : 3*d+1 ≤ d + 3*B.card := by omega
  obtain ⟨y, hy, thinH⟩ := low_induced_row (free.mono_set sh) (alive.mono keep) (by omega)
  have successor := lost y hy
  have second : 3*d+1 ≤ d + B.card + 3*C.card := by omega
  let l := B.card + 3 - d
  have lp : 0 < l := by dsimp [l]; omega
  have ld : l ≤ d := by dsimp [l]; omega
  have low (z : ℕ) (hz : z ∈ B) : l ≤ (outN D H z).card := by
    have := lost z (mem_sdiff.mp hz).1
    dsimp [l]
    omega
  have cap := two_class_capacity (D := D) (A := A) (B := B) (d := d) (l := l)
    (cover ▸ free.mono_set sh) dis lp ld (by omega) (cover ▸ high) (cover ▸ low)
  rw [atRoot] at cap
  obtain ⟨six, five⟩ | rest := profile_numbers small cut first second cap
  · have highSix : ∀ z ∈ A, 6 ≤ (outN D (A ∪ B) z).card := by simpa [cover, six] using high
    have lowTwo : ∀ z ∈ B, 2 ≤ (outN D (A ∪ B) z).card := by simpa [cover, l, six, five] using low
    exact (no_six_five_host (cover ▸ free.mono_set sh) dis (atRoot.trans six) five highSix lowTwo).elim
  · obtain ⟨seven, five | six | sevenB | eight⟩ := rest
    · exact ⟨seven, Or.inl five⟩
    · exact ⟨seven, Or.inr six⟩
    · have highSeven : ∀ z ∈ A, 7 ≤ (outN D (A ∪ B) z).card := by simpa [cover, seven] using high
      have lowThree : ∀ z ∈ B, 3 ≤ (outN D (A ∪ B) z).card := by simpa [cover, l, seven, sevenB] using low
      exact (no_seven_seven_host (cover ▸ free.mono_set sh) dis (atRoot.trans seven) sevenB highSeven lowThree).elim
    · have highSeven : ∀ z ∈ A, 7 ≤ (outN D (A ∪ B) z).card := by simpa [cover, seven] using high
      have lowFour : ∀ z ∈ B, 4 ≤ (outN D (A ∪ B) z).card := by simpa [cover, l, seven, eight] using low
      exact (no_seven_eight_host (cover ▸ free.mono_set sh) dis (atRoot.trans seven) eight highSeven lowFour).elim

/-- With minimum outdegree at most six, every minimum-degree root satisfies
the shifted radius-three singleton inequality. -/
theorem minimum_six_ball {v d : ℕ} (free : QFree D W 3) (mem : v ∈ W)
    (minimum : ∀ z ∈ W, d ≤ (outN D W z).card) (atRoot : (outN D W v).card = d)
    (small : d ≤ 6) : 3 * d ≤ (positiveBall D W v 3).card + 2 := by
  by_contra! bad
  have h := strict_root_profiles free mem minimum atRoot (by omega) (by omega)
  omega

/-- A vertex of outdegree at most six guarantees the shifted singleton bound
somewhere in the graph, with the actual outdegree on the right. -/
theorem exists_six_ball (free : QFree D W 3) (small : ∃ w ∈ W, (outN D W w).card ≤ 6) :
    ∃ v ∈ W, 3 * (outN D W v).card - 2 ≤ (positiveBall D W v 3).card := by
  obtain ⟨w, hw, low⟩ := small
  obtain ⟨v, hv, least⟩ := W.exists_min_image (fun z => (outN D W z).card) ⟨w, hw⟩
  have h := minimum_six_ball free hv least rfl ((least w hw).trans low)
  exact ⟨v, hv, by omega⟩

/-- info: 'LeanCH.BR.DegreeSevenShell.induced_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms induced_size

/-- info: 'LeanCH.BR.DegreeSevenShell.low_induced_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_induced_row

/-- info: 'LeanCH.BR.DegreeSevenShell.high_successor_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms high_successor_cap

/-- info: 'LeanCH.BR.DegreeSevenShell.indegree_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms indegree_cap

/-- info: 'LeanCH.BR.DegreeSevenShell.two_class_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_class_capacity

/-- info: 'LeanCH.BR.DegreeSevenShell.incoming_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_ledger

/-- info: 'LeanCH.BR.DegreeSevenShell.internal_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms internal_arcs

/-- info: 'LeanCH.BR.DegreeSevenShell.no_six_five_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_six_five_host

/-- info: 'LeanCH.BR.DegreeSevenShell.no_seven_seven_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_seven_seven_host

/-- info: 'LeanCH.BR.DegreeSevenShell.no_seven_eight_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_seven_eight_host

/-- info: 'LeanCH.BR.DegreeSevenShell.strict_root_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_root_profiles

/-- info: 'LeanCH.BR.DegreeSevenShell.minimum_six_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimum_six_ball

/-- info: 'LeanCH.BR.DegreeSevenShell.exists_six_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_six_ball

/-- info: 'LeanCH.BR.DegreeSevenShell.trim_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trim_low

end LeanCH.BR.DegreeSevenShell
