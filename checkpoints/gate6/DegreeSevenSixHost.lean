import checkpoints.gate6.DegreeSevenShell
import LeanCH.BR.BRWideFirstFunnel

namespace LeanCH.BR.DegreeSevenShell

open Finset BRq2 BRq3 BR45

variable {E : CH.Digraph} {A B : Finset ℕ}

private theorem split_out (x : ℕ) (dis : Disjoint A B) :
    (outN E (A ∪ B) x).card = (outN E A x).card + (outN E B x).card := by
  rw [outN_union, card_union_of_disjoint (dis.mono outN_subset outN_subset)]

/-- The indegree ledger forces exactly one low-class vertex to send to the high class. -/
private theorem unique_feeder (safe : QFree E (A ∪ B) 3) (dis : Disjoint A B)
    (a : A.card = 7) (b : B.card = 6) (high : ∀ x ∈ A, 7 ≤ (outN E (A ∪ B) x).card)
    (low : ∀ x ∈ B, (outN E (A ∪ B) x).card = 2) :
    ∃ z ∈ B, (outN E A z).Nonempty ∧ ∀ y ∈ B, y ≠ z → outN E A y = ∅ := by
  classical
  let X := fun x => (outN E A x).card
  let P := B.filter (fun x => 0 < X x)
  let J := A.filter (fun x => 4 ≤ X x)
  let N := fun x => (inN E (A ∪ B) x).card
  have size : (A ∪ B).card = 13 := by rw [card_union_of_disjoint dis, a, b]
  have floor (x : ℕ) (hx : x ∈ A ∪ B) : 2 ≤ (outN E (A ∪ B) x).card :=
    (mem_union.mp hx).elim (fun ha => (by decide : 2 ≤ 7).trans (high x ha)) (fun hb => (low x hb).ge)
  have lowCap (x : ℕ) (hx : x ∈ B) : N x + X x + 3 * (if 0 < X x then 1 else 0) ≤ 8 := by
    have sub : outN E A x ⊆ outN E (A ∪ B) x := outN_mono subset_union_left x
    have upper : X x ≤ 2 := (card_le_card sub).trans (low x hx).le
    by_cases live : 0 < X x
    · have h := high_successor_cap safe (mem_union_right A hx) sub (card_pos.mp live) (by omega : X x ≤ 27)
        (fun z hz => high z (outN_subset hz))
      change N x + 1 + X x + 7 ≤ _ + (X x - 1) / 3 at h
      rw [size] at h
      simp only [ite_eq_left live]
      omega
    · have h := indegree_cap safe (mem_union_right A hx) (by decide : 0 < 2) (by decide) (low x hx).ge floor
      have h' : N x ≤ 8 := by simpa [N, size, rowCap] using h
      simp [Nat.eq_zero_of_not_pos live, h']
  have posA (x : ℕ) (hx : x ∈ A) : 1 ≤ X x := by
    have h := high x hx
    rw [split_out x dis] at h
    have k := card_le_card (outN_subset (D := E) (W := B) (y := x))
    change 1 ≤ (outN E A x).card
    omega
  have highCap (x : ℕ) (hx : x ∈ A) : N x + X x ≤ 5 + (if 4 ≤ X x then 1 else 0) := by
    have sub : outN E A x ⊆ outN E (A ∪ B) x := outN_mono subset_union_left x
    have excludes : outN E A x ⊆ A.erase x := fun y hy => mem_erase.mpr
      ⟨fun eq => loopfree safe (by decide) (mem_union_left B hx) (eq ▸ (mem_outN.mp hy).2), outN_subset hy⟩
    have upper := card_le_card excludes
    rw [card_erase_of_mem hx, a] at upper
    change X x ≤ 7 - 1 at upper
    have h := high_successor_cap safe (mem_union_left B hx) sub (card_pos.mp (posA x hx)) (by omega : X x ≤ 27)
      (fun z hz => high z (outN_subset hz))
    change N x + 1 + X x + 7 ≤ _ + (X x - 1) / 3 at h
    rw [size] at h
    split <;> omega
  have degreeSum (x : ℕ) (hx : x ∈ A) : 1 + 3 * (if 4 ≤ X x then 1 else 0) ≤ X x := by
    have := posA x hx
    split <;> omega
  have point (x : ℕ) (_hx : x ∈ B) : (if 0 < X x then 1 else 0) ≤ X x := by split <;> omega
  have ip : (∑ x ∈ B, (if 0 < X x then (1 : ℕ) else 0)) = P.card := by simp [P]
  have ij : (∑ x ∈ A, (if 4 ≤ X x then (1 : ℕ) else 0)) = J.card := by simp [J]
  have s1 := sum_le_sum lowCap
  have s2 := sum_le_sum highCap
  have s3 := sum_le_sum degreeSum
  have s4 := sum_le_sum point
  simp only [sum_add_distrib, ← mul_sum, ip, ij, sum_const, nsmul_eq_mul, Nat.cast_id, a, b, mul_one] at s1 s2 s3 s4
  have rect : (∑ x ∈ A ∪ B, X x) = ∑ x ∈ A, N x :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => E i j = true)
  rw [sum_union dis] at rect
  have ledger := incoming_ledger dis high (fun x hx => (low x hx).ge)
  rw [a, b] at ledger
  change 7*7+6*2 ≤ (∑ x ∈ A, X x) + ∑ x ∈ B, (N x + X x) at ledger
  rw [sum_add_distrib] at ledger
  have bound := internal_arcs (safe.mono_set (show A ⊆ A ∪ B from subset_union_left))
  rw [a] at bound
  change 2 * (∑ x ∈ A, X x) + 7 ≤ 7*7 at bound
  have nonempty : P.Nonempty := by
    by_contra! empty
    have closed (x : ℕ) (hx : x ∈ B) : 2 ≤ (outN E B x).card := by
      have zero : X x = 0 := by
        by_contra! nz
        have hit : x ∈ P := mem_filter.mpr ⟨hx, by omega⟩
        simp [empty] at hit
      have row := low x hx
      rw [split_out x dis] at row
      change (outN E A x).card = 0 at zero
      omega
    have h := induced_size (safe.mono_set (show B ⊆ A ∪ B from subset_union_right))
      (card_pos.mp (by omega)) (by decide : 0 < 2) (by decide) closed
    omega
  have positive := card_pos.mpr nonempty
  have one : P.card = 1 := by omega
  obtain ⟨z, hz, only⟩ := card_eq_one_iff_existsUnique.mp one
  obtain ⟨inB, uses⟩ := mem_filter.mp hz
  refine ⟨z, inB, card_pos.mp uses, ?_⟩
  intro y hy neq
  apply not_nonempty_iff_eq_empty.mp
  intro hits
  exact neq (only y (mem_filter.mpr ⟨hy, card_pos.mpr hits⟩))

private theorem erase_out (x v : ℕ) (S : Finset ℕ) :
    outN E (S.erase v) x = (outN E S x).erase v := by
  unfold outN
  exact filter_erase ..

/-- The seven-by-six two-class host cannot realize row quotas seven and two. -/
theorem no_seven_six_host {D : CH.Digraph} (free : QFree D (A ∪ B) 3) (dis : Disjoint A B)
    (aSize : A.card = 7) (bSize : B.card = 6) (high : ∀ x ∈ A, 7 ≤ (outN D (A ∪ B) x).card)
    (low : ∀ x ∈ B, 2 ≤ (outN D (A ∪ B) x).card) : False := by
  classical
  obtain ⟨E, safe, hi, lo⟩ := trim_low free dis high low
  obtain ⟨z, zb, exitZ, only⟩ := unique_feeder safe dis aSize bSize hi lo
  obtain ⟨a, ha⟩ := exitZ
  obtain ⟨aA, za⟩ := mem_outN.mp ha
  let Y := B.erase z
  let F := Y.filter (fun y => E y z = false)
  have ySize : Y.card = 5 := by change (B.erase z).card = 5; rw [card_erase_of_mem zb, bSize]
  have Bfree := safe.mono_set (show B ⊆ A ∪ B from subset_union_right)
  have Afree := safe.mono_set (show A ⊆ A ∪ B from subset_union_left)
  have Btwo (x : ℕ) (hx : x ∈ Y) : (outN E B x).card = 2 := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hx
    have h := lo x mem
    simpa [split_out x dis, only x mem ne] using h
  have Yone (x : ℕ) (hx : x ∈ Y) : 1 ≤ (outN E Y x).card := by
    rw [show Y = B.erase z by rfl, erase_out]
    by_cases hit : z ∈ outN E B x
    · rw [card_erase_of_mem hit, Btwo x hx]
    · rw [erase_eq_of_notMem hit, Btwo x hx]
      decide
  have Ftwo (x : ℕ) (hx : x ∈ F) : 2 ≤ (outN E Y x).card := by
    obtain ⟨inY, no⟩ := mem_filter.mp hx
    have excludes : z ∉ outN E B x := fun h => Bool.noConfusion (no.symm.trans (mem_outN.mp h).2)
    rw [show Y = B.erase z by rfl, erase_out, erase_eq_of_notMem excludes, Btwo x inY]
  have smallF := BRsGen.small_one_core_high_count (q := 3) (D := E) (X := Y) (H := F)
    (by decide) (Bfree.mono_set (erase_subset ..)) Yone (card_pos.mp (by omega)) (by omega) (filter_subset ..) Ftwo
  have predCap : outN E B a ⊆ F := by
    intro x hx
    obtain ⟨inB, ax⟩ := mem_outN.mp hx
    have neq : x ≠ z := fun eq => digonfree safe (by decide) (mem_union_right A zb) (mem_union_left B aA) za (eq ▸ ax)
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨neq, inB⟩, Bool.eq_false_iff.mpr ?_⟩
    intro xz
    exact safe z 3 (by decide) (by decide) (.step (mem_union_left B aA) za
      (.step (mem_union_right A inB) ax (.step (mem_union_right A zb) xz (.refl z))))
  let T := outN E A a
  let X := A.erase a
  have xs : X.card = 6 := by change (A.erase a).card = 6; rw [card_erase_of_mem aA, aSize]
  have ta : T ⊆ X := fun x hx => mem_erase.mpr
    ⟨fun eq => loopfree Afree (by decide) aA (eq ▸ (mem_outN.mp hx).2), outN_subset hx⟩
  have big : 5 ≤ T.card := by
    have e := hi a aA
    rw [split_out a dis] at e
    have p := card_le_card predCap
    change 5 ≤ (outN E A a).card
    omega
  have upper := card_le_card ta
  have xFree : QFree E X 3 := Afree.mono_set (erase_subset ..)
  have posA (x : ℕ) (hx : x ∈ A) : 1 ≤ (outN E A x).card := by
    have h := hi x hx
    rw [split_out x dis] at h
    have m := card_le_card (outN_subset (D := E) (W := B) (y := x))
    omega
  have rowsT (x : ℕ) (hx : x ∈ T) : 2 ≤ (outN E X x).card := by
    have ax := (mem_outN.mp hx).2
    have inA := outN_subset hx
    have nz : z ∉ outN E B x := fun hz => safe z 3 (by decide) (by decide)
      (.step (mem_union_left B aA) za (.step (mem_union_left B inA) ax
        (.step (mem_union_right A zb) (mem_outN.mp hz).2 (.refl z))))
    have m : outN E B x ⊆ B.erase z := fun y hy => mem_erase.mpr ⟨fun eq => nz (eq ▸ hy), outN_subset hy⟩
    have p := card_le_card m
    rw [card_erase_of_mem zb, bSize] at p
    have row := hi x inA
    rw [split_out x dis] at row
    have excludes : a ∉ outN E A x := fun h => digonfree Afree (by decide) aA inA ax (mem_outN.mp h).2
    rw [show X = A.erase a by rfl, erase_out, erase_eq_of_notMem excludes]
    omega
  by_cases all : ∀ x ∈ X, 1 ≤ (outN E X x).card
  · have less := BRsGen.small_one_core_high_count (q := 3) (D := E) (X := X) (H := T)
      (by decide) xFree all (card_pos.mp (by omega)) (by omega) ta rowsT
    omega
  · push Not at all
    obtain ⟨w, wx, empty⟩ := all
    have wA := mem_of_mem_erase wx
    have noT : w ∉ T := fun h => (show ¬2 ≤ (outN E X w).card by omega) (rowsT w h)
    have wa : E w a = true := by
      by_contra! miss
      have no : a ∉ outN E A w := fun h => miss (mem_outN.mp h).2
      have small := posA w wA
      rw [show X = A.erase a by rfl, erase_out, erase_eq_of_notMem no] at empty
      omega
    have single : X \ T = {w} := by
      have size := card_sdiff_add_card_eq_card ta
      have wIn := mem_sdiff.mpr ⟨wx, noT⟩
      exact eq_singleton_iff_unique_mem.mpr ⟨wIn, fun y hy => card_le_one.mp (by omega) y hy w wIn⟩
    have inside (x : ℕ) (hx : x ∈ T) : (outN E X x) ⊆ outN E T x := by
      intro y hy
      apply mem_outN.mpr
      refine ⟨?_, (mem_outN.mp hy).2⟩
      by_contra h
      have inDiff := mem_sdiff.mpr ⟨outN_subset hy, h⟩
      have eq : y = w := mem_singleton.mp (single ▸ inDiff : y ∈ {w})
      exact Afree w 3 (by decide) (by decide) (.step aA wa (.step (outN_subset hx) (mem_outN.mp hx).2
        (.step wA (eq ▸ (mem_outN.mp hy).2) (.refl w))))
    have req := induced_size (xFree.mono_set ta) (card_pos.mp (by omega)) (by decide : 0 < 2) (by decide)
      (fun x hx => (rowsT x hx).trans (card_le_card (inside x hx)))
    omega

/-- A degree-seven root with six exact second neighbors satisfies the shifted
bound at the root itself when the ambient minimum degree is seven. -/
theorem six_second_root {D : CH.Digraph} {W : Finset ℕ} {v : ℕ} (free : QFree D W 3) (mem : v ∈ W)
    (minimum : ∀ x ∈ W, 7 ≤ (outN D W x).card) (seven : (outN D W v).card = 7)
    (six : (secondShell D W v).card = 6) : 19 ≤ (positiveBall D W v 3).card := by
  by_contra! short
  let A := outN D W v
  let B := secondShell D W v
  let H := positiveBall D W v 2
  let C := ball D W v 3 \ ball D W v 2
  change A.card = 7 at seven
  change B.card = 6 at six
  have inside : A ⊆ H := fun x hx => mem_erase.mpr
    ⟨fun eq => loopfree free (by decide) mem (eq ▸ (mem_outN.mp hx).2),
      ball_mono_radius (by decide : 1 ≤ 2) ((mem_ball_one mem).mpr (Or.inr hx))⟩
  have cover : A ∪ B = H := union_sdiff_of_subset inside
  have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have size : H.card = 13 := by rw [← cover, card_union_of_disjoint dis, seven, six]
  have cSize : C.card ≤ 5 := by
    have mono := ball_mono_radius (D := D) (W := W) (u := v) (by decide : 2 ≤ 3)
    have count := card_sdiff_add_card_eq_card mono
    change C.card + (ball D W v 2).card = (ball D W v 3).card at count
    change ((ball D W v 3).erase v).card < 19 at short
    change ((ball D W v 2).erase v).card = 13 at size
    rw [card_erase_of_mem (self_mem_ball mem)] at short size
    omega
  have sub : H ⊆ W := fun _ h => ball_subset (mem_of_mem_erase h)
  apply no_seven_six_host (cover ▸ free.mono_set sub) dis seven six
  · intro x hx
    rw [cover]
    exact (minimum x (outN_subset hx)).trans (card_le_card (outN_prefix_erase_root free mem
      (by decide : 1+1 ≤ 3) ((mem_ball_one mem).mpr (Or.inr hx))))
  · intro x hx
    rw [cover]
    have inH := (mem_sdiff.mp hx).1
    have ht := (minimum x (sub inH)).trans ((card_le_card (outN_prefix_loss free mem (by decide : 2+1 ≤ 3) inH)).trans
      (card_union_le _ _))
    change 7 ≤ (outN D H x).card + C.card at ht
    omega

/-- info: 'LeanCH.BR.DegreeSevenShell.no_seven_six_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_seven_six_host
/-- info: 'LeanCH.BR.DegreeSevenShell.six_second_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_second_root

end LeanCH.BR.DegreeSevenShell
