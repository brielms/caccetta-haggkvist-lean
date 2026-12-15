import checkpoints.direct_capstone.DirectCH.DuplexInterior

/-! # Large selected sets can only send small selections outside themselves -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


open Adaptive
omit [DecidableEq V] in
lemma inc (F : Data D w d) {A B : Finset V} (s : A ⊆ B) : mass w A ≤ mass w B :=
  sum_le_sum_of_subset_of_nonneg s (fun i _ _ => F.nn i)

private lemma total_pair (F : Data D w d) {A B C : Finset V}
    (dis : Disjoint A B) (a : A ⊆ C) (b : B ⊆ C) : mass w A + mass w B ≤ mass w C := by
  simpa only [mass, sum_union dis] using inc F (union_subset a b)

private lemma growth (F : Data D w d) (sel : Selection D w T)
    {j : V} {B R : Finset V} (ne : B.Nonempty)
    (sub : B ⊆ T j) (dis : Disjoint B R)
    (hide : ∀ k ∈ B, ∀ m ∈ R, ¬ D k m) :
    mass w (outN D j ∩ R) ≤ Adaptive.c * (mass w (T j) - mass w B) + 15/1000 * mass w (T j) := by
  obtain ⟨k, hk, low⟩ := Cost.child_row F.free F.nn
    beta_pos.le beta_lt beta_cubic B ne
  have full : Disjoint (outN D j) (reached D j (T j)) :=
    disjoint_left.mpr fun m h h' =>
      (mem_gaps.mp (reach_mem.mp h').1).2.1 (mem_outN.mp h)
  have inside : outN D k \ B ⊆ outN D j ∪ reached D j (T j) := by
    intro m hm
    obtain ⟨e, _⟩ := mem_sdiff.mp hm
    by_cases mt : m ∈ T j
    · exact mem_union_left _ (sel.sub j mt)
    rcases mem_union.mp (escape F sel (sub hk) (mem_outN.mp e) mt) with a | a
    · exact mem_union_left _ (mem_sdiff.mp a).1
    exact mem_union_right _ a
  have a : Disjoint B (outN D k \ B) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have c : Disjoint (B ∪ (outN D k \ B)) (outN D j ∩ R) := by
    apply disjoint_left.mpr
    intro m hm mm
    have mr := (mem_inter.mp mm).2
    rcases mem_union.mp hm with e|e
    · exact disjoint_left.mp dis e mr
    exact hide k hk m mr (mem_outN.mp (mem_sdiff.mp e).1)
  have both := total_pair F c (union_subset ((sub.trans (sel.sub j)).trans
    subset_union_left) inside)
    (inter_subset_left.trans subset_union_left)
  have ub := sel.upper j
  have reg := (F.reg j).trans (F.reg k).symm
  unfold cutoff at ub
  unfold Adaptive.c mass at *
  rw [sum_union a, sum_union full] at both
  linarith only [both, reg, ub, low, sum_inter_add_sum_sdiff (outN D k) B w,
    mul_nonneg beta_pos.le (F.nn k)]


def exceptional (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (T : V → Finset V)
    (i : V) :=
  (extSet D T i).filter fun k => 327 / 1000 * mass w (T i) < mass w (T i \ inN D k)

def good (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (T : V → Finset V)
    (i : V) := extSet D T i \ exceptional D w T i

lemma exceptional_small (F : Data D w d) (S : Selection D w T) (big : 0 < mass w (T i)) :
    mass w (exceptional D w T i) ≤ 89 / 1000 * mass w (T i) := by
  let R := exceptional D w T i
  have a : mass w R * (327/1000 * mass w (T i)) ≤ 29/1000 * mass w (T i) ^ 2 := by
    unfold mass
    rw [sum_mul]
    apply le_trans _ (totals F S i).2
    apply le_trans (sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (mem_filter.mp hk).2.le (F.nn k))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun k _ _ => mul_nonneg (F.nn k) (sum_nonneg fun j _ => F.nn j))
  apply le_of_mul_le_mul_right _ big
  change mass w R * _ ≤ _
  linarith only [a,sq_nonneg (mass w (T i))]

/-- A repeated cheap row cannot reach a well-covered exterior target
when its size is controlled relative to its parent's selection. -/
lemma small_child (F : Data D w d) (S : Selection D w T) (big : 0 < mass w (T i))
    (hj : j ∈ T i) (rel : 15 / 1000 * mass w (T j) ≤ 535 / 10000 * mass w (T i)) :
    mass w (T j) ≤ inside D w (T i) j + 89 / 1000 * mass w (T i) ∧
    Disjoint (T j) (good D w T i) := by
  let B := (T j \ T i).filter fun k => mass w (T i \ inN D k) ≤
    327 / 1000 * mass w (T i)
  let R := exceptional D w T i
  have sm : mass w R ≤ 89 / 1000 * mass w (T i) := exceptional_small F S big
  have cover : T j ⊆ ((outN D j ∩ T i) ∪ R) ∪ B := by
    intro k hk
    by_cases ki : k ∈ T i
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨S.sub j hk,ki⟩))
    by_cases no : mass w (T i \ inN D k) ≤ 327/1000 * mass w (T i)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,ki⟩,no⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨escape F S hj (mem_outN.mp (S.sub j hk)) ki,lt_of_not_ge no⟩))
  have union (A C : Finset V) : mass w (A ∪ C) ≤ mass w A + mass w C := by
    unfold mass
    linarith only [sum_union_inter (f := w) (s₁ := A) (s₂ := C),
      show 0 ≤ ∑ k ∈ A ∩ C, w k from sum_nonneg fun _ _ => F.nn _]
  have m : mass w (T j) ≤ inside D w (T i) j + 89/1000 * mass w (T i) + mass w B :=
    (inc F cover).trans ((union _ B).trans (add_le_add_left
      ((union _ R).trans (add_le_add_right sm _)) _))
  rcases B.eq_empty_or_nonempty with e|ne
  · refine ⟨by simpa [e,mass] using m, disjoint_left.mpr ?_⟩
    intro k kj ki
    obtain ⟨out,no⟩ := mem_sdiff.mp ki
    have miss : k ∉ T i := by
      rcases mem_union.mp out with a | a
      · exact (mem_sdiff.mp a).2
      exact fun kT => (mem_gaps.mp (reach_mem.mp a).1).2.1 (mem_outN.mp (S.sub i kT))
    have inB : k ∈ B := mem_filter.mpr ⟨mem_sdiff.mpr ⟨kj,miss⟩,
      le_of_not_gt fun gt => no (mem_filter.mpr ⟨out,gt⟩)⟩
    simp [e] at inB
  have sub : B ⊆ T j := (filter_subset _ _).trans sdiff_subset
  have dis : Disjoint B (T i) :=
    disjoint_left.mpr fun _ hk => (mem_sdiff.mp (mem_filter.mp hk).1).2
  have hide (k) (hk : k ∈ B) (l) (hl : l ∈ T i) (kl : D k l) : False := by
    have ss : outN D l ∩ T i ⊆ T i \ inN D k := by
      intro a ha
      obtain ⟨la, ta⟩ := mem_inter.mp ha
      exact mem_sdiff.mpr ⟨ta,fun ak =>
        isQFree_no_tri le_rfl F.free kl (mem_outN.mp la) (mem_inN.mp ak)⟩
    have a := (floor_in F S hl).trans ((inc F ss).trans (mem_filter.mp hk).2)
    unfold cutoff c beta at a
    linarith only [big,a]
  have a := growth F S ne sub dis hide
  have b := floor_in F S hj
  unfold inside at b m
  unfold cutoff c beta at b
  unfold c beta at a
  exfalso
  linarith only [a,b,rel,m,big]

end
end LeanCH.DirectCapstone.PathPrune.Duplex
