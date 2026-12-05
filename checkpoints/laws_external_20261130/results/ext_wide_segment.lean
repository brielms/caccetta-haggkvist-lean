import checkpoints.laws_external_20261130.results.ext_depth_region

namespace LeanCH.BR.ExtWideSegment
open Finset BRq2 BRq3 ExtMarkedPuncture ExtRetainedSegment ExtDepthRegion
open ExtTightDipAndWindow (bfs bfs_sub bfs_disj)

/-- Across the boundary of a partially retained shell, each retained row loses
at most one head. At most |N|−q such heads are lost in total. -/
theorem cheap_segment {D : CH.Digraph} {N : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D N q) (cap : N.card ≤ 2 * q) :
    ∀ h, h ≤ N.card → ∃ S ⊆ N, S.card = h ∧
      (∀ z ∈ S, (outN D (N \ S) z).card ≤ 1) ∧
      (∑ z ∈ S, (outN D (N \ S) z).card) ≤ N.card-q := by
  classical
  intro h
  induction h with
  | zero => intro _; exact ⟨∅,empty_subset _,card_empty,by simp,by simp⟩
  | succ h ih =>
    intro hn
    obtain ⟨S,sn,sc,one,tot⟩ := ih (by omega)
    let R := N \ S
    have rc := card_sdiff_add_card_eq_card sn
    change R.card+S.card=N.card at rc
    have ne : R.Nonempty := card_pos.mp (by omega)
    have rs : R ⊆ N := sdiff_subset
    obtain ⟨x,xr,lx⟩ : ∃ x ∈ R, (outN D R x).card ≤ (if R.card ≤ q then 0 else 1) := by
      split
      next le =>
        obtain ⟨x,hx,sink⟩ := exists_sink (free.mono_set rs) ne le
        have empty : outN D R x = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro y hy
          exact sink y (mem_outN.mp hy).1 (mem_outN.mp hy).2)
        exact ⟨x,hx,by simp [empty]⟩
      next gt =>
        by_contra! no
        have lb := corB hq (free.mono_set rs) (fun v hv => no v hv) ne
        omega
    obtain ⟨xn,xs⟩ := mem_sdiff.mp xr
    let T := insert x S
    have mono (v : ℕ) : (outN D (N \ T) v).card ≤ (outN D R v).card := by
      apply card_le_card
      intro y hy
      obtain ⟨⟨yn,yt⟩,edge⟩ := And.intro (mem_sdiff.mp (mem_outN.mp hy).1) (mem_outN.mp hy).2
      exact mem_outN.mpr ⟨mem_sdiff.mpr ⟨yn,fun ys => yt (mem_insert_of_mem ys)⟩,edge⟩
    have prev : (∑ z ∈ S, (outN D (N \ T) z).card) ≤ ∑ z ∈ S, (outN D R z).card :=
      sum_le_sum (fun z _ => mono z)
    have units : (∑ z ∈ S, (outN D R z).card) ≤ h := by
      calc
        _ ≤ ∑ _z ∈ S, 1 := sum_le_sum one
        _ = h := by simp [sc]
    refine ⟨T,insert_subset xn sn,by simp [T,xs,sc],?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with eq | zs
      · subst z; exact (mono x).trans (lx.trans (by split <;> omega))
      · exact (mono z).trans (one z zs)
    · change (∑ z ∈ insert x S, (outN D (N \ T) z).card) ≤ _
      rw [sum_insert xs]
      have mx := mono x
      change (∑ z ∈ S, (outN D R z).card) ≤ _ at tot
      split at lx <;> omega

#print axioms cheap_segment

/-- At a failed floor, expose the surviving induced graph and its completion
cost. The explicit vertex set also supports bounds centered in the prefix. -/
theorem failure_retained_budget_of_budget {D : CH.Digraph} {V : Finset ℕ} {u q r k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q) (d1 : 1 ≤ d)
    (short : (bfs D V u (k + 2)).card + e < r) :
    ∃ W, puncture D V u k ⊆ W ∧ W ⊆ V ∧ W.Nonempty ∧
      (∀ v ∈ W, 1 ≤ (outN D W v).card) ∧
      W.card + ∑ v ∈ W, (d-(outN D W v).card) ≤
        (puncture D V u k).card+h+h*(d-(e+1))+((bfs D V u (k+1)).card-q) := by
  classical
  let U := puncture D V u k
  let N := bfs D V u (k+1)
  let T := bfs D V u (k+2)
  have uv : U ⊆ V := by
    intro x hx
    obtain ⟨i,_,ix⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i ix
  have nv : N ⊆ V := bfs_sub hu _
  have un : Disjoint U N := by
    apply disjoint_left.mpr
    intro x xu xn
    obtain ⟨i,hi,ix⟩ := mem_biUnion.mp xu
    have il := (mem_Icc.mp hi).2
    exact disjoint_left.mp (bfs_disj i (k+1) (by omega)) ix xn
  change N.card+d ≤ r+h at width
  obtain ⟨S,sn,sc,one,total⟩ := cheap_segment (by omega) (free.mono_set nv) nq h hsize
  have ds := un.mono_right sn
  have wv : U ∪ S ⊆ V := union_subset uv (sn.trans nv)
  have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
    intro v vu
    have h : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
      intro x hx
      obtain ⟨xa,xmiss⟩ := mem_sdiff.mp hx
      have loc := puncture_step (k := k) free hu (by omega) vu xa
      rw [puncture_succ] at loc
      refine mem_outN.mpr ⟨?_,(mem_outN.mp xa).2⟩
      rcases mem_union.mp loc with a | a
      · exact mem_union_left _ a
      · by_cases xs : x ∈ S
        · exact mem_union_right _ xs
        · exact (xmiss (mem_sdiff.mpr ⟨a,xs⟩)).elim
    have hcap := card_le_card h
    have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
    have size := card_sdiff_add_card_eq_card sn
    have := deg v (uv vu)
    omega
  have keep : ∀ z ∈ S, e+1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
    intro z zs
    have loc : ∀ x ∈ outN D V z, x ∈ U ∪ N ∪ T := by
      intro x hx
      have zN := sn zs
      have z5 : z ∈ puncture D V u (k+1) := by
        rw [puncture_succ]; exact mem_union_right _ zN
      have h := puncture_step (k := k+1) free hu (by omega) z5 hx
      rw [puncture_succ (k := k+1), puncture_succ (k := k)] at h
      exact h
    have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (loc x hx) with a | xt
      · apply mem_union_left
        rcases mem_union.mp a with xu | xn
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu,(mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs,(mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn,xs⟩,(mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xt
    have lc := (card_le_card splitHeads).trans (card_union_le _ _)
    have uc := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
    have := deg z (nv (sn zs))
    change T.card+e<r at short
    omega
  have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with a | a
    · have := core v a; omega
    · have := keep v a
      rcases safe with e1 | narrow
      · have := one v a
        omega
      · change N.card ≤ q at narrow
        have row := Finset.single_le_sum (f := fun z => (outN D (N \ S) z).card)
          (fun _ _ => Nat.zero_le _) a
        omega
  have ne : S.Nonempty := card_pos.mp (by omega)
  have zero : ∑ z ∈ U, (d-(outN D (U ∪ S) z).card)=0 :=
    sum_eq_zero (fun z hz => Nat.sub_eq_zero_of_le (core z hz))
  have costs : (∑ z ∈ S, (d-(outN D (U ∪ S) z).card)) ≤ h*(d-(e+1))+(N.card-q) := by
    calc
      _ ≤ ∑ z ∈ S, (d-(e+1)+(outN D (N \ S) z).card) := by
        apply sum_le_sum
        intro z hz
        have := keep z hz
        omega
      _ = h*(d-(e+1))+(∑ z ∈ S, (outN D (N \ S) z).card) := by
        rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),sc]
      _ ≤ _ := Nat.add_le_add_left total _
  refine ⟨U ∪ S,subset_union_left,wv,ne.mono subset_union_right,pos,?_⟩
  rw [card_union_of_disjoint ds,sum_union ds,zero,zero_add,sc]
  change U.card+h+_ ≤ U.card+h+h*(d-(e+1))+(N.card-q)
  omega

theorem failure_retained_budget {D : CH.Digraph} {V : Finset ℕ} {u q r k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (e1 : 1 ≤ e) (d1 : 1 ≤ d)
    (short : (bfs D V u (k + 2)).card + e < r) :
    ∃ W, puncture D V u k ⊆ W ∧ W ⊆ V ∧ W.Nonempty ∧
      (∀ v ∈ W, 1 ≤ (outN D W v).card) ∧
      W.card + ∑ v ∈ W, (d-(outN D W v).card) ≤
        (puncture D V u k).card+h+h*(d-(e+1))+((bfs D V u (k+1)).card-q) :=
  failure_retained_budget_of_budget free hu deg kq nq hpos hsize width (Or.inl e1) d1 short

/-- Cost inequality at a failure, for a top shell of size at most 2q.
The extra term |N|−q counts all the potential losses in the retained segment. -/
theorem failure_cost {D : CH.Digraph} {V : Finset ℕ} {u q r k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (e1 : 1 ≤ e) (ed : e < d)
    (short : (bfs D V u (k + 2)).card + e < r) (ch : ExtRowInduction.CHdegAt q d) :
    q*d < (puncture D V u k).card+h+h*(d-(e+1))+((bfs D V u (k+1)).card-q) := by
  obtain ⟨W,_,wv,ne,pos,cost⟩ :=
    failure_retained_budget free hu deg kq nq hpos hsize width e1 (by omega) short
  have lb := BRsGen.deficiency_bound_of_size (d := d) (n := q*d+1)
    (fun F A hf hm hn => ch F A hn hm hf) (free.mono_set wv) pos ne
  omega

#print axioms failure_cost
#print axioms failure_retained_budget
end LeanCH.BR.ExtWideSegment
