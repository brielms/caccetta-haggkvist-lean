import checkpoints.laws_external_20261130.results.ext_marked_puncture
import checkpoints.laws_external_20261130.results.ext_row_induction
import LeanCH.BR.BRHalfBallWindowCap
import LeanCH.BR.BRBoundaryDeficiency

namespace LeanCH.BR.ExtRetainedSegment
open Finset BRq2 BRq3 ExtMarkedPuncture
open ExtTightDipAndWindow (bfs bfs_disj bfs_sub)
open ExtRowInduction (CHdegAt)

/-- Full radius q−1 from each root of a nonempty minimum-degree host. -/
def BallGrowth (q d : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (V : Finset ℕ), QFree D V q →
    (∀ v ∈ V, d ≤ (outN D V v).card) → ∀ u ∈ V, 1+d*(q-1) ≤ (ball D V u (q-1)).card

theorem ballGrowth_iff {q d : ℕ} : BallGrowth q d ↔ Ball q d := by
  constructor
  · intro g D V hf reg u hu
    have h := g D V hf (fun v hv => (reg v hv).ge) u hu
    omega
  · intro g D V hf deg u hu
    have := BR45.ball_of_min g hf deg u hu
    omega

theorem shen_degree {q d : ℕ} (hd : 2 ≤ d) (hq : 2 * d - 2 ≤ q) : CHdegAt q d := by
  intro D V ne deg hf
  exact BRsGen.order_in_window d hd q hq hf deg ne

theorem last_segment {D : CH.Digraph} {N : Finset ℕ} {q : ℕ}
    (free : QFree D N q) (nq : N.card ≤ q) :
    ∀ h, h ≤ N.card → ∃ S ⊆ N, S.card=h ∧ ∀ z ∈ S, outN D N z ⊆ S := by
  classical
  intro h
  induction h with
  | zero => intro _; exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ h ih =>
    intro hn
    obtain ⟨S,sn,sc,closed⟩ := ih (by omega)
    have c := card_sdiff_add_card_eq_card sn
    obtain ⟨x,xm,sink⟩ := BRq3.exists_sink (free.mono_set (sdiff_subset (t := S)))
      (card_pos.mp (by omega)) ((card_le_card sdiff_subset).trans nq)
    obtain ⟨xn,xs⟩ := mem_sdiff.mp xm
    refine ⟨insert x S,insert_subset xn sn,by rw [card_insert_of_notMem xs,sc],?_⟩
    intro z zm y hy
    rcases mem_insert.mp zm with eq | zs
    · subst z
      by_cases ys : y ∈ S
      · exact mem_insert_of_mem ys
      · exact (sink y (mem_sdiff.mpr ⟨(mem_outN.mp hy).1,ys⟩) (mem_outN.mp hy).2).elim
    · exact mem_insert_of_mem (closed z zs hy)

/-- Sufficient order bound for the completed induced graph. All widths and
the number of retained vertices are free. -/
private theorem segment_from_deficiency {D : CH.Digraph} {V : Finset ℕ} {u q r k h d t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ q)
    (hd : 1 ≤ d) (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (tpos : 1 ≤ t)
    (bill : ℕ) (order : (puncture D V u k).card + h + h*(d - t) < bill)
    (size : ∀ (F : CH.Digraph) (W : Finset ℕ), QFree F W q →
      (∀ v ∈ W, 1 ≤ (outN F W v).card) → W.Nonempty →
      W.card = (puncture D V u k).card + h →
      bill ≤ W.card + ∑ v ∈ W, (d - (outN F W v).card)) :
    ∃ z ∈ bfs D V u (k+1), (outN D V z \ bfs D V u (k+2)).card < t ∧
      r < (bfs D V u (k+2)).card+t := by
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
  obtain ⟨S,sn,sc,last⟩ := last_segment (free.mono_set nv) nq h hsize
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
  by_contra! fail
  have tbound : ∀ z ∈ S, t ≤ (outN D (U ∪ S) z).card := by
    intro z zs
    have loc : ∀ x ∈ outN D V z, x ∈ U ∪ N ∪ T := by
      intro x hx
      have zN := sn zs
      have z5 : z ∈ puncture D V u (k+1) := by
        rw [puncture_succ]; exact mem_union_right _ zN
      have h := puncture_step (k := k+1) free hu (by omega) z5 hx
      rw [puncture_succ (k := k+1), puncture_succ (k := k)] at h
      exact h
    have kle : outN D V z \ T ⊆ outN D (U ∪ S) z := by
      intro x hx
      obtain ⟨xa,xt⟩ := mem_sdiff.mp hx
      have step := (mem_union.mp (loc x xa)).resolve_right xt
      refine mem_outN.mpr ⟨?_,(mem_outN.mp xa).2⟩
      rcases mem_union.mp step with xU | xN
      · exact mem_union_left _ xU
      · exact mem_union_right _ (last z zs (mem_outN.mpr ⟨xN,(mem_outN.mp xa).2⟩))
    have hle := card_le_card kle
    have dcard := card_le_card_sdiff_add_card (s := outN D V z) (t := T)
    have dmin := deg z (nv (sn zs))
    by_contra! small
    have short : (outN D V z \ T).card < t := by omega
    have f := fail z (sn zs) short
    change T.card+t ≤ r at f
    omega
  have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with a | a
    · exact hd.trans (core v a)
    · exact tpos.trans (tbound v a)
  have snon : S.Nonempty := card_pos.mp (by omega)
  have lb := size D (U ∪ S) (free.mono_set wv) pos (snon.mono subset_union_right)
    (by rw [card_union_of_disjoint ds,sc])
  have zero : ∑ v ∈ U, (d-(outN D (U ∪ S) v).card)=0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (core v hv))
  have overcost : ∑ v ∈ S, (d-(outN D (U ∪ S) v).card) ≤ S.card*(d-t) := by
    calc
      _ ≤ ∑ _v ∈ S, (d-t) := sum_le_sum (fun v hv => Nat.sub_le_sub_left (tbound v hv) d)
      _ = _ := sum_const_nat (fun _ _ => rfl)
  rw [card_union_of_disjoint ds,sum_union ds,zero,zero_add,sc] at lb
  rw [sc] at overcost
  change U.card+h+h*(d-t) < bill at order
  omega

theorem retained_segment {D : CH.Digraph} {V : Finset ℕ} {u q r k h d t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ q)
    (hd : 1 ≤ d) (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (tpos : 1 ≤ t)
    (order : (puncture D V u k).card + h + h*(d - t) ≤ q * d) (ch : CHdegAt q d) :
    ∃ z ∈ bfs D V u (k+1), (outN D V z \ bfs D V u (k+2)).card < t ∧
      r < (bfs D V u (k+2)).card+t := by
  apply segment_from_deficiency free hu deg kq nq hd hpos hsize width tpos (q*d+1) (by omega)
  intro F W hf pos ne _
  exact BRsGen.deficiency_bound_of_size (fun G A hg hm hn => ch G A hn hm hg) hf pos ne

/-- On the regular boundary a proper induced core pays one extra unit of deficiency. -/
theorem retained_segment_strict {D : CH.Digraph} {V : Finset ℕ} {u q r k h d t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ q)
    (hd : 1 ≤ d) (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (tpos : 1 ≤ t)
    (order : (puncture D V u k).card + h + h*(d - t) ≤ q * d + 1)
    (small : (puncture D V u k).card + h < q * d + 1) (d3 : 3 ≤ d) (window : 2 * d - 1 ≤ q) :
    ∃ z ∈ bfs D V u (k+1), (outN D V z \ bfs D V u (k+2)).card < t ∧
      r < (bfs D V u (k+2)).card+t := by
  apply segment_from_deficiency free hu deg kq nq hd hpos hsize width tpos (q*d+2) (by omega)
  intro F W hf pos ne wc
  apply BRsGen.deficiency_strict_of_size_regular (by omega : 1 ≤ q)
    (fun G A hg hm hn => shen_degree (by omega : 2 ≤ d) (by omega : 2*d-2 ≤ q) G A hn hm hg)
    _ hf pos ne (Or.inl (wc.trans_lt small))
  intro G A hg hm ha
  exact BRsGen.out_regular_of_second_ball_cap (by omega) (hg.mono_bound (by omega)) hm
    (BRsGen.boundary_second_cap_in_window d3 window hg hm ha)

/-- Family 2: a clean fifth shell on the full slack-one row, including (12,11). -/
theorem fifth_dip_clean {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (hr : 10 ≤ r) (rq : r + 1 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (coreSize : (puncture D V u 4).card ≤ 4 * r + 2)
    (width : (bfs D V u 5).card + 2 = r) :
    ∃ z ∈ bfs D V u 5, outN D V z ⊆ bfs D V u 6 ∧ r ≤ (bfs D V u 6).card := by
  change (bfs D V u (4+1)).card+2 = r at width
  obtain ⟨z,zn,h,w⟩ := retained_segment (k := 4) (h := 4) (d := 6) (t := 1)
    free hu deg (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
    (by decide) (by omega) (shen_degree (by decide) (by omega))
  change (outN D V z \ bfs D V u 6).card < 1 at h
  change r < (bfs D V u 6).card+1 at w
  have he : outN D V z \ bfs D V u 6 = ∅ := card_eq_zero.mp (by omega)
  exact ⟨z,zn,sdiff_eq_empty_iff_subset.mp he,by omega⟩

/-- Both unit fourth-shell dips share the same degree-five order test. -/
theorem fourth_unit_clean {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (hr : 10 ≤ r) (rq : r ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (coreSize : (puncture D V u 3).card ≤ 3 * r + 1)
    (width : (bfs D V u 4).card + 1 = r) :
    ∃ z ∈ bfs D V u 4, outN D V z ⊆ bfs D V u 5 ∧ r ≤ (bfs D V u 5).card := by
  change (bfs D V u (3+1)).card+1 = r at width
  obtain ⟨z,zn,h,w⟩ := retained_segment_strict (k := 3) (h := 4) (d := 5) (t := 1)
    free hu deg (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
    (by decide) (by omega) (by omega) (by decide) (by omega)
  change (outN D V z \ bfs D V u 5).card < 1 at h
  change r < (bfs D V u 5).card+1 at w
  have he : outN D V z \ bfs D V u 5 = ∅ := card_eq_zero.mp (by omega)
  exact ⟨z,zn,sdiff_eq_empty_iff_subset.mp he,by omega⟩

/-- The sixth-shell zero returns with a two-unit dip on the slack-two row. -/
theorem sixth_dip_clean {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (hr : 11 ≤ r) (rq : r + 2 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (coreSize : (puncture D V u 5).card ≤ 5 * r + 2)
    (width : (bfs D V u 6).card + 2 = r) :
    ∃ z ∈ bfs D V u 6, outN D V z ⊆ bfs D V u 7 ∧ r ≤ (bfs D V u 7).card := by
  change (bfs D V u (5+1)).card+2 = r at width
  obtain ⟨z,zn,h,w⟩ := retained_segment_strict (k := 5) (h := 5) (d := 7) (t := 1)
    free hu deg (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
    (by decide) (by omega) (by omega) (by decide) (by omega)
  change (outN D V z \ bfs D V u 7).card < 1 at h
  change r < (bfs D V u 7).card+1 at w
  have he : outN D V z \ bfs D V u 7 = ∅ := card_eq_zero.mp (by omega)
  exact ⟨z,zn,sdiff_eq_empty_iff_subset.mp he,by omega⟩

#print axioms ballGrowth_iff
#print axioms retained_segment
#print axioms retained_segment_strict
#print axioms fifth_dip_clean
#print axioms fourth_unit_clean
#print axioms sixth_dip_clean
end LeanCH.BR.ExtRetainedSegment
