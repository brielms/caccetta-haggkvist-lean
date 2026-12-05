import checkpoints.laws_external_20261130.results.ext_retained_segment

namespace LeanCH.BR.ExtInboxAcyclicDiscount
open Finset BRq2 BRq3 ExtMarkedPuncture ExtRowInduction
open ExtTightDipAndWindow (bfs bfs_disj bfs_sub)

/-- Acyclicity of the terminal shell permits retention at any shell size.
The earlier rows keep d heads. Only the h retained terminal rows can owe d−t. -/
theorem retained_order {D : CH.Digraph} {V : Finset ℕ} {u q r k h d t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q)
    (acyclic : QFree D (bfs D V u (k + 1)) (bfs D V u (k + 1)).card)
    (hd : 1 ≤ d) (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (tpos : 1 ≤ t)
    (short : (bfs D V u (k + 2)).card + t ≤ r) (ch : CHdegAt q d) :
    q*d < (puncture D V u k).card+h+h*(d-t) := by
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
  change QFree D N N.card at acyclic
  obtain ⟨S,sn,sc,last⟩ := ExtRetainedSegment.last_segment acyclic le_rfl h hsize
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
    change T.card+t ≤ r at short
    omega
  have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with a | a
    · exact hd.trans (core v a)
    · exact tpos.trans (tbound v a)
  have snon : S.Nonempty := card_pos.mp (by omega)
  have lb := BRsGen.deficiency_bound_of_size (fun G A hg hm hn => ch G A hn hm hg)
    (free.mono_set wv) pos (snon.mono subset_union_right)
  have zero : ∑ v ∈ U, (d-(outN D (U ∪ S) v).card)=0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (core v hv))
  have overcost : ∑ v ∈ S, (d-(outN D (U ∪ S) v).card) ≤ S.card*(d-t) := by
    calc
      _ ≤ ∑ _v ∈ S, (d-t) := sum_le_sum (fun v hv => Nat.sub_le_sub_left (tbound v hv) d)
      _ = _ := sum_const_nat (fun _ _ => rfl)
  rw [card_union_of_disjoint ds,sum_union ds,zero,zero_add,sc] at lb
  rw [sc] at overcost
  change q*d < U.card+h+h*(d-t)
  omega


/-- At depth three, a d-unit dip after an acyclic shell of width r+e
forces e to exceed q*d−r−d, for every available smaller-degree CH bound. -/
theorem second_shell {D : CH.Digraph} {V : Finset ℕ} {u q r d e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (q3 : 3 ≤ q) (d1 : 1 ≤ d) (dr : d ≤ r)
    (first : (puncture D V u 1).card = r) (second : (bfs D V u 2).card = r + e)
    (acyclic : QFree D (bfs D V u 2) (bfs D V u 2).card)
    (short : (bfs D V u 3).card + d ≤ r) (ch : CHdegAt q d) :
    q*d < r+e+d := by
  have pay := retained_order (k := 1) (h := e+d) free hu deg q3 acyclic d1
    (by omega) (by rw [second]; omega) (by rw [second]; omega) d1 short ch
  simpa [first,Nat.add_assoc] using pay

/-- info: 'LeanCH.BR.ExtInboxAcyclicDiscount.retained_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms retained_order
/-- info: 'LeanCH.BR.ExtInboxAcyclicDiscount.second_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms second_shell
end LeanCH.BR.ExtInboxAcyclicDiscount
