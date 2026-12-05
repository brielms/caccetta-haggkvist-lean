import checkpoints.laws_external_20261130.results.ext_capstone_degree
import checkpoints.laws_external_20261130.results.ext_marked_puncture

namespace LeanCH.BR.ExtTailCompletion
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction

/-- Retain S in the top shell, with a surviving head for each retained vertex.
H is the earlier prefix and B is the penultimate shell. Only B and S can
incur a deficiency when completing to degree d. -/
theorem tail_quota_charge {D : CH.Digraph} {H B S : Finset ℕ} {q d t : ℕ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hs : S.Nonempty) (hb : Disjoint H B) (st : Disjoint (H ∪ B) S)
    (free : QFree D ((H ∪ B) ∪ S) q) (ch : CHdegAt q d)
    (high : ∀ v ∈ H, d ≤ (outN D ((H ∪ B) ∪ S) v).card)
    (middle : ∀ v ∈ B, t ≤ (outN D ((H ∪ B) ∪ S) v).card)
    (tail : ∀ z ∈ S, (outN D ((H ∪ B) ∪ S) z).Nonempty) :
    q*d < H.card + B.card*(1+(d-t)) + S.card*d := by
  classical
  let W := (H ∪ B) ∪ S
  have pos : ∀ v ∈ W, 1 ≤ (outN D W v).card := by
    intro v hv
    rcases mem_union.mp hv with h | s
    · rcases mem_union.mp h with h | b
      · exact hd.trans (high _ h)
      · exact ht.trans (middle _ b)
    · exact card_pos.mpr (tail _ s)
  have lb := BRsGen.deficiency_bound_of_size (d := d)
    (fun G A hg hm hn => ch G A hn hm hg) free pos (hs.mono subset_union_right)
  let cost := fun v => d - (outN D W v).card
  have lo : ∑ v ∈ H, cost v = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (high _ hv))
  have mid : ∑ v ∈ B, cost v ≤ B.card*(d-t) := by
    calc
      _ ≤ ∑ _v ∈ B, (d-t) := sum_le_sum (fun v hv => Nat.sub_le_sub_left (middle _ hv) d)
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have last : ∑ z ∈ S, cost z ≤ S.card*(d-1) := by
    calc
      _ ≤ ∑ _z ∈ S, (d-1) := sum_le_sum (fun z hz => Nat.sub_le_sub_left (card_pos.mpr (tail _ hz)) d)
      _ = _ := sum_const_nat (fun _ _ => rfl)
  change q*d < ((H ∪ B) ∪ S).card + ∑ v ∈ (H ∪ B) ∪ S, cost v at lb
  rw [card_union_of_disjoint st,card_union_of_disjoint hb,sum_union st,sum_union hb,lo] at lb
  have sd : S.card*d = S.card*(d-1)+S.card := by
    conv_lhs => rw [show d=(d-1)+1 by omega, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_add,Nat.mul_one,sd]
  omega

theorem tail_completion_charge {D : CH.Digraph} {H B S : Finset ℕ} {q d : ℕ}
    (hd : 1 ≤ d) (hs : S.Nonempty) (hb : Disjoint H B) (st : Disjoint (H ∪ B) S)
    (free : QFree D ((H ∪ B) ∪ S) q) (ch : CHdegAt q d)
    (high : ∀ v ∈ H, d ≤ (outN D ((H ∪ B) ∪ S) v).card)
    (middle : ∀ v ∈ B, S.card ≤ (outN D ((H ∪ B) ∪ S) v).card)
    (tail : ∀ z ∈ S, (outN D ((H ∪ B) ∪ S) z).Nonempty) :
    q*d < H.card + B.card*(1+(d-S.card)) + S.card*d :=
  tail_quota_charge hd (card_pos.mpr hs) hs hb st free ch high middle tail

/-- Actual BFS shells supply all the quotas above. Here k+2 is the top depth. -/
theorem bfs_tail_quota {D : CH.Digraph} {V S : Finset ℕ} {u q r d k t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 2 ≤ q) (hd : 1 ≤ d) (dr : d ≤ r)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (ch : CHdegAt q d)
    (ht : 1 ≤ t) (fit : t + (bfs D V u (k + 2)).card ≤ r + S.card)
    (hs : S.Nonempty) (sub : S ⊆ bfs D V u (k + 2))
    (tail : ∀ z ∈ S, ∃ x ∈ puncture D V u (k + 1) ∪ S, D z x = true) :
    q*d < (puncture D V u k).card + (bfs D V u (k+1)).card*(1+(d-t)) + S.card*d := by
  classical
  let H := puncture D V u k
  let B := bfs D V u (k+1)
  let T := bfs D V u (k+2)
  let W := (H ∪ B) ∪ S
  have hp : H ∪ B = puncture D V u (k+1) := puncture_succ.symm
  have pv {i : ℕ} : puncture D V u i ⊆ V := by
    intro x hx
    obtain ⟨j,_,xj⟩ := mem_biUnion.mp hx
    exact bfs_sub hu j xj
  have split {i : ℕ} : Disjoint (puncture D V u i) (bfs D V u (i+1)) := by
    apply disjoint_left.mpr
    intro x hx xn
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    have := (mem_Icc.mp hj).2
    exact disjoint_left.mp (bfs_disj j (i+1) (by omega)) xj xn
  have st : Disjoint (H ∪ B) S := by rw [hp]; exact split.mono_right sub
  have wv : W ⊆ V := union_subset (hp.symm ▸ pv) (sub.trans (bfs_sub hu _))
  apply tail_quota_charge hd ht hs split st (free.mono_set wv) ch
  · intro v hv
    refine (dr.trans (deg v (pv hv))).trans (card_le_card ?_)
    intro x hx
    exact mem_outN.mpr ⟨mem_union_left _ (hp.symm ▸ puncture_step free hu (by omega) hv hx),
      (mem_outN.mp hx).2⟩
  · intro v hv
    change t ≤ (outN D W v).card
    have vp : v ∈ puncture D V u (k+1) := hp ▸ mem_union_right _ hv
    have saved : outN D V v \ (T \ S) ⊆ outN D W v := by
      intro x hx
      obtain ⟨xo,keep⟩ := mem_sdiff.mp hx
      have whereX := puncture_step free hu kq vp xo
      rw [puncture_succ,← hp] at whereX
      refine mem_outN.mpr ⟨?_,(mem_outN.mp xo).2⟩
      rcases mem_union.mp whereX with inner | xt
      · exact mem_union_left _ inner
      · exact mem_union_right _ (by by_contra miss; exact keep (mem_sdiff.mpr ⟨xt,miss⟩))
    have cap := card_le_card saved
    have cut := card_le_card_sdiff_add_card (s := outN D V v) (t := T \ S)
    have sz := card_sdiff_add_card_eq_card sub
    have dv := deg v (pv vp)
    change t + T.card ≤ r + S.card at fit
    change (T \ S).card + S.card = T.card at sz
    omega
  · intro z hz
    obtain ⟨x,hx,zx⟩ := tail z hz
    rw [← hp] at hx
    exact ⟨x,mem_outN.mpr ⟨hx,zx⟩⟩

theorem bfs_tail_charge {D : CH.Digraph} {V S : Finset ℕ} {u q r d k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 2 ≤ q) (hd : 1 ≤ d) (dr : d ≤ r)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (ch : CHdegAt q d)
    (top : (bfs D V u (k + 2)).card ≤ r) (hs : S.Nonempty) (sub : S ⊆ bfs D V u (k + 2))
    (tail : ∀ z ∈ S, ∃ x ∈ puncture D V u (k + 1) ∪ S, D z x = true) :
    q*d < (puncture D V u k).card + (bfs D V u (k+1)).card*(1+(d-S.card)) + S.card*d :=
  bfs_tail_quota free hu kq hd dr deg ch (card_pos.mpr hs) (by omega) hs sub tail

/-- Shape-only instance under the known smaller-degree CH window. -/
theorem no_single_tail_of_order {D : CH.Digraph} {V : Finset ℕ} {u q r d k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 2 ≤ q) (hd : 2 ≤ d)
    (dr : d < r) (dq : d ≤ q) (window : 2 * d - 5 ≤ q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (top : (bfs D V u (k + 2)).card ≤ r)
    (order : (puncture D V u k).card + ((bfs D V u (k + 1)).card + 1) * d ≤ q * d) :
    ∀ z ∈ bfs D V u (k+2), ∀ x ∈ puncture D V u (k+1), D z x ≠ true := by
  intro z hz x hx arc
  have bound := bfs_tail_charge (S := {z}) free hu kq (by omega) dr.le deg
    (ExtCapstoneDegree.capstone_degree hd dq window) top (singleton_nonempty _)
    (singleton_subset_iff.mpr hz) (by
      intro w hw
      rw [mem_singleton.mp hw]
      exact ⟨x,mem_union_left _ hx,arc⟩)
  rw [card_singleton,one_mul,show 1+(d-1)=d by omega] at bound
  rw [Nat.add_mul,one_mul] at order
  omega

#print axioms tail_completion_charge
#print axioms bfs_tail_charge
#print axioms no_single_tail_of_order
end LeanCH.BR.ExtTailCompletion
