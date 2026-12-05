import checkpoints.laws_external_20261130.results.ext_l1_terminal_tail_price
import checkpoints.laws_external_20261130.results.ext_marked_puncture

namespace LeanCH.BR.ExtL1TailForest
open Finset BRq2 BRq3 ClaudeLawS6 ExtMarkedPuncture ExtTightDipAndWindow

/-- When every vertex reaches a returning row, exactly s vertices can be kept
with one retained head each. The ambient set may itself contain cycles. -/
theorem select_returning {D : CH.Digraph} {T U : Finset ℕ}
    (exits : ∀ x ∈ T, ∃ z, ∃ n, Walk D T x z n ∧ ∃ y ∈ U, D z y = true) :
    ∀ s, s ≤ T.card → ∃ S ⊆ T, S.card=s ∧ ∀ x ∈ S, ∃ y ∈ U ∪ S, D x y=true := by
  classical
  intro s
  induction s with
  | zero => exact fun _ => ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ s ih =>
    intro fit
    obtain ⟨S,st,sc,good⟩ := ih (by omega)
    have unused : ¬T ⊆ S := fun h => by have := card_le_card h; omega
    obtain ⟨w,wt,ws⟩ := not_subset.mp unused
    obtain ⟨z,n,go,y,yu,zy⟩ := exits w wt
    have step : ∃ x ∈ T, x ∉ S ∧ ∃ y ∈ U ∪ S, D x y=true := by
      by_contra! no
      have stays {a b l : ℕ} (p : Walk D T a b l) (atT : a ∈ T) (as : a ∉ S) : b ∈ T ∧ b ∉ S := by
        induction p with
        | refl a => exact ⟨atT,as⟩
        | @step a z b l zt az _ rec =>
          exact rec zt (fun zs => no a atT as z (mem_union_right _ zs) az)
      obtain ⟨zt,zs⟩ := stays go wt ws
      exact no z zt zs y (mem_union_left _ yu) zy
    obtain ⟨x,xt,xs,y,ym,xy⟩ := step
    refine ⟨insert x S,insert_subset xt st,by rw [card_insert_of_notMem xs,sc],?_⟩
    intro a am
    rcases mem_insert.mp am with eq | old
    · subst a
      exact ⟨y,union_subset_union_right (subset_insert _ _) ym,xy⟩
    obtain ⟨b,bm,ab⟩ := good a old
    exact ⟨b,union_subset_union_right (subset_insert _ _) bm,ab⟩

/-- A deficit count for a boundary with an arbitrary proper return relation. -/
theorem returning_order {D : CH.Digraph} {V U N T : Finset ℕ} {q r s d : ℕ}
    (free : QFree D V q) (uv : U ⊆ V) (nv : N ⊆ V) (tn : T ⊆ N) (apart : Disjoint U N)
    (old : ∀ x ∈ U, r ≤ (outN D V x).card ∧ outN D V x ⊆ U ∪ N)
    (exits : ∀ x ∈ T, ∃ z, ∃ n, Walk D T x z n ∧ ∃ y ∈ U, D z y = true)
    (d1 : 1 ≤ d) (s1 : 1 ≤ s) (tails : s ≤ T.card)
    (fit : N.card + d ≤ r + s) (ch : ExtRowInduction.CHdegAt q d) : q*d+1 ≤ U.card+s*d := by
  classical
  obtain ⟨S,st,sc,good⟩ := select_returning exits s tails
  have sn := st.trans tn
  let Z := U ∪ S
  have zv : Z ⊆ V := union_subset uv (sn.trans nv)
  have dis : Disjoint U S := apart.mono_right sn
  have high (x : ℕ) (xu : x ∈ U) : d ≤ (outN D Z x).card := by
    have split : outN D V x ⊆ outN D Z x ∪ (N \ S) := by
      intro y yo
      rcases mem_union.mp ((old x xu).2 yo) with yu | yn
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left S yu,(mem_outN.mp yo).2⟩)
      by_cases ys : y ∈ S
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right U ys,(mem_outN.mp yo).2⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨yn,ys⟩)
    have pay := (old x xu).1.trans ((card_le_card split).trans (card_union_le _ _))
    have cut := card_sdiff_add_card_eq_card sn
    omega
  have low (x : ℕ) (xs : x ∈ S) : 1 ≤ (outN D Z x).card := by
    obtain ⟨y,ym,edge⟩ := good x xs
    exact card_pos.mpr ⟨y,mem_outN.mpr ⟨ym,edge⟩⟩
  have pos (x : ℕ) (xz : x ∈ Z) : 1 ≤ (outN D Z x).card :=
    (mem_union.mp xz).elim (fun xu => d1.trans (high x xu)) (low x)
  have ne := (card_pos.mp (by omega : 0<S.card)).mono (show S ⊆ Z from subset_union_right)
  have lower := BRsGen.deficiency_bound_of_size (d := d) (n := q*d+1)
    (fun F A hf hm hn => ch F A hn hm hf) (free.mono_set zv) pos ne
  have zero : ∑ x ∈ U, (d-(outN D Z x).card)=0 :=
    sum_eq_zero (fun x xu => Nat.sub_eq_zero_of_le (high x xu))
  have sum : ∑ x ∈ S, (d-(outN D Z x).card) ≤ s*(d-1) := by
    calc
      _ ≤ ∑ _x ∈ S, (d-1) := sum_le_sum (fun x xs => Nat.sub_le_sub_left (low x xs) _)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),sc]
  change q*d+1 ≤ (U ∪ S).card+∑ x ∈ U ∪ S, (d-(outN D Z x).card) at lower
  rw [card_union_of_disjoint dis,sum_union dis,zero,zero_add,sc] at lower
  have balance : s+s*(d-1)=s*d := by
    rw [Nat.add_comm, ←Nat.mul_succ, show (d-1).succ=d by omega]
  omega

/-- Widths and signs throughout the history are arbitrary. This applies also to
a cyclic or wide current shell and permits uniform optimization in d and s. -/
theorem bfs_tail_order {D : CH.Digraph} {V : Finset ℕ} {u q r k s d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (clock : k + 2 ≤ q) (d1 : 1 ≤ d) (s1 : 1 ≤ s)
    (tails : s ≤ (Tl D V (bfs D V u) (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + s) (ch : ExtRowInduction.CHdegAt q d) :
    q*d+1 ≤ (puncture D V u k).card+s*d := by
  classical
  let U := puncture D V u k
  let N := bfs D V u (k+1)
  let T := Tl D V (bfs D V u) (k+1)
  have uv : U ⊆ V := by
    intro x xu
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp xu
    exact bfs_sub hu i xi
  have dis : Disjoint U N := by
    apply disjoint_left.mpr
    intro x xu xn
    obtain ⟨i,im,xi⟩ := mem_biUnion.mp xu
    exact disjoint_left.mp (bfs_disj i (k+1) (by have := (mem_Icc.mp im).2; omega)) xi xn
  apply returning_order (T := T) free uv (bfs_sub hu _) Tl_sub dis ?_ ?_ d1 s1 tails fit ch
  · intro x xu
    refine ⟨degree x (uv xu),?_⟩
    intro y yo
    simpa [U,N,puncture_succ] using puncture_step free hu (by omega : k+1 ≤ q) xu yo
  intro x xt
  obtain ⟨_,z,zn,n,go,raw⟩ := mem_Tl.mp xt
  obtain ⟨y,yo,off⟩ := not_subset.mp raw
  have zp : z ∈ puncture D V u (k+1) := by rw [puncture_succ]; exact mem_union_right _ zn
  have yp := puncture_step free hu clock zp yo
  rw [puncture_succ,puncture_succ] at yp
  have yu : y ∈ U := by
    rcases mem_union.mp yp with old | next
    · exact (mem_union.mp old).resolve_right (fun yn => off (mem_union_left _ yn))
    exact (off (mem_union_right _ next)).elim
  exact ⟨z,n,walk_Tl go zn raw,y,yu,(mem_outN.mp yo).2⟩

/-- A returned vertex bound for the early layers of a signed history, given
only the preceding order and current width. It is independent of where the
individual return edges land. -/
theorem early_tail_cap {D : CH.Digraph} {V : Finset ℕ} {u q r k X e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (k1 : 1 ≤ k) (clock : k + 2 ≤ q) (rq : r ≤ q)
    (prior : (puncture D V u k).card ≤ k * r + X) (width : (bfs D V u (k + 1)).card ≤ r + e)
    (budget : (k + 1) * (k + 1) + (k + 1) * e + X ≤ r) :
    (Tl D V (bfs D V u) (k+1)).card ≤ e+k := by
  have linear : 2*(k+1) ≤ r := by nlinarith
  have sq : 2*(k+1)-5 ≤ q := by omega
  by_contra! big
  have paid := bfs_tail_order (k := k) (s := e+(k+1)) free hu degree clock (d := k+1) (by omega)
    (by omega) (by omega) (by omega) (ExtCapstoneDegree.capstone_degree (by omega) (by omega) sq)
  have limit := Nat.mul_le_mul_right (k+1) rq
  nlinarith

/-- A linear-depth version. Width and cumulative order may have different
surplus caps. -/
theorem quarter_tail_cap {D : CH.Digraph} {V : Finset ℕ} {u q r k X e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (prior : (puncture D V u k).card ≤ k * r + X)
    (width : (bfs D V u (k + 1)).card ≤ r + e) (credit : X ≤ r) (budget : 4 * (k + 1) + 2 * e ≤ r) :
    (Tl D V (bfs D V u) (k+1)).card+1 ≤ e+2*(k+1) := by
  by_contra! big
  have paid := bfs_tail_order (k := k) (s := e+2*(k+1)) free hu degree (by omega)
    (d := 2*(k+1)) (by omega) (by omega) (by omega) (by omega)
    (ExtCapstoneDegree.capstone_degree (by omega) (by omega) (by omega))
  have upper := Nat.mul_le_mul_right (k+1) budget
  have limit := Nat.mul_le_mul_right (2*(k+1)) rq
  nlinarith

#print axioms early_tail_cap
#print axioms quarter_tail_cap
#print axioms select_returning
#print axioms returning_order
#print axioms bfs_tail_order
end LeanCH.BR.ExtL1TailForest
