import checkpoints.shen_extension.DotTwoPassShellTransport_20261117
import LeanCH.BR.BRsubSetBall
import LeanCH.BR.BRNearBoundaryRows

namespace LeanCH.BR.LayerWindowManyTails
open Finset BRq2 BRq3 BRsub

/-- Guaranteed growth in a preceding layer after i reverse steps
from h marked tails in the following layer. -/
def accumulated (r h loss : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accumulated r h loss i + min r (h+i-loss)

private theorem grow {D : CH.Digraph} {V W N A B : Finset ℕ} {q r}
    (free : QFree D W q) (ws : W ⊆ V) (width : W.card ≤ q + 1) (reach : A ⊆ B)
    (back : ∀ {v y}, v ∈ V → D v y = true → y ∈ A → v ∈ B)
    (hit : (W ∩ B).Nonempty) (deg : ∀ v ∈ W, r ≤ (outN D V v).card)
    (keep : ∀ v ∈ W, v ∉ B → outN D V v ⊆ W ∪ N) :
    W ⊆ B ∨ (W ∩ A).card + r ≤ (W ∩ B).card + (N \ A).card := by
  classical
  by_cases full : W ⊆ B
  · exact Or.inl full
  right
  obtain ⟨w,ww,wb⟩ := not_subset.mp full
  obtain ⟨z,zWB⟩ := hit
  have proper := card_lt_card ((ssubset_iff_of_subset (sdiff_subset : W \ B ⊆ W)).mpr
    ⟨z,(mem_inter.mp zWB).1,fun hz => (mem_sdiff.mp hz).2 (mem_inter.mp zWB).2⟩)
  obtain ⟨v,vh,sink⟩ := exists_sink (free.mono_set sdiff_subset)
    (show (W \ B).Nonempty from ⟨w,mem_sdiff.mpr ⟨ww,wb⟩⟩) (by omega)
  obtain ⟨vw,vb⟩ := mem_sdiff.mp vh
  have cover : outN D V v ⊆ ((W ∩ B) \ (W ∩ A)) ∪ (N \ A) := by
    intro y hy
    have edge := (mem_outN.mp hy).2
    have far : y ∉ A := fun close => vb (back (ws vw) edge close)
    rcases mem_union.mp (keep v vw vb hy) with yw | yn
    · have yb : y ∈ B := by
        by_contra no
        exact sink y (mem_sdiff.mpr ⟨yw,no⟩) edge
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨yw,yb⟩,fun h => far (mem_inter.mp h).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨yn,far⟩)
  have count := (deg v vw).trans ((card_le_card cover).trans (card_union_le ..))
  have split := card_sdiff_add_card_eq_card (inter_subset_inter (Subset.rfl : W ⊆ W) reach)
  omega

/-- If the time budget accommodates one short return for every marked tail,
underpayment is impossible. The return from a given tail may end at a
different tail. The cycle in the induced successor relation closes the walk. -/
theorem payment {D : CH.Digraph} {V P W Z F T : Finset ℕ} {q r m loss : ℕ}
    (free : QFree D V q) (hq : 1 ≤ q) (ws : W ⊆ V) (ps : P ⊆ V) (zs : Z ⊆ V)
    (ts : T ⊆ Z) (live : T.Nonempty) (pw : P.card ≤ r) (ww : W.card ≤ q + 1)
    (zw : Z.card ≤ q + 1) (budgetWidth : Z.card ≤ r + loss)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (zk : ∀ v ∈ Z, v ∉ T → outN D V v ⊆ Z ∪ F)
    (pred : ∃ w ∈ W, ∃ t ∈ T, D w t = true)
    (returns : ∀ t ∈ T, ∃ b ∈ P ∪ W, D t b = true)
    (fills : W.card ≤ accumulated r T.card loss m) (clock : (m + 2) * T.card ≤ q) : r ≤ F.card := by
  classical
  by_contra! short
  let R := fun i => ballSet (fun a b => D b a) V T i
  have inc {i j : ℕ} (h : i ≤ j) : R i ⊆ R j := ballSet_mono h
  have step {i v y} (hv : v ∈ V) (edge : D v y = true) (near : y ∈ R i) : v ∈ R (i+1) :=
    outN_subset_ballSet_succ near (mem_outN.mpr ⟨hv,edge⟩)
  have stay (i : ℕ) : T ⊆ R i := subset_ballSet (ts.trans zs)
  obtain ⟨t,ht⟩ := live
  have tLive : T.Nonempty := ⟨t,ht⟩
  have top (i : ℕ) : min Z.card (T.card+i) ≤ (Z ∩ R i).card := by
    induction i with
    | zero =>
      simpa only [Nat.add_zero] using (min_le_right Z.card T.card).trans
        (card_le_card (show T ⊆ Z ∩ R 0 from fun _ hx => mem_inter.mpr ⟨ts hx,stay 0 hx⟩))
    | succ i ih =>
      rcases grow (free.mono_set zs) zs zw (inc (Nat.le_succ i)) (step (i:=i))
        ⟨t,mem_inter.mpr ⟨ts ht,stay _ ht⟩⟩ (fun v h => degree v (zs h))
        (fun v vz far => zk v vz (fun vt => far (stay _ vt))) with all | count
      · have eq : Z ∩ R (i+1) = Z := inter_eq_left.mpr all
        rw [eq]; exact min_le_left ..
      · have high : (Z ∩ R (i+1)).card ≤ Z.card := card_le_card inter_subset_left
        have size : (F \ R i).card ≤ F.card := card_le_card sdiff_subset
        change (Z ∩ R i).card + r ≤ (Z ∩ R (i+1)).card + (F \ R i).card at count
        by_cases saturated : Z.card ≤ T.card+i
        · rw [min_eq_left saturated] at ih
          exact (min_le_left ..).trans (by omega)
        · rw [min_eq_right (by omega)] at ih
          exact (min_le_right ..).trans (by omega)
  obtain ⟨w,hw,a,at',wa⟩ := pred
  have seeded (i : ℕ) : (W ∩ R (i+1)).Nonempty :=
    ⟨w,mem_inter.mpr ⟨hw,inc (by omega : 1 ≤ i+1) (step (i:=0) (ws hw) wa (stay 0 at'))⟩⟩
  have middle (i : ℕ) : min W.card (accumulated r T.card loss i) ≤ (W ∩ R i).card := by
    induction i with
    | zero => simp [accumulated]
    | succ i ih =>
      rcases grow (free.mono_set ws) ws ww (inc (Nat.le_succ i)) (step (i:=i)) (seeded i)
        (fun v h => degree v (ws h)) (fun v vw _ => wk v vw) with all | count
      · rw [inter_eq_left.mpr all]; exact min_le_left ..
      · have high : (W ∩ R (i+1)).card ≤ W.card := card_le_card inter_subset_left
        have split := card_sdiff_add_card_eq_card (show Z ∩ R i ⊆ Z from inter_subset_left)
        have equal : Z \ (Z ∩ R i) = Z \ R i := by ext x; simp
        rw [equal] at split
        have labels := card_pos.mpr tLive
        have bottom := top i
        have monoW : (W ∩ R i).card ≤ (W ∩ R (i+1)).card :=
          card_le_card (inter_subset_inter Subset.rfl (inc (Nat.le_succ _)))
        change (W ∩ R i).card + r ≤ (W ∩ R (i+1)).card + (Z \ R i).card at count
        rw [accumulated]
        by_cases used : W.card ≤ accumulated r T.card loss i
        · rw [min_eq_left used] at ih
          exact (min_le_left ..).trans (ih.trans monoW)
        · rw [min_eq_right (by omega)] at ih
          apply (min_le_right ..).trans
          by_cases fullZ : Z.card ≤ T.card+i
          · rw [min_eq_left fullZ] at bottom
            have cost := min_le_left r (T.card+i-loss)
            omega
          · rw [min_eq_right (by omega)] at bottom
            have cost := min_le_right r (T.card+i-loss)
            omega
  have covered : W ⊆ R m := by
    have card := middle m
    rw [min_eq_left fills] at card
    have eq : W ∩ R m = W := eq_of_subset_of_card_le inter_subset_left card
    exact inter_eq_left.mp eq
  have earlier {p} (hp : p ∈ P) : p ∈ R (m+1) := by
    by_contra no
    have small : outN D V p ⊆ P.erase p := by
      intro x hx
      have px := (mem_outN.mp hx).2
      have old := (mem_union.mp (pk p hp hx)).resolve_right (fun xw => no (step (ps hp) px (covered xw)))
      exact mem_erase.mpr ⟨fun e => loopfree free hq (ps hp) (e ▸ px),old⟩
    have count := (degree p (ps hp)).trans (card_le_card small)
    have erase := card_erase_add_one hp
    omega
  let E : CH.Digraph := fun x y => decide (∃ j, 1 ≤ j ∧ j ≤ m+2 ∧ Walk D V x y j)
  have ef : QFree E T T.card := DotTwoPassShellTransport.qfree_of_bounded_arc_lift free clock
    (fun x _ y _ edge => of_decide_eq_true (p:=∃ j, 1 ≤ j ∧ j ≤ m+2 ∧ Walk D V x y j) edge)
  obtain ⟨v,vt,sink⟩ := exists_sink ef tLive le_rfl
  obtain ⟨b,old,vb⟩ := returns v vt
  have near : b ∈ R (m+1) := (mem_union.mp old).elim earlier (fun h => inc (Nat.le_succ _) (covered h))
  obtain ⟨y,yt,byPath⟩ := mem_ballSet.mp near
  obtain ⟨bv,j,time,path⟩ := mem_ball.mp byPath
  apply sink y yt
  change decide (∃ j, 1 ≤ j ∧ j ≤ m+2 ∧ Walk D V v y j) = true
  exact decide_eq_true ⟨j+1,by omega,by omega,.step bv vb (path.reverse_of_mem (zs (ts yt)))⟩

/-- Two successive sinks of W cannot share any head in T. The second may
use one additional head at the first sink. -/
theorem private_tail_cap {D : CH.Digraph} {V W Z T : Finset ℕ} {r q : ℕ}
    (free : QFree D W q) (small : W.card ≤ q) (two : 2 ≤ W.card) (tz : T ⊆ Z)
    (degree : ∀ v ∈ W, r ≤ (outN D V v).card) (keep : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (uniqueParent : ∀ t ∈ T, ∀ v ∈ W, ∀ w ∈ W, D v t = true → D w t = true → v = w) :
    T.card + 2*r ≤ 2*Z.card + 1 := by
  classical
  obtain ⟨a,aw,first⟩ := exists_sink free (card_pos.mp (by omega)) small
  have era := card_erase_add_one aw
  obtain ⟨b,be,second⟩ := exists_sink (free.mono_set (erase_subset a W))
    (card_pos.mp (show 0 < (W.erase a).card by omega)) (by omega)
  obtain ⟨ba,bw⟩ := mem_erase.mp be
  let Y := Z \ T
  have split {v y} (yz : y ∈ Z) (vy : D v y = true) : y ∈ Y ∪ outN D T v := by
    by_cases t : y ∈ T
    · exact mem_union_right _ (mem_outN.mpr ⟨t,vy⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨yz,t⟩)
  have ca : outN D V a ⊆ Y ∪ outN D T a := fun y hy =>
    split ((mem_union.mp (keep a aw hy)).resolve_left (fun yw => first y yw (mem_outN.mp hy).2)) (mem_outN.mp hy).2
  have cb : outN D V b ⊆ insert a (Y ∪ outN D T b) := by
    intro y hy
    rcases mem_union.mp (keep b bw hy) with yw | yz
    · by_cases ya : y = a
      · exact mem_insert.mpr (Or.inl ya)
      · exact (second y (mem_erase.mpr ⟨ya,yw⟩) (mem_outN.mp hy).2).elim
    · exact mem_insert_of_mem (split yz (mem_outN.mp hy).2)
  have dis : Disjoint (outN D T a) (outN D T b) := disjoint_left.mpr (fun y ay by' =>
    ba (uniqueParent y (mem_outN.mp ay).1 b bw a aw (mem_outN.mp by').2 (mem_outN.mp ay).2))
  have combined := card_le_card (show outN D T a ∪ outN D T b ⊆ T from union_subset outN_subset outN_subset)
  rw [card_union_of_disjoint dis] at combined
  have nA := (degree a aw).trans ((card_le_card ca).trans (card_union_le ..))
  have nB := (degree b bw).trans ((card_le_card cb).trans (card_insert_le ..))
  have nUnion := card_union_le Y (outN D T b)
  have yz : Y.card + T.card = Z.card := card_sdiff_add_card_eq_card tz
  omega

/-- Uniform arithmetic for one, two or three tails at all degrees at least 24. -/
theorem three_tail_clock {r h : ℕ} (large : 24 ≤ r) (pos : 1 ≤ h) (small : h ≤ 3) :
    ∃ m, r+1 ≤ accumulated r h 1 m ∧ (m+2)*h ≤ r := by
  let b := 9-h
  have casesH : h = 1 ∨ h = 2 ∨ h = 3 := by omega
  have base : 27 ≤ accumulated r h 1 b := by
    rcases casesH with rfl | rfl | rfl <;> norm_num [b,accumulated] <;> omega
  have extend (k : ℕ) : 27 + k*h ≤ accumulated r h 1 (b+k) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_succ, accumulated]
      have cost : h ≤ min r (h+(b+k)-1) := le_min (by omega) (by dsimp [b]; omega)
      omega
  let k := (r-24)/h
  refine ⟨b+k,?_,?_⟩
  · apply le_trans _ (extend k)
    rcases casesH with rfl | rfl | rfl <;> dsimp [k] <;> omega
  · rcases casesH with rfl | rfl | rfl <;> dsimp [b,k] <;> omega

/-- For a preceding layer of width at most r+1 and an equally narrow top,
private incoming heads for the returning top vertices are enough for full
payment. There is no assumption on the number of such vertices. -/
theorem private_payment {D : CH.Digraph} {V P W Z F T : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (large : 24 ≤ r) (rq : r ≤ q) (ws : W ⊆ V) (ps : P ⊆ V) (zs : Z ⊆ V)
    (ts : T ⊆ Z) (zLive : Z.Nonempty) (pw : P.card ≤ r) (two : 2 ≤ W.card)
    (ww : W.card ≤ q) (wsWidth : W.card ≤ r + 1) (zw : Z.card ≤ q) (zsWidth : Z.card ≤ r + 1)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (zk : ∀ v ∈ Z, v ∉ T → outN D V v ⊆ Z ∪ F)
    (pred : ∀ t ∈ T, ∃ w ∈ W, D w t = true)
    (returns : ∀ t ∈ T, ∃ b ∈ P ∪ W, D t b = true)
    (uniqueParent : ∀ t ∈ T, ∀ v ∈ W, ∀ w ∈ W, D v t = true → D w t = true → v = w) :
    r ≤ F.card := by
  classical
  by_cases live : T.Nonempty
  · have bound := private_tail_cap (free.mono_set ws) ww two ts (fun v h => degree v (ws h)) wk uniqueParent
    obtain ⟨m,fits,clock⟩ := three_tail_clock large (card_pos.mpr live) (by omega : T.card ≤ 3)
    obtain ⟨t,ht⟩ := live
    obtain ⟨w,hw,wt⟩ := pred t ht
    exact payment free (by omega) ws ps zs ts ⟨t,ht⟩ pw (by omega) (by omega) zsWidth degree pk wk zk
      ⟨w,hw,t,ht,wt⟩ returns (wsWidth.trans fits) (clock.trans rq)
  · obtain ⟨z,hz,sink⟩ := exists_sink (free.mono_set zs) zLive zw
    have only : outN D V z ⊆ F := fun y hy => (mem_union.mp (zk z hz (fun zt => live ⟨z,zt⟩) hy)).resolve_left
      (fun yz => sink y yz (mem_outN.mp hy).2)
    exact (degree z (zs hz)).trans (card_le_card only)

/-- The depth-three form of the R10 private-predecessor observation. From
the back head p, a sink of P exposes r reachable labels of W; at most one
label of W can therefore point back to a vertex with an arc into P. -/
theorem deep_private {D : CH.Digraph} {V P W : Finset ℕ} {q r z p : ℕ}
    (free : QFree D V q) (slack : r + 2 ≤ q) (ps : P ⊆ V)
    (pw : P.card ≤ r) (ww : W.card ≤ r + 1) (degree : ∀ v ∈ P, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (zv : z ∈ V) (pp : p ∈ P) (zp : D z p = true)
    {a b} (aw : a ∈ W) (bw : b ∈ W) (az : D a z = true) (bz : D b z = true) : a = b := by
  classical
  obtain ⟨s,sp,sink,m,room,path⟩ := reach_sink_of_card (free.mono_set ps) (by omega) pp
  have inW : outN D V s ⊆ W := fun y hy =>
    (mem_union.mp (pk s sp hy)).resolve_left (fun yp => sink y yp (mem_outN.mp hy).2)
  have avoid (x) (xz : D x z = true) : x ∉ outN D V s := by
    intro sx
    have walk := (((path.mono ps).snoc (mem_outN.mp sx).1 (mem_outN.mp sx).2).snoc zv xz).snoc (ps pp) zp
    exact free p (m+3) (by omega) (by omega) walk
  have small : (W \ outN D V s).card ≤ 1 := by
    have split := card_sdiff_add_card_eq_card inW
    have deg := degree s sp
    omega
  exact card_le_one.mp small a (mem_sdiff.mpr ⟨aw,avoid a az⟩) b (mem_sdiff.mpr ⟨bw,avoid b bz⟩)

/-- Full payment on the deep-return side of a unit-wide preceding layer.
Every returning top row may have many back heads. One head in P suffices. -/
theorem deep_payment {D : CH.Digraph} {V P W Z F T : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (large : 24 ≤ r) (slack : r + 2 ≤ q) (ws : W ⊆ V) (ps : P ⊆ V) (zs : Z ⊆ V)
    (ts : T ⊆ Z) (zLive : Z.Nonempty) (pw : P.card ≤ r) (two : 2 ≤ W.card)
    (ww : W.card ≤ r + 1) (zw : Z.card ≤ r + 1) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (zk : ∀ v ∈ Z, v ∉ T → outN D V v ⊆ Z ∪ F)
    (pred : ∀ t ∈ T, ∃ w ∈ W, D w t = true)
    (deep : ∀ t ∈ T, ∃ p ∈ P, D t p = true) : r ≤ F.card := by
  apply private_payment free large (by omega) ws ps zs ts zLive pw two (by omega) ww (by omega)
    zw degree pk wk zk pred
  · intro t ht
    obtain ⟨p,pp,tp⟩ := deep t ht
    exact ⟨p,mem_union_left _ pp,tp⟩
  · intro t ht a aw b bw az bz
    obtain ⟨p,pp,tp⟩ := deep t ht
    exact deep_private free slack ps pw ww (fun v h => degree v (ps h)) pk (zs (ts ht)) pp tp aw bw az bz

end LeanCH.BR.LayerWindowManyTails

#print axioms LeanCH.BR.LayerWindowManyTails.payment
#print axioms LeanCH.BR.LayerWindowManyTails.private_tail_cap
#print axioms LeanCH.BR.LayerWindowManyTails.three_tail_clock
#print axioms LeanCH.BR.LayerWindowManyTails.private_payment
#print axioms LeanCH.BR.LayerWindowManyTails.deep_private
#print axioms LeanCH.BR.LayerWindowManyTails.deep_payment
