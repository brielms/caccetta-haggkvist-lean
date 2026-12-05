import checkpoints.shen_extension.LayerNativePrefix
import checkpoints.shen_extension.LayerQuotaPrefix
import checkpoints.shen_extension.LayerTwoSourcePayment
import LeanCH.BR.BRAcyclicClosedSubset

namespace LeanCH.BR.LayerClosedTop
open Finset BRq2 BRq3 LayerWindowPayment

/-- Underpayment leaves degree d on the earlier prefix together with a
prescribed closed part of the top. Every earlier row loses at most r-d
heads. A retained top row can also lose heads in the following shell and among
the top labels beyond the cutoff. -/
theorem cut_at {D : CH.Digraph} {V B Z F : Finset ℕ} {q r d : ℕ}
    (free : QFree D Z q) (bv : B ⊆ V) (zv : Z ⊆ V)
    (unpaid : d + F.card + (Z.card - q) ≤ r)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (early : ∀ x ∈ B, outN D V x ⊆ B ∪ Z)
    (top : ∀ x ∈ Z, outN D V x ⊆ (B ∪ Z) ∪ F) :
    ∃ C ⊆ Z, C.card = Z.card-(r-d) ∧ ∀ x ∈ B ∪ C, d ≤ (outN D (B ∪ C) x).card := by
  classical
  obtain ⟨Q,qz,cq⟩ := exists_subset_card_eq (min_le_left Z.card q)
  obtain ⟨C,cQ,size,closed⟩ := exists_closed_subset_of_card (free.mono_set qz)
    (by omega) (show Z.card-(r-d) ≤ Q.card by omega)
  have cz := cQ.trans qz
  have rem := card_sdiff_add_card_eq_card qz
  let H := B ∪ C
  have lost := card_sdiff_add_card_eq_card cz
  refine ⟨C,cz,size,?_⟩
  intro x xh
  change d ≤ (outN D H x).card
  rcases mem_union.mp xh with xb | xc
  · have inc : outN D V x ⊆ outN D H x ∪ (Z \ C) := by
      intro y yh
      have edge := (mem_outN.mp yh).2
      rcases mem_union.mp (early x xb yh) with yb | yz
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ yb,edge⟩)
      by_cases yc : y ∈ C
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ yc,edge⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨yz,yc⟩)
    have bound := (degree x (bv xb)).trans ((card_le_card inc).trans (card_union_le ..))
    omega
  · have inc : outN D V x ⊆ outN D H x ∪ (F ∪ (Z \ Q)) := by
      intro y yh
      rcases mem_union.mp (top x (cz xc) yh) with old | yf
      · have edge := (mem_outN.mp yh).2
        rcases mem_union.mp old with yb | yz
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ yb,edge⟩)
        by_cases yq : y ∈ Q
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ (closed x xc y yq edge),edge⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨yz,yq⟩))
      · exact mem_union_right _ (mem_union_left _ yf)
    have outside := card_union_le F (Z \ Q)
    have bound := (degree x (zv (cz xc))).trans ((card_le_card inc).trans (card_union_le ..))
    omega

/-- Use the cutoff inherited from the full graph. -/
theorem cut {D : CH.Digraph} {V B Z F : Finset ℕ} {q r d : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (zv : Z ⊆ V)
    (unpaid : d + F.card + (Z.card - q) ≤ r)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (early : ∀ x ∈ B, outN D V x ⊆ B ∪ Z)
    (top : ∀ x ∈ Z, outN D V x ⊆ (B ∪ Z) ∪ F) :
    ∃ C ⊆ Z, C.card = Z.card-(r-d) ∧ ∀ x ∈ B ∪ C, d ≤ (outN D (B ∪ C) x).card := by
  exact cut_at (free.mono_set zv) bv zv unpaid degree early top

/-- The resulting host is nonempty whenever the earlier prefix is. -/
theorem retained {D : CH.Digraph} {V B Z F : Finset ℕ} {q r d : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (zv : Z ⊆ V) (live : B.Nonempty)
    (unpaid : d + F.card + (Z.card - q) ≤ r)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (early : ∀ x ∈ B, outN D V x ⊆ B ∪ Z)
    (top : ∀ x ∈ Z, outN D V x ⊆ (B ∪ Z) ∪ F) :
    ∃ H ⊆ B ∪ Z, H.Nonempty ∧ H.card ≤ B.card + (Z.card-(r-d)) ∧
      ∀ x ∈ H, d ≤ (outN D H x).card := by
  obtain ⟨C,cz,size,high⟩ := cut (d:=d) free bv zv unpaid degree early top
  exact ⟨B ∪ C,union_subset_union Subset.rfl cz,live.mono subset_union_left,
    (card_union_le ..).trans (by omega),high⟩

/-- The proper-host induction gives payment at any retained quota. -/
theorem payment {D : CH.Digraph} {V B Z F : Finset ℕ} {q r d : ℕ}
    (core : Core q V.card) (free : QFree D V q) (bv : B ⊆ V) (zv : Z ⊆ V)
    (proper : (B ∪ Z).card < V.card) (live : B.Nonempty)
    (room : B.card + (Z.card - (r - d)) ≤ q * d)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (early : ∀ x ∈ B, outN D V x ⊆ B ∪ Z)
    (top : ∀ x ∈ Z, outN D V x ⊆ (B ∪ Z) ∪ F) : r < F.card+d+(Z.card-q) := by
  by_contra! unpaid
  obtain ⟨H,hs,hn,size,high⟩ := retained (d:=d) (F:=F) free bv zv live (by omega) degree early top
  obtain ⟨x,hx,low⟩ := core ((card_le_card hs).trans_lt proper)
    (free.mono_set (hs.trans (union_subset bv zv))) hn (size.trans room)
  exact low.not_ge (high x hx)

/-- At quotas two through five the public low-degree theorems suffice even
on an arbitrary graph without minimality. -/
theorem fixed {D : CH.Digraph} {V B Z F : Finset ℕ} {q r d : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (zv : Z ⊆ V) (live : B.Nonempty)
    (q5 : 5 ≤ q) (lo : 2 ≤ d) (hi : d < 6)
    (room : B.card + (Z.card - (r - d)) ≤ q * d)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (early : ∀ x ∈ B, outN D V x ⊆ B ∪ Z)
    (top : ∀ x ∈ Z, outN D V x ⊆ (B ∪ Z) ∪ F) : r < F.card+d+(Z.card-q) := by
  by_contra! unpaid
  obtain ⟨H,hs,hn,size,high⟩ := retained (d:=d) (F:=F) free bv zv live (by omega) degree early top
  have lower := BRq6.lower_order q5 lo hi (free.mono_set (hs.trans (union_subset bv zv))) high hn
  omega

/-- Apply the size test on the actual positive BFS prefix. The top can
have any width. Its excess above q appears in the permitted deficit. -/
theorem on_ball {D : CH.Digraph} {V : Finset ℕ} {q r d k u : ℕ}
    (core : Core q V.card) (free : QFree D V q) (root : u ∈ V)
    (positive : 0 < r) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (depth : 1 ≤ k) (time : k + 2 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer D V i u
    (∑ i ∈ range k, (L (i+1)).card) + ((L (k+1)).card-(r-d)) ≤ q*d →
    r < (L (k+2)).card+d+((L (k+1)).card-q) := by
  classical
  intro L fits
  let B := (ball D V u k).erase u
  have bv : B ⊆ V := (erase_subset ..).trans ball_subset
  have zv : L (k+1) ⊆ V := fun _ h => ball_subset (ShapeClimbRoot.mem_layer.mp h).1
  have proper : (B ∪ L (k+1)).card < V.card := by
    apply card_lt_card ((ssubset_iff_of_subset (union_subset bv zv)).mpr ⟨u,root,?_⟩)
    intro h
    rcases mem_union.mp h with ub | uz
    · exact (mem_erase.mp ub).1 rfl
    · exact (ShapeClimbRoot.mem_layer.mp uz).2 (self_mem_ball root)
  have live : B.Nonempty := by
    obtain ⟨x,xh⟩ := card_pos.mp (positive.trans_le (degree u root))
    obtain ⟨xv,ux⟩ := mem_outN.mp xh
    have ne : x ≠ u := fun eq => loopfree free (by omega) root (eq ▸ ux)
    have xb : x ∈ ball D V u 1 := ball_step (self_mem_ball (k:=0) root) xv ux
    exact ⟨x,mem_erase.mpr ⟨ne,ball_mono_radius depth xb⟩⟩
  have bsize := ShapeClimbRoot.card_ball_sum (D:=D) root k
  have era := card_erase_add_one (self_mem_ball (D:=D) (k:=k) root)
  have split {i y} (h : y ∈ ball D V u (i+1)) : y ∈ ball D V u i ∨ y ∈ L (i+1) := by
    by_cases old : y ∈ ball D V u i
    · exact Or.inl old
    · exact Or.inr (ShapeClimbRoot.mem_layer.mpr ⟨h,by simpa only [Nat.add_sub_cancel] using old⟩)
  have old {y} (yb : y ∈ ball D V u (k+1)) (ne : y ≠ u) : y ∈ B ∪ L (k+1) :=
    (split yb).elim (fun h => mem_union_left _ (mem_erase.mpr ⟨ne,h⟩)) (mem_union_right _)
  refine payment (d:=d) core free bv zv proper live ?_ degree ?_ ?_
  · change ((ball D V u k).erase u).card + ((DotTwoPassShellTransport.layer D V (k+1) u).card-(r-d)) ≤ q*d
    dsimp [L] at fits
    omega
  · intro v vm y yh
    have vb := (mem_erase.mp vm).2
    obtain ⟨yv,vy⟩ := mem_outN.mp yh
    exact old (ball_step vb yv vy) (fun eq => no_back_arc free root vb (by omega) (eq ▸ vy))
  · intro v vm y yh
    have vb := (ShapeClimbRoot.mem_layer.mp vm).1
    obtain ⟨yv,vy⟩ := mem_outN.mp yh
    rcases split (ball_step vb yv vy) with yb | yf
    · exact mem_union_left _ (old yb (fun eq => no_back_arc free root vb time (eq ▸ vy)))
    · exact mem_union_right _ yf

/-- Once the earlier shells fit in q times their excess, even an
arbitrarily wide top pays. An underpaying top would leave at most q
vertices after trimming, so this criterion is independent of its width. -/
theorem any_top {D : CH.Digraph} {V : Finset ℕ} {q r e k u : ℕ}
    (core : Core q V.card) (free : QFree D V q) (root : u ∈ V)
    (positive : 0 < r) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (depth : 1 ≤ k) (time : k + 2 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer D V i u
    (∑ i ∈ range k, (L (i+1)).card) ≤ q*e →
    r ≤ (L (k+2)).card+e+((L (k+1)).card-q) := by
  intro L earlierSize
  by_contra! unpaid
  have keep : (L (k+1)).card - (r-(e+1)) ≤ q := by omega
  have room := Nat.add_le_add earlierSize keep
  rw [←Nat.mul_succ] at room
  have paid := on_ball (d:=e+1) core free root positive degree depth time room
  change r < (L (k+2)).card + (e+1) + ((L (k+1)).card-q) at paid
  omega

/-- Complete depth-three payment when the second layer exceeds the
degree by at least two, at every cutoff above the degree and every top width. -/
theorem second_excess {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : Core q X.V.card) (large : 3 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    r+2 ≤ (L 2).card →
    r ≤ (L 4).card + ((L 2).card-r) + ((L 3).card-q) := by
  intro L wide
  let a := (L 2).card-r
  have a2 : 2 ≤ a := by dsimp [a]; omega
  have w : (L 2).card = r+a := by dsimp [a]; omega
  have one : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have twice := Nat.mul_le_mul_left r a2
  have mult := Nat.mul_le_mul_right a slack
  rw [Nat.add_mul, Nat.one_mul] at mult
  have size : (∑ i ∈ range 2, (L (i+1)).card) ≤ q*a := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change (L 1).card + (L 2).card ≤ q*a
    omega
  exact any_top (k:=2) core X.free root (by omega) X.degree (by decide) (by omega) size

/-- Two adjacent unit-wide layers at depth three. The early layer may
send edges back, and the top may have many deep and shallow returns. -/
theorem adjacent {D : CH.Digraph} {V P W Z F : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (large : 3 ≤ r) (slack : r + 2 ≤ q)
    (ps : P ⊆ V) (ws : W ⊆ V) (zs : Z ⊆ V) (live : P.Nonempty)
    (pw : P.card ≤ r) (ww : W.card ≤ r + 1) (zw : Z.card ≤ r + 1)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ P ∪ (W ∪ Z))
    (zk : ∀ v ∈ Z, outN D V v ⊆ (P ∪ W) ∪ (Z ∪ F)) : r ≤ F.card+1 := by
  have width := card_union_le P W
  have bound := fixed (d:=2) (B:=P ∪ W) (F:=F) free (union_subset ps ws) zs
    (live.mono subset_union_left) (by omega) (by decide) (by decide)
    (by omega) degree (by
      intro x xh
      rcases mem_union.mp xh with xp | xw
      · exact (pk x xp).trans subset_union_left
      · simpa only [union_assoc] using wk x xw) (by
      intro x xz
      simpa only [union_assoc] using zk x xz)
  omega

theorem on_source {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (large : 3 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 2 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (L 2).card ≤ r+1 → (L 3).card ≤ r+1 → r ≤ (L 4).card+1 := by
  intro L ww zw
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  obtain ⟨pk,wk,zk⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  have pw := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have widthP : (L 1).card = r := pw
  exact adjacent X.free large slack (sub 1) (sub 2) (sub 3) (card_pos.mp (show 0 < (L 1).card by omega)) pw.le ww zw X.degree pk wk zk

end LeanCH.BR.LayerClosedTop

#print axioms LeanCH.BR.LayerClosedTop.cut
#print axioms LeanCH.BR.LayerClosedTop.retained
#print axioms LeanCH.BR.LayerClosedTop.payment
#print axioms LeanCH.BR.LayerClosedTop.fixed
#print axioms LeanCH.BR.LayerClosedTop.adjacent
#print axioms LeanCH.BR.LayerClosedTop.on_source

#print axioms LeanCH.BR.LayerClosedTop.on_ball
#print axioms LeanCH.BR.LayerClosedTop.any_top
#print axioms LeanCH.BR.LayerClosedTop.second_excess
