import checkpoints.shen_extension.LayerClosedTop

namespace LeanCH.BR.LayerTwoEnded
open Finset BRq2 BRq3 R10WideTail

/-- Two distinct returning rows partition P into their two reaches. Each
has a unique head there, and every other middle row stays out of P. -/
theorem pair_heads {D : CH.Digraph} {V P W : Finset ℕ} {q r a b x y : ℕ}
    (free : QFree D V q) (slack : r + 1 ≤ q) (ps : P ⊆ V) (ws : W ⊆ V)
    (pw : P.card ≤ r) (ww : W.card ≤ r + 1) (pd : ∀ v ∈ P, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W)
    (aw : a ∈ W) (bw : b ∈ W) (xp : x ∈ P) (yp : y ∈ P)
    (ax : D a x = true) (by' : D b y = true) (ne : a ≠ b) :
    ∀ t ∈ W, ∀ p ∈ P, D t p = true → p=x ∨ p=y := by
  classical
  have pair {s t i j} (sw : s ∈ W) (tw : t ∈ W) (ip : i ∈ P) (jp : j ∈ P)
      (si : D s i = true) (tj : D t j = true) (st : s ≠ t) :=
    tight_pair free ps ws pw ww slack pd pk sw tw ip jp si tj st
  have self {p} (pp : p ∈ P) : p ∈ reachIn D P p := mem_reachIn.mpr ⟨pp,0,.refl p⟩
  have sole {s t i j p} (sw : s ∈ W) (tw : t ∈ W) (ip : i ∈ P) (jp : j ∈ P)
      (pp : p ∈ P) (si : D s i = true) (tj : D t j = true) (tp : D t p = true) (st : s ≠ t) : p=j := by
    obtain ⟨_,_,apart,whole⟩ := pair sw tw ip jp si tj st
    obtain ⟨_,_,other,joined⟩ := pair sw tw ip pp si tp st
    have pR := (mem_union.mp (whole.symm ▸ pp)).resolve_left (fun pa => disjoint_left.mp other pa (self pp))
    have jR := (mem_union.mp (joined.symm ▸ jp)).resolve_left (fun ja => disjoint_left.mp apart ja (self jp))
    obtain ⟨h,hh⟩ := exists_rank P (free.mono_set ps) (by omega)
    obtain ⟨_,m,path⟩ := mem_reachIn.mp jR
    obtain ⟨_,_,back⟩ := mem_reachIn.mp pR
    have le := walk_rank_le h hh back jp
    cases path with
    | refl => rfl
    | step hub edge rest =>
      have strict := hh _ pp _ hub edge
      have tail := walk_rank_le h hh rest hub
      omega
  intro t tw p pp tp
  by_cases ta : t=a
  · exact Or.inl (sole bw aw yp xp pp by' ax (ta ▸ tp) ne.symm)
  by_cases tb : t=b
  · exact Or.inr (sole aw bw xp yp pp ax by' (tb ▸ tp) ne)
  have disA := (pair tw aw pp xp tp ax ta).2.2.1
  have disB := (pair tw bw pp yp tp by' tb).2.2.1
  have whole := (pair aw bw xp yp ax by' ne).2.2.2
  exact ((mem_union.mp (whole.symm ▸ pp)).elim (disjoint_left.mp disA (self pp))
    (disjoint_left.mp disB (self pp))).elim

/-- Two protected first-layer labels suffice to preserve every middle
row of quota two, including when there is just one returning row with
many possible first-layer heads. -/
theorem protect_middle {D : CH.Digraph} {V P W S : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (slack : r + 1 ≤ q) (ps : P ⊆ V) (ws : W ⊆ V)
    (pw : P.card ≤ r) (ww : W.card ≤ r + 1) (pd : ∀ v ∈ P, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (high : ∀ w ∈ W, 2 ≤ (outN D (P ∪ S) w).card) :
    ∃ A ⊆ P, A.card ≤ 2 ∧ ∀ w ∈ W, 2 ≤ (outN D (A ∪ S) w).card := by
  classical
  let T := W.filter fun v => (outN D P v).Nonempty
  have row {v A} (vw : v ∈ W) (keep : outN D P v ⊆ A) : 2 ≤ (outN D (A ∪ S) v).card :=
    (high v vw).trans (card_le_card (fun y yh => mem_outN.mpr ⟨(mem_union.mp (mem_outN.mp yh).1).elim
      (fun yp => mem_union_left _ (keep (mem_outN.mpr ⟨yp,(mem_outN.mp yh).2⟩))) (mem_union_right _),
      (mem_outN.mp yh).2⟩))
  by_cases many : 1 < T.card
  · obtain ⟨a,am,b,bm,ne⟩ := one_lt_card.mp many
    obtain ⟨aw,x,xh⟩ := mem_filter.mp am
    obtain ⟨bw,y,yh⟩ := mem_filter.mp bm
    obtain ⟨xp,ax⟩ := mem_outN.mp xh
    obtain ⟨yp,by'⟩ := mem_outN.mp yh
    have cover := pair_heads free slack ps ws pw ww pd pk aw bw xp yp ax by' ne
    refine ⟨{x,y},insert_subset xp (singleton_subset_iff.mpr yp),?_,?_⟩
    · have n := card_insert_le x {y}; simpa using n
    · intro t tw
      exact row tw (fun p ph => by simpa using cover t tw p (mem_outN.mp ph).1 (mem_outN.mp ph).2)
  by_cases live : T.Nonempty
  · obtain ⟨a,at'⟩ := live
    obtain ⟨Y,ys,yc⟩ := exists_subset_card_eq (high a (mem_filter.mp at').1)
    refine ⟨Y ∩ P,inter_subset_right,(card_le_card inter_subset_left).trans yc.le,?_⟩
    intro t tw
    by_cases ta : t=a
    · subst t
      rw [←yc]
      exact card_le_card (fun y yy => mem_outN.mpr ⟨(mem_union.mp (mem_outN.mp (ys yy)).1).elim
        (fun yp => mem_union_left _ (mem_inter.mpr ⟨yy,yp⟩)) (mem_union_right _),(mem_outN.mp (ys yy)).2⟩)
    · exact row tw (fun y yh => (ta (card_le_one.mp (by omega : T.card ≤ 1) t
        (mem_filter.mpr ⟨tw,y,yh⟩) a at')).elim)
  · exact ⟨∅,empty_subset _,by simp,fun t tw => row tw (fun y yh => (live ⟨t,mem_filter.mpr ⟨tw,y,yh⟩⟩).elim)⟩

/-- Select two heads for each retained top row. The selected first-layer
labels number at most twice the order of the retained top. -/
theorem protect_top {D : CH.Digraph} {P S C : Finset ℕ}
    (high : ∀ c ∈ C, 2 ≤ (outN D (P ∪ S) c).card) :
    ∃ A ⊆ P, A.card ≤ C.card*2 ∧ ∀ c ∈ C, 2 ≤ (outN D (A ∪ S) c).card := by
  classical
  have choose (c : ℕ) : ∃ Y ⊆ outN D (P ∪ S) c, Y.card ≤ 2 ∧ (c ∈ C → Y.card=2) := by
    by_cases cc : c ∈ C
    · obtain ⟨Y,sub,size⟩ := exists_subset_card_eq (high c cc)
      exact ⟨Y,sub,size.le,fun _ => size⟩
    · exact ⟨∅,empty_subset _,by simp,fun h => (cc h).elim⟩
  choose Y sub size full using choose
  let A := (C.biUnion Y) ∩ P
  refine ⟨A,inter_subset_right,?_,?_⟩
  · exact (card_le_card inter_subset_left).trans (card_biUnion_le.trans
      ((sum_le_sum (fun c (_ : c ∈ C) => size c)).trans (by simp)))
  · intro c cc
    rw [←full c cc]
    apply card_le_card
    intro y yy
    have h := mem_outN.mp (sub c yy)
    exact mem_outN.mpr ⟨(mem_union.mp h.1).elim (fun yp => mem_union_left _
      (mem_inter.mpr ⟨mem_biUnion.mpr ⟨c,cc,yy⟩,yp⟩)) (mem_union_right _),h.2⟩

/-- A degree-two obstruction after simultaneous trimming of the first
and third layers. The middle may return into the first layer. -/
theorem payment {D : CH.Digraph} {V P W Z F : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (large : 2 ≤ r) (slack : r + 1 ≤ q)
    (ps : P ⊆ V) (ws : W ⊆ V) (zs : Z ⊆ V) (pw : P.card = r) (ww : W.card ≤ r + 1)
    (room : W.card + 3 * (Z.card - (r - 2)) + 2 ≤ 2 * q)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ P ∪ (W ∪ Z))
    (zk : ∀ v ∈ Z, outN D V v ⊆ (P ∪ W) ∪ (Z ∪ F)) : r ≤ F.card+1+(Z.card-q) := by
  classical
  by_contra! unpaid
  obtain ⟨C,cz,size,rows⟩ := LayerClosedTop.cut (B:=P ∪ W) (F:=F) (d:=2)
    free (union_subset ps ws) zs (by omega) degree (by
      intro x xm
      rcases mem_union.mp xm with xp | xw
      · exact (pk x xp).trans subset_union_left
      · simpa only [union_assoc] using wk x xw) (by
      intro x xz
      simpa only [union_assoc] using zk x xz)
  let S := W ∪ C
  have high {v} (vs : v ∈ S) : 2 ≤ (outN D (P ∪ S) v).card := by
    have old : v ∈ P ∪ (W ∪ C) := mem_union_right _ vs
    rw [←union_assoc] at old
    simpa only [S,union_assoc] using rows v old
  obtain ⟨A,ap,ac,keepW⟩ := protect_middle (S:=S) free slack ps ws pw.le ww
    (fun v vp => degree v (ps vp)) pk (fun v vw => high (mem_union_left _ vw))
  obtain ⟨B,bp,bc,keepC⟩ := protect_top (P:=P) (S:=S) (C:=C)
    (fun v vc => high (mem_union_right _ vc))
  let M := A ∪ B
  have mp : M ⊆ P := union_subset ap bp
  have mc : M.card ≤ 2+C.card*2 := (card_union_le ..).trans (Nat.add_le_add ac bc)
  obtain ⟨K,mk,kp,kc⟩ := exists_subsuperset_card_eq mp (le_max_right 2 M.card)
    (max_le (by omega) (card_le_card mp))
  let H := K ∪ S
  have sub : H ⊆ V := union_subset (kp.trans ps) (union_subset ws (cz.trans zs))
  have live : H.Nonempty := (card_pos.mp (show 0<K.card by omega)).mono subset_union_left
  have enlarge {A' : Finset ℕ} {x : ℕ} (ak : A' ⊆ K) (hi : 2 ≤ (outN D (A' ∪ S) x).card) :
      2 ≤ (outN D H x).card := hi.trans (card_le_card (fun _ h => mem_outN.mpr
        ⟨union_subset_union ak Subset.rfl (mem_outN.mp h).1,(mem_outN.mp h).2⟩))
  have minTwo (x) (xh : x ∈ H) : 2 ≤ (outN D H x).card := by
    rcases mem_union.mp xh with xk | xs
    · have inc : outN D V x ⊆ outN D H x ∪ (P \ K) := by
        intro y yh
        have edge := (mem_outN.mp yh).2
        rcases mem_union.mp (pk x (kp xk) yh) with yp | yw
        · by_cases yk : y ∈ K
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ yk,edge⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨yp,yk⟩)
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ (mem_union_left _ yw),edge⟩)
      have bound := (degree x (ps (kp xk))).trans ((card_le_card inc).trans (card_union_le ..))
      have rem := card_sdiff_add_card_eq_card kp
      omega
    · rcases mem_union.mp xs with xw | xc
      · exact enlarge (subset_union_left.trans mk) (keepW x xw)
      · exact enlarge (subset_union_right.trans mk) (keepC x xc)
  have lower := corB (by omega : 1 ≤ q) (free.mono_set sub) minTwo live
  have hc : H.card ≤ K.card+S.card := card_union_le ..
  have sc : S.card ≤ W.card+C.card := card_union_le ..
  omega

/-- All third-layer widths on the source satisfying the compressed order
bound. In particular r≥10 suffices for two adjacent unit-wide layers at q=r+1. -/
theorem on_source {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (large : 3 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (L 2).card ≤ r+1 → (L 2).card+3*((L 3).card-(r-2))+2 ≤ 2*q →
    r ≤ (L 4).card+1+((L 3).card-q) := by
  intro L ww room
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  obtain ⟨pk,wk,zk⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  have pw := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  exact payment X.free (by omega) slack (sub 1) (sub 2) (sub 3) pw ww room X.degree pk wk zk

end LeanCH.BR.LayerTwoEnded

#print axioms LeanCH.BR.LayerTwoEnded.pair_heads
#print axioms LeanCH.BR.LayerTwoEnded.protect_middle
#print axioms LeanCH.BR.LayerTwoEnded.protect_top
#print axioms LeanCH.BR.LayerTwoEnded.payment
#print axioms LeanCH.BR.LayerTwoEnded.on_source
