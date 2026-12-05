import checkpoints.shen_extension.R10WideTail
import checkpoints.shen_extension.LayerWindowPayment

namespace LeanCH.BR.LayerTwoSourcePayment
open Finset BRq2 BRq3 BR45 R10WideTail

/-- On the one-slack row, two distinct returning sources force full payment
across a top of width at most the degree. The smaller reach is named first. -/
theorem payment {D : CH.Digraph} {V P W Z F : Finset ℕ} {q r a b x y : ℕ}
    (free : QFree D V q) (large : 4 ≤ r) (slack : r + 1 ≤ q)
    (ps : P ⊆ V) (ws : W ⊆ V) (zs : Z ⊆ V) (pw : P.card ≤ r) (ww : W.card = r + 1)
    (zw : Z.card ≤ r) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ P ∪ (W ∪ Z))
    (zk : ∀ v ∈ Z, outN D V v ⊆ (P ∪ W) ∪ (Z ∪ F))
    (pred : ∀ t ∈ W, ∃ p ∈ P, D p t = true)
    (aw : a ∈ W) (bw : b ∈ W) (xp : x ∈ P) (yp : y ∈ P)
    (ax : D a x = true) (by' : D b y = true) (ne : a ≠ b)
    (sort : (reachIn D P x).card ≤ (reachIn D P y).card) : r ≤ F.card := by
  classical
  let R := reachIn D P
  have pd (v) (vp : v ∈ P) := deg v (ps vp)
  have pair {s t i j} (sw : s ∈ W) (tw : t ∈ W) (ip : i ∈ P) (jp : j ∈ P)
      (si : D s i = true) (tj : D t j = true) (st : s ≠ t) :=
    tight_pair free ps ws pw ww.le slack pd pk sw tw ip jp si tj st
  obtain ⟨qeq,peq,apart,whole⟩ := pair aw bw xp yp ax by' ne
  have self {i} (ip : i ∈ P) : i ∈ R i := mem_reachIn.mpr ⟨ip,0,.refl i⟩
  have widths := card_union_of_disjoint apart
  rw [whole,peq] at widths
  have first := card_pos.mpr ⟨x,self xp⟩
  have second := card_pos.mpr ⟨y,self yp⟩
  change 0 < (reachIn D P x).card at first
  change 0 < (reachIn D P y).card at second
  have avoid {i t} (ip : i ∈ P) (ti : D t i = true) : t ∉ coverIn D P W i := by
    intro hit
    have cap := card_le_card (reachIn_sub (D:=D) (X:=P) (x:=i))
    exact cover_far free ps ws (by omega) ip hit (.step (ps ip) ti (.refl i)) (by omega)
  have onlyPair {t p} (tw : t ∈ W) (pp : p ∈ P) (tp : D t p = true) : t=a ∨ t=b := by
    by_contra! diff
    have disA := (pair tw aw pp xp tp ax diff.1).2.2.1
    have disB := (pair tw bw pp yp tp by' diff.2).2.2.1
    rcases mem_union.mp (whole.symm ▸ pp) with h | h
    · exact disjoint_left.mp disA (self pp) h
    · exact disjoint_left.mp disB (self pp) h
  have noIn {t p v} (tw : t ∈ W) (pp : p ∈ P) (tp : D t p = true) (vw : v ∈ W) :
      ¬D v t = true := by
    obtain ⟨u,up,ut⟩ := pred t tw
    exact tail_source1 free ps ws pw ww.le slack pd pk tw pp tp up ut vw
  have onlyY {p} (pp : p ∈ P) (bp : D b p = true) : p=y := by
    obtain ⟨_,_,dis,joined⟩ := pair aw bw xp pp ax bp ne
    have pR := (mem_union.mp (whole.symm ▸ pp)).resolve_left (fun pa => disjoint_left.mp dis pa (self pp))
    have yR := (mem_union.mp (joined.symm ▸ yp)).resolve_left (fun ya => disjoint_left.mp apart ya (self yp))
    obtain ⟨h,hh⟩ := exists_rank P (free.mono_set ps) (by omega)
    obtain ⟨_,m,path⟩ := mem_reachIn.mp yR
    obtain ⟨_,_,back⟩ := mem_reachIn.mp pR
    have hr := walk_rank_le h hh back yp
    cases path with
    | refl => rfl
    | step hub edge rest =>
      have strict := hh _ pp _ hub edge
      have tail := walk_rank_le h hh rest hub
      omega
  let A := W \ {a,b}
  have incl : A ⊆ W := sdiff_subset
  have av := incl.trans ws
  have ss : ({a,b} : Finset ℕ) ⊆ W := by
    intro v vh
    rcases (show v=a ∨ v=b by simpa using vh) with rfl | rfl
    · exact aw
    · exact bw
  have sz := card_sdiff_add_card_eq_card ss
  rw [card_pair ne] at sz
  change A.card + 2 = W.card at sz
  have ak (v) (va : v ∈ A) : outN D V v ⊆ A ∪ Z := by
    intro u hu
    have edge := (mem_outN.mp hu).2
    have vb := (mem_sdiff.mp va).2
    have old : u ∉ P := fun up => vb (by simpa using onlyPair (incl va) up edge)
    rcases mem_union.mp ((mem_union.mp (wk v (incl va) hu)).resolve_left old) with uw | uz
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨uw,?_⟩
      intro bad
      rcases (show u=a ∨ u=b by simpa using bad) with rfl | rfl
      · exact noIn aw xp ax (incl va) edge
      · exact noIn bw yp by' (incl va) edge
    · exact mem_union_right _ uz
  have fan {s} (sa : s ∈ A) (stop : ∀ v ∈ A, ¬D s v = true) : Z = outN D V s := by
    have inc : outN D V s ⊆ Z := fun v hv =>
      (mem_union.mp (ak s sa hv)).resolve_left (fun va => stop v va (mem_outN.mp hv).2)
    exact (eq_of_subset_of_card_le inc (zw.trans (deg s (av sa)))).symm
  obtain ⟨s,sa,stop⟩ := exists_sink (free.mono_set av) (card_pos.mp (by omega)) (by omega)
  have allZ := fan sa stop
  have zr : Z.card = r := le_antisymm zw (by rw [allZ]; exact deg s (av sa))
  have far {v z} (va : v ∈ A) (zz : z ∈ Z) : ∃ m, m ≤ A.card ∧ Walk D V v z m := by
    obtain ⟨l,la,st,n,short,path⟩ := reach_sink_of_card (free.mono_set av) (by omega) va
    exact ⟨n+1,by omega,(path.mono av).snoc (zs zz) (mem_outN.mp ((fan la st) ▸ zz)).2⟩
  have reachSink {p t h} (pp : p ∈ P) (tw : t ∈ W) (hh : h ∈ P) (th : D t h = true)
      (ph : p ∈ R h) (st : s ≠ t) : ∃ n, n ≤ (R h).card ∧ Walk D V p s n := by
    have miss : t ∉ coverIn D P W p := by
      intro hit
      obtain ⟨_,v,vp,vt⟩ := mem_coverIn.mp hit
      exact avoid hh th (mem_coverIn.mpr ⟨tw,v,reach_sub ph vp,vt⟩)
    have cs := cover_all_but free ps (by omega) ww.le pd pk pp tw miss s (incl sa) st
    obtain ⟨n,time,path⟩ := cover_walk free ps ws (by omega) pp cs
    exact ⟨n+1,time.trans (card_le_card (reach_sub ph)),path⟩
  have sdiff : s ≠ a ∧ s ≠ b := by simpa using (mem_sdiff.mp sa).2
  have cannotP {z p} (zz : z ∈ Z) (pp : p ∈ P) (zp : D z p = true) : False := by
    rcases mem_union.mp (whole.symm ▸ pp) with inA | inB
    · obtain ⟨n,time,path⟩ := reachSink pp aw xp ax inA sdiff.1
      exact free p (n+1+1) (by omega) (by change n ≤ (reachIn D P x).card at time; omega)
        ((path.snoc (zs zz) (mem_outN.mp (allZ ▸ zz)).2).snoc (ps pp) zp)
    · obtain ⟨n,time,path⟩ := reachSink pp bw yp by' inB sdiff.2
      exact free p (n+1+1) (by omega) (by change n ≤ (reachIn D P y).card at time; omega)
        ((path.snoc (zs zz) (mem_outN.mp (allZ ▸ zz)).2).snoc (ps pp) zp)
  have cannotA {z} (zz : z ∈ Z) (za : D z a = true) : False := by
    obtain ⟨n,time,path⟩ := reachSink xp aw xp ax (self xp) sdiff.1
    exact free x (n+1+1+1) (by omega) (by change n ≤ (reachIn D P x).card at time; omega)
      (((path.snoc (zs zz) (mem_outN.mp (allZ ▸ zz)).2).snoc (ws aw) za).snoc (ps xp) ax)
  have top (z) (zz : z ∈ Z) : outN D V z ⊆ insert b (Z ∪ F) := by
    intro v vh
    have edge := (mem_outN.mp vh).2
    rcases mem_union.mp (zk z zz vh) with old | forward
    · rcases mem_union.mp old with vp | vw
      · exact (cannotP zz vp edge).elim
      · by_cases vb : v=b
        · exact mem_insert.mpr (Or.inl vb)
        by_cases va : v=a
        · exact (cannotA zz (va ▸ edge)).elim
        have keep : v ∈ A := mem_sdiff.mpr ⟨vw,by simp [va,vb]⟩
        obtain ⟨n,time,path⟩ := far keep zz
        exact (free v (n+1) (by omega) (by omega) (path.snoc (ws vw) edge)).elim
    · exact mem_insert_of_mem forward
  by_contra! unpaid
  obtain ⟨z,zz,sink⟩ := exists_sink (free.mono_set zs) (card_pos.mp (by omega)) (by omega)
  have zb : D z b = true := by
    by_contra missing
    have inc : outN D V z ⊆ F := by
      intro v vh
      have edge := (mem_outN.mp vh).2
      have fwd := (mem_insert.mp (top z zz vh)).resolve_left (fun eq => missing (eq ▸ edge))
      exact (mem_union.mp fwd).resolve_left (fun vz => sink v vz edge)
    exact unpaid.not_ge ((deg z (zs zz)).trans (card_le_card inc))
  have bo : outN D V b ⊆ insert y (Z.erase z) := by
    intro v vh
    have edge := (mem_outN.mp vh).2
    rcases mem_union.mp (wk b bw vh) with vp | rest
    · exact mem_insert.mpr (Or.inl (onlyY vp edge))
    rcases mem_union.mp rest with vw | vz
    · by_cases e1 : v=a
      · exact (noIn aw xp ax bw (e1 ▸ edge)).elim
      by_cases e2 : v=b
      · exact (noIn bw yp by' bw (e2 ▸ edge)).elim
      obtain ⟨n,time,path⟩ := far (mem_sdiff.mpr ⟨vw,by simp [e1,e2]⟩ : v ∈ A) zz
      exact (free v (n+1+1) (by omega) (by omega) ((path.snoc (ws bw) zb).snoc (ws vw) edge)).elim
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => free b 2 (by decide) (by omega)
        (.step (zs zz) (eq ▸ edge) (.step (ws bw) zb (.refl b))),vz⟩)
  have removed := card_erase_add_one zz
  have exactB := eq_of_subset_of_card_le bo ((card_insert_le ..).trans
    (show (Z.erase z).card+1 ≤ (outN D V b).card by rw [removed,zr]; exact deg b (ws bw)))
  obtain ⟨h,he,last⟩ := exists_sink ((free.mono_set zs).mono_set (erase_subset z Z))
    (card_pos.mp (show 0 < (Z.erase z).card by omega)) (by omega)
  have hz := (mem_erase.mp he).2
  have bh := (mem_outN.mp (exactB.symm ▸ (mem_insert_of_mem he : h ∈ insert y (Z.erase z)))).2
  have inc : outN D V h ⊆ F := by
    intro v vh
    have edge := (mem_outN.mp vh).2
    have fwd := (mem_insert.mp (top h hz vh)).resolve_left (fun eq =>
      free b 2 (by decide) (by omega) (.step (zs hz) bh (.step (ws bw) (eq ▸ edge) (.refl b))))
    apply (mem_union.mp fwd).resolve_left
    intro vz
    by_cases e : v=z
    · exact free b 3 (by decide) (by omega) (.step (zs hz) bh
        (.step (zs zz) (e ▸ edge) (.step (ws bw) zb (.refl b))))
    · exact last v (mem_erase.mpr ⟨e,vz⟩) edge
  exact unpaid.not_ge ((deg h (zs hz)).trans (card_le_card inc))

/-- The three possible head regions on the original BFS shells. -/
theorem source_layers {q r : ℕ} (X : ShenMinimumOrder.Source q r) {u : ℕ} (root : u ∈ X.V)
    (time : 4 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (∀ v ∈ L 1, outN X.D X.V v ⊆ L 1 ∪ L 2) ∧
    (∀ v ∈ L 2, outN X.D X.V v ⊆ L 1 ∪ (L 2 ∪ L 3)) ∧
    (∀ v ∈ L 3, outN X.D X.V v ⊆ (L 1 ∪ L 2) ∪ (L 3 ∪ L 4)) := by
  intro L
  have pk (v) (vp : v ∈ L 1) : outN X.D X.V v ⊆ L 1 ∪ L 2 := by
    intro x hx
    obtain ⟨j,j1,j2,xj⟩ := ShapeClimbRoot.head_mem X.free root (by decide : 1 ≤ 1) (by omega) vp hx
    rcases (show j=1 ∨ j=2 by omega) with rfl | rfl
    · exact mem_union_left _ xj
    · exact mem_union_right _ xj
  have wk (v) (vw : v ∈ L 2) : outN X.D X.V v ⊆ L 1 ∪ (L 2 ∪ L 3) := by
    intro x hx
    obtain ⟨j,j1,j3,xj⟩ := ShapeClimbRoot.head_mem X.free root (by decide : 1 ≤ 2) (by omega) vw hx
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl
    · exact mem_union_left _ xj
    · exact mem_union_right _ (mem_union_left _ xj)
    · exact mem_union_right _ (mem_union_right _ xj)
  have zk (v) (vz : v ∈ L 3) : outN X.D X.V v ⊆ (L 1 ∪ L 2) ∪ (L 3 ∪ L 4) := by
    intro x hx
    obtain ⟨j,j1,j4,xj⟩ := ShapeClimbRoot.head_mem X.free root (by decide : 1 ≤ 3) (by omega) vz hx
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ xj)
    · exact mem_union_left _ (mem_union_right _ xj)
    · exact mem_union_right _ (mem_union_left _ xj)
    · exact mem_union_right _ (mem_union_right _ xj)
  exact ⟨pk,wk,zk⟩

/-- The two-source case on the native BFS at depth three. -/
theorem on_source {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (large : 4 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (L 2).card = r+1 → (L 3).card ≤ r →
    2 ≤ ((L 2).filter (fun t => (outN X.D (L 1) t).Nonempty)).card → r ≤ (L 4).card := by
  classical
  intro L wide narrow many
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  obtain ⟨pk,wk,zk⟩ := source_layers X root (by omega)
  have pw := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have pre (w) (ww : w ∈ L 2) := ShapeClimbRoot.parent_mem (i:=1) root (by decide) ww
  obtain ⟨a,am,b,bm,ne⟩ := one_lt_card.mp many
  obtain ⟨aw,x,ax⟩ := mem_filter.mp am
  obtain ⟨bw,y,by'⟩ := mem_filter.mp bm
  obtain ⟨xp,ax⟩ := mem_outN.mp ax
  obtain ⟨yp,by'⟩ := mem_outN.mp by'
  rcases le_total (reachIn X.D (L 1) x).card (reachIn X.D (L 1) y).card with sorted | sorted
  · exact payment X.free large slack (sub 1) (sub 2) (sub 3) pw.le wide narrow X.degree pk wk zk
      pre aw bw xp yp ax by' ne sorted
  · exact payment X.free large slack (sub 1) (sub 2) (sub 3) pw.le wide narrow X.degree pk wk zk
      pre bw aw yp xp by' ax ne.symm sorted

end LeanCH.BR.LayerTwoSourcePayment

#print axioms LeanCH.BR.LayerTwoSourcePayment.payment
#print axioms LeanCH.BR.LayerTwoSourcePayment.on_source
