import checkpoints.laws_external_20261130.results.ext_row_wide_discount
import checkpoints.laws_external_20261130.results.ext_one_rise_gap_core
import checkpoints.laws_external_20261130.results.ext_strict_core_donors
import checkpoints.laws_external_20261130.results.ext_paired_cumulative

namespace LeanCH.BR.ExtEarlyDonor
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6

/-- A ball floor forces a walk to the allowed exterior of a prefix. -/
theorem escape_ball {D : CH.Digraph} {U A G : Finset ℕ} {q r v l : ℕ}
    (free : QFree D U q) (degree : ∀ x ∈ U, r ≤ (outN D U x).card) (rq : r ≤ q)
    (r8 : 8 ≤ r) (l2 : 2 ≤ l) (quarter : l ≤ 2 + r/4) (size : A.card ≤ l * r) (au : A ⊆ U)
    (stay : ∀ x ∈ A, outN D U x ⊆ A ∪ G) (va : v ∈ A) :
    ∃ y ∈ G, ∃ b ≤ l, Walk D U v y b := by
  by_contra! no
  have trapped (n : ℕ) (bound : n ≤ l) : ∀ y, Walk D U v y n → y ∈ A := by
    induction n with
    | zero => intro y road; cases road; exact va
    | succ n ih =>
      intro y road
      obtain ⟨x,path,yu,xy⟩ := road.unsnoc
      exact (mem_union.mp (stay x (ih (by omega) x path) (mem_outN.mpr ⟨yu,xy⟩))).resolve_right
        (fun yg => no y yg _ bound road)
  have sub : ball D U v l ⊆ A := by
    intro y ym
    obtain ⟨_,n,le,path⟩ := mem_ball.mp ym
    exact trapped n le y path
  have card := card_le_card sub
  rw [ExtTightDipAndWindow.ball_card_bfs (au va),←puncture_card] at card
  have floor := ExtPairedCumulative.quarter_floor (k := l-2) free (au va) degree r8 rq (by omega)
  rw [show l-2+2=l by omega] at floor
  omega

/-- Removing the rows outside the donor set leaves enough outdegree for
two-step access from A. An exceptional row can first leave its acyclic
exceptional set, since the next shell is narrow. -/
theorem donor_access_with_radius {D : CH.Digraph} {V A W G N : Finset ℕ} {q r t s : ℕ}
    (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (q2 : 2 ≤ q) (live : 1 ≤ r - t) (s2 : 2 ≤ s)
    (small : A.card ≤ 2 * (r - t) ∨ (8 ≤ r - t ∧ s ≤ 2 + (r - t) / 4 ∧ A.card ≤ s * (r - t)))
    (av : A ⊆ V) (wv : W ⊆ V) (nv : N ⊆ V) (apart : Disjoint A W) (gw : G ⊆ W)
    (bad : (W \ G).card ≤ t) (narrow : N.card < r)
    (aRow : ∀ x ∈ A, outN D V x ⊆ A ∪ W) (wRow : ∀ x ∈ W, outN D V x ⊆ (A ∪ W) ∪ N)
    (donor : ∀ x ∈ G, ∀ z ∈ N, D x z = true) :
    ∀ x ∈ A∪W, ∀ z ∈ N, ∃ l ≤ t+s+1, Walk D V x z l := by
  classical
  let B := W \ G
  let U := V \ B
  have bw : B ⊆ W := sdiff_subset
  have bv := bw.trans wv
  have uv : U ⊆ V := sdiff_subset
  have au : A ⊆ U := fun x xa => mem_sdiff.mpr ⟨av xa,fun xb => disjoint_left.mp apart xa (bw xb)⟩
  change B.card ≤ t at bad
  have retained (x : ℕ) (xu : x ∈ U) : r-t ≤ (outN D U x).card := by
    have cover : outN D V x ⊆ outN D U x∪B := by
      intro y hy
      by_cases yb : y ∈ B
      · exact mem_union_right _ yb
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨(mem_outN.mp hy).1,yb⟩,(mem_outN.mp hy).2⟩)
    have count := (degree x (uv xu)).trans ((card_le_card cover).trans (card_union_le _ _))
    omega
  have fromA (x : ℕ) (xa : x ∈ A) (z : ℕ) (zn : z ∈ N) : ∃ l ≤ s+1, Walk D V x z l := by
    have stay (y : ℕ) (ya : y ∈ A) : outN D U y ⊆ A∪G := by
      intro v vh
      obtain ⟨vu,arc⟩ := mem_outN.mp vh
      rcases mem_union.mp (aRow y ya (mem_outN.mpr ⟨uv vu,arc⟩)) with va | vw
      · exact mem_union_left _ va
      · exact mem_union_right _ (by by_contra ng; exact (mem_sdiff.mp vu).2 (mem_sdiff.mpr ⟨vw,ng⟩))
    obtain ⟨g,gm,l,le,road⟩ : ∃ g ∈ G, ∃ l ≤ s, Walk D U x g l := by
      rcases small with tiny | ⟨r8,quarter,size⟩
      · obtain ⟨g,gm,l,le,road⟩ := ExtReturnShield.escape_two (free.mono_set uv) live q2
          (by omega) au retained tiny stay xa
        exact ⟨g,gm,l,le.trans s2,road⟩
      · exact escape_ball (free.mono_set uv) retained (by omega) r8 s2 quarter size au stay xa
    exact ⟨l+1,by omega,(road.mono uv).snoc (nv zn) (donor g gm z zn)⟩
  have ready (x : ℕ) (xs : x ∈ A∪G) (z : ℕ) (zn : z ∈ N) : ∃ l ≤ s+1, Walk D V x z l := by
    rcases mem_union.mp xs with xa | xg
    · exact fromA x xa z zn
    · exact ⟨1,by omega,.step (nv zn) (donor x xg z zn) (.refl _)⟩
  intro x xaw z zn
  by_cases xb : x ∈ B
  · obtain ⟨rank,up⟩ := ExtTightDipAndWindow.exists_rank B (free.mono_set bv) (by omega)
    obtain ⟨s,sr,⟨l,lim,road⟩,sink⟩ := ExtUniformFar.Rch_sink bv up xb
    have sb : s ∈ B := ExtUniformFar.Rch_sub sr
    have card := card_le_card (ExtUniformFar.Rch_sub (D := D) (P := B) (w := x))
    have bpos := card_pos.mpr (show B.Nonempty from ⟨x,xb⟩)
    have hit : ∃ y ∈ A∪G, D s y=true := by
      by_contra! absent
      have cover : outN D V s ⊆ N := by
        intro y yh
        rcases mem_union.mp (wRow s (bw sb) yh) with inside | fresh
        · rcases mem_union.mp inside with ya | yw
          · exact (absent y (mem_union_left _ ya) (mem_outN.mp yh).2).elim
          · by_cases yg : y ∈ G
            · exact (absent y (mem_union_right _ yg) (mem_outN.mp yh).2).elim
            · exact (sink y (mem_sdiff.mpr ⟨yw,yg⟩) (mem_outN.mp yh).2).elim
        · exact fresh
      exact (Nat.not_le_of_lt narrow) ((degree s (bv sb)).trans (card_le_card cover))
    obtain ⟨y,yg,sy⟩ := hit
    have yv := (union_subset av (gw.trans wv)) yg
    obtain ⟨b,bt,walk⟩ := ready y yg z zn
    exact ⟨l+1+b,by omega,(road.snoc yv sy).append walk⟩
  · have placed : x ∈ A∪G := by
      rcases mem_union.mp xaw with xa | xw
      · exact mem_union_left _ xa
      · exact mem_union_right _ (by by_contra ng; exact xb (mem_sdiff.mpr ⟨xw,ng⟩))
    obtain ⟨l,lim,road⟩ := ready x placed z zn
    exact ⟨l,by omega,road⟩

/-- Two-step escape to the donors needs only the bounded-order hypothesis. -/
theorem donor_access {D : CH.Digraph} {V A W G N : Finset ℕ} {q r t : ℕ}
    (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (q2 : 2 ≤ q) (live : 1 ≤ r - t) (small : A.card ≤ 2 * (r - t))
    (av : A ⊆ V) (wv : W ⊆ V) (nv : N ⊆ V) (apart : Disjoint A W) (gw : G ⊆ W)
    (bad : (W \ G).card ≤ t) (narrow : N.card < r)
    (aRow : ∀ x ∈ A, outN D V x ⊆ A ∪ W) (wRow : ∀ x ∈ W, outN D V x ⊆ (A ∪ W) ∪ N)
    (donor : ∀ x ∈ G, ∀ z ∈ N, D x z = true) :
    ∀ x ∈ A∪W, ∀ z ∈ N, ∃ l ≤ t+3, Walk D V x z l := by
  exact donor_access_with_radius (s := 2) free degree rq q2 live (by decide) (Or.inl small)
    av wv nv apart gw bad narrow aRow wRow donor

/-- Two entire initial shells reach the first narrow successor. The
second-shell exceptions are measured by the strict degree-two donor bound. -/
theorem shifted_access {D : CH.Digraph} {V : Finset ℕ} {u q r m t s : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (mq : m + 3 ≤ q)
    (proper : (Tl D V (bfs D V u) (m + 2)).card < (bfs D V u (m + 2)).card)
    (three : (bfs D V u (m + 3)).card < r) (size : (bfs D V u (m + 2)).card ≤ 2 * q)
    (exceptions : 2 * (bfs D V u (m + 2)).card ≤ 2 * q+2+t) (live : 1 ≤ r - t) (s2 : 2 ≤ s)
    (small : (puncture D V u (m + 1)).card ≤ 2 * (r - t) ∨ (8 ≤ r - t ∧ s ≤ 2 + (r - t) / 4 ∧
      (puncture D V u (m + 1)).card ≤ s * (r - t))) :
    ∀ x ∈ puncture D V u (m+2), ∀ z ∈ bfs D V u (m+3), ∃ l ≤ t+s+1, Walk D V x z l := by
  classical
  let A := puncture D V u (m+1)
  let W := bfs D V u (m+2)
  let N := bfs D V u (m+3)
  let C := Yc D V (bfs D V u) (m+2)
  let G := C.filter (fun x => (outN D C x).card=1)
  have av : A ⊆ V := by
    intro x xa; obtain ⟨i,_,xi⟩ := mem_biUnion.mp xa; exact bfs_sub hu i xi
  have wv : W ⊆ V := bfs_sub hu _
  have nv : N ⊆ V := bfs_sub hu _
  have cw : C ⊆ W := sdiff_subset
  have gc : G ⊆ C := filter_subset _ _
  have cv := cw.trans wv
  change W.card ≤ 2*q at size
  change 2*W.card ≤ 2*q+2+t at exceptions
  change N.card<r at three
  have pw : puncture D V u (m+2)=A∪W := puncture_succ
  have pn : puncture D V u (m+3)=(A∪W)∪N := by
    simpa only [pw] using (puncture_succ (D := D) (V := V) (u := u) (k := m+2))
  have aw : Disjoint A W := disjoint_left.mpr (by
    intro x xa xw
    obtain ⟨i,im,xi⟩ := mem_biUnion.mp xa
    have := (mem_Icc.mp im).2
    exact disjoint_left.mp (bfs_disj i (m+2) (by omega)) xi xw)
  have cpart := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := bfs D V u) (ℓ := m+2))
  change C.card+(Tl D V (bfs D V u) (m+2)).card=W.card at cpart
  have core : 0<C.card := by change (Tl D V (bfs D V u) (m+2)).card<W.card at proper; omega
  have rows (v : ℕ) (vc : v ∈ C) : outN D V v ⊆ C∪N := Yc_closed vc
  have pos (v : ℕ) (vc : v ∈ C) : 1 ≤ (outN D C v).card := by
    have cover : outN D V v ⊆ outN D C v∪N := by
      intro y yh
      rcases mem_union.mp (rows v vc yh) with yc | yn
      · exact mem_union_left _ (mem_outN.mpr ⟨yc,(mem_outN.mp yh).2⟩)
      · exact mem_union_right _ yn
    have bound := (degree v (cv vc)).trans ((card_le_card cover).trans (card_union_le _ _))
    omega
  have csmall := card_le_card cw
  have count := ExtStrictCoreDonors.strict_core_donors (by omega : 1 ≤ q) (free.mono_set cv)
    (card_pos.mp (by omega)) pos (csmall.trans size)
  change 2*q+2 ≤ C.card+G.card at count
  have cut := card_sdiff_add_card_eq_card (gc.trans cw)
  rw [pw]
  apply donor_access_with_radius free degree rq (by omega) live s2 small av wv nv
    aw (gc.trans cw) (by omega) three
  · intro x xa y yh
    have loc := puncture_step (k := m+1) free hu (by omega) xa yh
    exact pw ▸ loc
  · intro x xw y yh
    have loc := puncture_step (k := m+2) free hu (by omega) (pw.symm ▸ (mem_union_right A xw)) yh
    exact pn ▸ loc
  · intro x xg z zn
    have oneHead : (outN D C x).card=1 := (mem_filter.mp xg).2
    by_contra no
    have cover : outN D V x ⊆ outN D C x∪N.erase z := by
      intro y yh
      rcases mem_union.mp (rows x (gc xg) yh) with yc | yn
      · exact mem_union_left _ (mem_outN.mpr ⟨yc,(mem_outN.mp yh).2⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun eq => no (eq ▸ (mem_outN.mp yh).2),yn⟩)
    have bound := (degree x (cv (gc xg))).trans ((card_le_card cover).trans (card_union_le _ _))
    rw [card_erase_of_mem zn,oneHead] at bound
    have := card_pos.mpr (show N.Nonempty from ⟨z,zn⟩)
    omega

/-- The small two-shell specialization obtains properness from degree four. -/
theorem two_shell_access {D : CH.Digraph} {V : Finset ℕ} {u q r a t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r5 : 5 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card = r + a)
    (three : (bfs D V u 3).card < r) (size : r + a ≤ 2 * q) (four : r + (a + 4) * 4 ≤ q * 4)
    (exceptions : 2 * (r + a) ≤ 2 * q+2+t) (live : 1 ≤ r - t) (small : r ≤ 2 * (r - t)) :
    ∀ x ∈ puncture D V u 2, ∀ z ∈ bfs D V u 3, ∃ l ≤ t+3, Walk D V x z l := by
  have pa : (puncture D V u 1).card=r := by simpa [puncture] using one
  have pre : (Tl D V (bfs D V u) 2).card<(bfs D V u 2).card := by
    apply ExtReturnShield.proper_at_four (a := 0) free hu degree r5 rq (by omega)
    · change r ≤ (bfs D V u 2).card; omega
    · change (puncture D V u 1).card+((bfs D V u 2).card+4-r)*4 ≤ q*4
      rw [pa,two,show r+a+4-r=a+4 by omega]; exact four
  exact shifted_access (m := 0) (s := 2) free hu degree rq (by omega) pre three
    (two.le.trans size) (by simp only [Nat.zero_add,two]; exact exceptions) live (by decide)
    (Or.inl (by simpa only [Nat.zero_add,pa] using small))

/-- If the whole prefix reaches every head of its successor in time, it
can be deleted without charging any retained row. -/
theorem whole_prefix_floor {D : CH.Digraph} {V : Finset ℕ} {u q r m k t d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (mk : m < k) (kq : k + 2 ≤ q) (time : k + t + 1 ≤ q + m)
    (access : ∀ x ∈ puncture D V u m, ∀ z ∈ bfs D V u (m + 1), ∃ l ≤ t, Walk D V x z l)
    (dr : d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (ns : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hs : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (price : (puncture D V u k).card - (puncture D V u m).card + h + h*(d - (e + 1))+
      ((bfs D V u (k + 1)).card - q) ≤ q * d) : r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let H := puncture D V u m
  have inside : H ⊆ puncture D V u k := by
    intro x xh
    obtain ⟨j,jm,xj⟩ := mem_biUnion.mp xh
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp jm).1,(mem_Icc.mp jm).2.trans mk.le⟩,xj⟩
  have hv : H ⊆ V := by
    intro x xh
    obtain ⟨j,_,xj⟩ := mem_biUnion.mp xh
    exact bfs_sub hu j xj
  have source (j : ℕ) (jm : m+1 ≤ j) :
      ∀ v ∈ bfs D V u j, ∃ z ∈ bfs D V u (m+1), Walk D V z v (j-(m+1)) := by
    induction j, jm using Nat.le_induction with
    | base => exact fun v vm => ⟨v,vm,by simpa using (Walk.refl v : Walk D V v v 0)⟩
    | succ i im ih =>
      intro v vm
      obtain ⟨y,ym,link⟩ := ExtFlatTopTail.bfs_parent hu (by omega) vm
      obtain ⟨z,zn,path⟩ := ih y ym
      have extend := path.snoc (bfs_sub hu _ vm) link
      exact ⟨z,zn,by simpa only [show i+1-(m+1)=i-(m+1)+1 by omega] using extend⟩
  have blind {j v} (jm : m<j) (jk : j ≤ k+1) (vj : v ∈ bfs D V u j) : ∀ x ∈ H, D v x ≠ true := by
    intro x xh back
    obtain ⟨z,zn,path⟩ := source j (by omega) v vj
    obtain ⟨l,lt,road⟩ := access x xh z zn
    exact free x _ (by omega) (by omega) ((road.append path).snoc (hv xh) back)
  apply ExtRowWideDiscount.row_floor (H := H) free hu degree kq _ d1 h1 allow inside rfl
    (fun _ lo hi _ vj => blind (by omega) hi vj) ns hs fit ch price
  intro j j1 jk v vj outside
  have jm : m<j := by
    by_contra! early
    exact outside (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,early⟩,vj⟩)
  have empty : outN D H v=∅ := eq_empty_iff_forall_notMem.mpr (fun x xh =>
    blind jm (by omega) vj x (mem_outN.mp xh).1 (mem_outN.mp xh).2)
  simpa [empty] using dr

/-- Numeric two-shell return rule for a rise followed by a narrow layer. -/
theorem two_shell_discount {D : CH.Digraph} {V : Finset ℕ} {u q r a t k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r5 : 5 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card = r + a)
    (three : (bfs D V u 3).card < r) (size : r + a ≤ 2 * q) (four : r + (a + 4) * 4 ≤ q * 4)
    (exceptions : 2 * (r + a) ≤ 2 * q+2+t) (live : 1 ≤ r - t) (small : r ≤ 2 * (r - t))
    (k3 : 3 ≤ k) (kq : k + 2 ≤ q) (time : k + t + 2 ≤ q) (dr : d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (ns : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hs : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (price : (puncture D V u k).card - (2 * r + a) + h + h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  have access := two_shell_access free hu degree r5 rq one two three size four exceptions live small
  apply whole_prefix_floor (m := 2) (t := t+3) free hu degree (by omega) kq
    (by omega) access dr d1 h1 allow ns hs fit ch
  have first : (puncture D V u 1).card=r := by simpa [puncture] using one
  have second := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := 1)
  rw [show (1:ℕ)+1=2 by decide,first,two] at second
  rwa [show (puncture D V u 2).card=2*r+a by omega]

/-- Apply the whole-prefix discount at a free shell index. Raw BFS widths
certify properness, and the contracted prefix ball controls the access time. -/
theorem shifted_discount {D : CH.Digraph} {V : Finset ℕ} {u q r m t s k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (mk : m + 2 < k) (kq : k + 2 ≤ q)
    (proper : ExtTailVector.closureCap q r (puncture D V u m).card (bfs D V u (m + 1)).card
      (bfs D V u (m + 2)).card (ExtTailVector.certifiedDegrees q r) < (bfs D V u (m + 2)).card)
    (narrow : (bfs D V u (m + 3)).card < r) (size : (bfs D V u (m + 2)).card ≤ 2 * q)
    (exceptions : 2 * (bfs D V u (m + 2)).card ≤ 2 * q+2+t) (live : 1 ≤ r - t) (s2 : 2 ≤ s)
    (small : (puncture D V u (m + 1)).card ≤ 2 * (r - t) ∨ (8 ≤ r - t ∧ s ≤ 2 + (r - t) / 4 ∧
      (puncture D V u (m + 1)).card ≤ s * (r - t)))
    (time : k + t + s ≤ q + m) (dr : d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (ns : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hs : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (price : (puncture D V u k).card - (puncture D V u (m + 2)).card + h + h*(d - (e + 1))+
      ((bfs D V u (k + 1)).card - q) ≤ q * d) : r ≤ (bfs D V u (k+2)).card+e := by
  have pr := (ExtTailVector.certified_closure_cap (k := m) free hu (by omega) rq degree).trans_lt proper
  have access := shifted_access free hu degree rq (by omega) pr narrow size exceptions live s2 small
  exact whole_prefix_floor free hu degree mk kq (by omega) access dr d1 h1 allow ns hs fit ch price

#print axioms shifted_discount
#print axioms escape_ball
#print axioms shifted_access
#print axioms donor_access_with_radius
#print axioms donor_access
#print axioms two_shell_access
#print axioms whole_prefix_floor
#print axioms two_shell_discount
end LeanCH.BR.ExtEarlyDonor
