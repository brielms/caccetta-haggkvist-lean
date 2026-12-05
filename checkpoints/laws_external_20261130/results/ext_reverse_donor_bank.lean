import checkpoints.laws_external_20261130.results.ext_early_donor_discount

namespace LeanCH.BR.ExtReverseDonor
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6

/-- Enlarge a bank one predecessor layer at a time. At the first small
layer every row outside sees at most its width into the enlarged bank. -/
theorem reverse_bank {D : CH.Digraph} {V U G N : Finset ℕ} {t s R : ℕ}
    (uv : U ⊆ V) (gu : G ⊆ U)
    (road : ∀ x ∈ G, ∀ z ∈ N, ∃ l ≤ t, Walk D V x z l)
    (room : U.card < G.card + R * (s + 1)) :
    ∃ H ⊆ U, G ⊆ H ∧ (∀ x ∈ H, ∀ z ∈ N, ∃ l ≤ t+R, Walk D V x z l) ∧
      ∀ v ∈ U, v ∉ H → (outN D H v).card ≤ s := by
  classical
  induction R generalizing G t with
  | zero => have := card_le_card gu; simp at room; omega
  | succ i ih =>
    let B := (U\G).filter (fun v => (outN D G v).Nonempty)
    let T := G∪B
    have bu : B ⊆ U := filter_subset _ _ |>.trans sdiff_subset
    have inc : G ⊆ T := subset_union_left
    have tu : T ⊆ U := union_subset gu bu
    have extend (x : ℕ) (xt : x ∈ T) (z : ℕ) (zn : z ∈ N) : ∃ l ≤ t+1, Walk D V x z l := by
      rcases mem_union.mp xt with xg | xb
      · obtain ⟨l,lt,path⟩ := road x xg z zn
        exact ⟨l,by omega,path⟩
      obtain ⟨y,yh⟩ := (mem_filter.mp xb).2
      obtain ⟨yg,xy⟩ := mem_outN.mp yh
      obtain ⟨l,lt,path⟩ := road y yg z zn
      exact ⟨l+1,by omega,.step (uv (gu yg)) xy path⟩
    by_cases small : B.card ≤ s
    · refine ⟨T,tu,inc,fun x xt z zn => ?_,?_⟩
      · obtain ⟨l,lt,path⟩ := extend x xt z zn
        exact ⟨l,by omega,path⟩
      intro v vu vt
      apply (card_le_card (t := B) ?_).trans small
      intro y yh
      rcases mem_union.mp (mem_outN.mp yh).1 with yg | yb
      · exact (vt (mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨vu,fun vg => vt (inc vg)⟩,⟨y,mem_outN.mpr ⟨yg,(mem_outN.mp yh).2⟩⟩⟩))).elim
      · exact yb
    · have sep : Disjoint G B := disjoint_left.mpr (fun x xg xb =>
        (mem_sdiff.mp (mem_filter.mp xb).1).2 xg)
      have tc : T.card=G.card+B.card := card_union_of_disjoint sep
      rw [Nat.succ_mul] at room
      obtain ⟨H,hu,th,paths,loss⟩ := ih tu extend (by omega)
      refine ⟨H,hu,inc.trans th,fun x xh z zn => ?_,loss⟩
      obtain ⟨l,lt,w⟩ := paths x xh z zn
      exact ⟨l,by omega,w⟩

/-- Lift a protected set in a single BFS shell through its previous shells.
One parent in each earlier positive shell adds a distinct bank vertex. -/
theorem add_ancestors {D : CH.Digraph} {V G N : Finset ℕ} {u m t : ℕ}
    (hu : u ∈ V) (gm : G ⊆ bfs D V u (m + 1)) (ne : G.Nonempty)
    (road : ∀ x ∈ G, ∀ z ∈ N, ∃ l ≤ t, Walk D V x z l) :
    ∃ B ⊆ puncture D V u (m+1), G.card+m ≤ B.card ∧
      ∀ x ∈ B, ∀ z ∈ N, ∃ l ≤ t+m, Walk D V x z l := by
  classical
  obtain ⟨g,gg⟩ := ne
  have back (i : ℕ) (y : ℕ) (yi : y ∈ bfs D V u (i+1)) :
      ∃ F ⊆ puncture D V u i, F.card=i ∧ ∀ x ∈ F, ∃ l ≤ i, Walk D V x y l := by
    induction i generalizing y with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨p,pm,edge⟩ := ExtFlatTopTail.bfs_parent hu (by omega) yi
      obtain ⟨F,fi,fc,path⟩ := ih p pm
      have pf : p ∉ F := by
        intro pF
        obtain ⟨j,jm,pj⟩ := mem_biUnion.mp (fi pF)
        exact disjoint_left.mp (bfs_disj j (i+1) (by have := (mem_Icc.mp jm).2; omega)) pj pm
      refine ⟨insert p F,?_,by simp [pf,fc],?_⟩
      · rw [puncture_succ]
        exact insert_subset (mem_union_right _ pm) (fi.trans subset_union_left)
      intro x xm
      rcases mem_insert.mp xm with rfl | xf
      · exact ⟨1,by omega,.step (bfs_sub hu _ yi) edge (.refl _)⟩
      obtain ⟨l,lt,w⟩ := path x xf
      exact ⟨l+1,by omega,w.snoc (bfs_sub hu _ yi) edge⟩
  obtain ⟨F,fi,fc,path⟩ := back m g (gm gg)
  have sep : Disjoint G F := disjoint_left.mpr (by
    intro y yg yf
    obtain ⟨j,jm,yj⟩ := mem_biUnion.mp (fi yf)
    exact disjoint_left.mp (bfs_disj j (m+1) (by have := (mem_Icc.mp jm).2; omega)) yj (gm yg))
  refine ⟨G∪F,?_,by rw [card_union_of_disjoint sep,fc],?_⟩
  · rw [puncture_succ]
    exact union_subset (gm.trans subset_union_right) (fi.trans subset_union_left)
  intro x xm z zn
  rcases mem_union.mp xm with xg | xf
  · obtain ⟨l,lt,w⟩ := road x xg z zn
    exact ⟨l,by omega,w⟩
  obtain ⟨l,lt,w⟩ := path x xf
  obtain ⟨j,jt,v⟩ := road g gg z zn
  exact ⟨l+j,by omega,w.append v⟩

/-- Price a fan into the next shell using its geodesic ancestors and a
small reverse-boundary layer within the available girth budget. -/
theorem bank_floor {D : CH.Digraph} {V G : Finset ℕ} {u q r m k a t R d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (mk : m + 1 < k) (kq : k + 2 ≤ q)
    (gm : G ⊆ bfs D V u (m + 1)) (size : a ≤ G.card) (positive : 1 ≤ a)
    (road : ∀ x ∈ G, ∀ z ∈ bfs D V u (m + 2), ∃ l ≤ t, Walk D V x z l)
    (room : (puncture D V u (m + 1)).card < a + m+R*(r - d + 1))
    (time : k + (t + m + R) + 1 ≤ q + (m + 1))
    (dr : d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (ns : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hs : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (price : (puncture D V u k).card - (a + m) + h + h*(d - (e + 1))+
      ((bfs D V u (k + 1)).card - q) ≤ q * d) : r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let U := puncture D V u (m+1)
  have uv : U ⊆ V := by
    intro x xm
    obtain ⟨j,_,xj⟩ := mem_biUnion.mp xm
    exact bfs_sub hu j xj
  obtain ⟨B,bu,bc,paths⟩ := add_ancestors hu gm (card_pos.mp (by omega)) road
  change U.card<a+m+R*(r-d+1) at room
  obtain ⟨H,hU,bh,reach,loss⟩ := reverse_bank uv bu paths (by omega : U.card<B.card+R*(r-d+1))
  have hc := card_le_card bh
  have inside : H ⊆ puncture D V u k := by
    intro x xh
    obtain ⟨j,jm,xj⟩ := mem_biUnion.mp (hU xh)
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp jm).1,(mem_Icc.mp jm).2.trans mk.le⟩,xj⟩
  have source (j : ℕ) (jm : m+2 ≤ j) :
      ∀ v ∈ bfs D V u j, ∃ z ∈ bfs D V u (m+2), Walk D V z v (j-(m+2)) := by
    induction j, jm using Nat.le_induction with
    | base => exact fun v vm => ⟨v,vm,by simpa using (Walk.refl (D := D) (W := V) v)⟩
    | succ j jm ih =>
      intro v vm
      obtain ⟨y,ym,edge⟩ := ExtFlatTopTail.bfs_parent hu (by omega) vm
      obtain ⟨z,zn,w⟩ := ih y ym
      exact ⟨z,zn,by simpa only [show j+1-(m+2)=j-(m+2)+1 by omega] using w.snoc (bfs_sub hu _ vm) edge⟩
  have blind {j v} (jm : m+2 ≤ j) (jk : j ≤ k+1) (vm : v ∈ bfs D V u j) :
      ∀ x ∈ H, D v x ≠ true := by
    intro x xh edge
    obtain ⟨z,zn,w⟩ := source j jm v vm
    obtain ⟨l,lt,path⟩ := reach x xh z zn
    exact free x _ (by omega) (by omega) ((path.append w).snoc (uv (hU xh)) edge)
  apply ExtRowWideDiscount.row_floor (H := H) free hu degree kq _ d1 h1 allow inside rfl
    (fun _ lo hi _ vm => blind (by omega) hi vm) ns hs fit ch (by omega)
  intro j j1 jk v vm vh
  by_cases early : j ≤ m+1
  · have bound := loss v (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,early⟩,vm⟩) vh
    omega
  have empty : outN D H v=∅ := eq_empty_iff_forall_notMem.mpr (fun x xh =>
    blind (by omega) (by omega) vm x (mem_outN.mp xh).1 (mem_outN.mp xh).2)
  simpa [empty] using dr

#print axioms bank_floor
#print axioms reverse_bank
#print axioms add_ancestors

/-- A row with a prefix head seeds a positive terminal slice. Once the
unretained shell has order at most q, newly added sinks lose no heads. -/
private theorem seed_slice {D : CH.Digraph} {W P : Finset ℕ} {q x : ℕ}
    (free : QFree D W q) (cap : W.card ≤ q + 1) (xw : x ∈ W)
    (exit : (outN D P x).Nonempty) (pos : ∀ v ∈ W, (outN D (P ∪ W) v).Nonempty)
    (h : ℕ) (fit : h + 1 ≤ W.card) :
    ∃ S ⊆ W, S.card=h+1 ∧ (∀ v ∈ S, (outN D (P∪S) v).Nonempty) ∧
      ∀ v ∈ S, v ≠ x → outN D (P∪W) v ⊆ outN D (P∪S) v := by
  classical
  induction h with
  | zero =>
    refine ⟨{x},singleton_subset_iff.mpr xw,by simp,?_,?_⟩
    · intro v vm
      obtain rfl := mem_singleton.mp vm
      obtain ⟨z,zm⟩ := exit
      exact ⟨z,mem_outN.mpr ⟨mem_union_left _ (mem_outN.mp zm).1,(mem_outN.mp zm).2⟩⟩
    intro v vm ne
    exact (ne (mem_singleton.mp vm)).elim
  | succ h ih =>
    obtain ⟨S,sw,sc,sp,full⟩ := ih (by omega)
    have part := card_sdiff_add_card_eq_card sw
    obtain ⟨y,yr,sink⟩ := exists_sink (free.mono_set (show W \ S ⊆ W from sdiff_subset))
      (card_pos.mp (by omega)) (by omega)
    have yw := (mem_sdiff.mp yr).1
    let T := insert y S
    have inc : P∪S ⊆ P∪T := union_subset subset_union_left ((subset_insert _ _).trans subset_union_right)
    have up {v} : outN D (P∪S) v ⊆ outN D (P∪T) v := by
      intro z zm; exact mem_outN.mpr ⟨inc (mem_outN.mp zm).1,(mem_outN.mp zm).2⟩
    have row : outN D (P∪W) y ⊆ outN D (P∪T) y := by
      intro z zm
      obtain ⟨zp,edge⟩ := mem_outN.mp zm
      rcases mem_union.mp zp with zp | zw
      · exact mem_outN.mpr ⟨mem_union_left _ zp,edge⟩
      have zs : z ∈ S := by
        by_contra no
        exact sink z (mem_sdiff.mpr ⟨zw,no⟩) edge
      exact mem_outN.mpr ⟨mem_union_right _ (mem_insert_of_mem zs),edge⟩
    refine ⟨T,insert_subset yw sw,by simp [T,(mem_sdiff.mp yr).2,sc],?_,?_⟩
    · intro v vm
      rcases mem_insert.mp vm with rfl | vs
      · exact (pos _ yw).mono row
      · exact (sp v vs).mono up
    intro v vm ne
    rcases mem_insert.mp vm with rfl | vs
    · exact row
    · exact (full v vs ne).trans up

/-- A deficiency cut forces many rows which see all of the narrow successor.
The single exceptional seed accounts for one extra unit in the price. -/
theorem donor_count {D : CH.Digraph} {V : Finset ℕ} {u q r m b f a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (mq : m + 2 ≤ q) (cap : (bfs D V u (m + 1)).card ≤ q + 1)
    (narrow : (bfs D V u (m + 2)).card < r) (b2 : 2 ≤ b) (f1 : 1 ≤ f)
    (aw : a ≤ (bfs D V u (m + 1)).card) (fw : f ≤ (bfs D V u (m + 1)).card)
    (fit : (bfs D V u (m + 1)).card + b ≤ r + f) (br : b ≤ r)
    (ch : ExtRowInduction.CHdegAt q b)
    (price : (puncture D V u m).card + f + f*(b - 2) + a ≤ q * b) :
    ∃ G ⊆ bfs D V u (m+1), a ≤ G.card ∧
      ∀ x ∈ G, ∀ z ∈ bfs D V u (m+2), D x z=true := by
  classical
  let P := puncture D V u m
  let W := bfs D V u (m+1)
  let N := bfs D V u (m+2)
  let G := W.filter fun v => (outN D (P∪W) v).card ≤ 1
  have gw : G ⊆ W := filter_subset _ _
  have wv : W ⊆ V := bfs_sub hu _
  have wn : W.Nonempty := card_pos.mp (by change f ≤ W.card at fw; omega)
  have loc {v} (vw : v ∈ W) : outN D V v ⊆ (P∪W)∪N := by
    intro z zh
    have vp : v ∈ puncture D V u (m+1) := by rw [puncture_succ]; exact mem_union_right _ vw
    have step := puncture_step (k := m+1) free hu mq vp zh
    rwa [puncture_succ (k := m+1),puncture_succ (k := m)] at step
  have cover {v} (vw : v ∈ W) : outN D V v ⊆ outN D (P∪W) v ∪ N := by
    intro z zh
    rcases mem_union.mp (loc vw zh) with old | fresh
    · exact mem_union_left _ (mem_outN.mpr ⟨old,(mem_outN.mp zh).2⟩)
    · exact mem_union_right _ fresh
  have pos {v} (vw : v ∈ W) : (outN D (P∪W) v).Nonempty := by
    have bound := (deg v (wv vw)).trans ((card_le_card (cover vw)).trans (card_union_le _ _))
    change N.card<r at narrow
    exact card_pos.mp (by omega)
  refine ⟨G,gw,?_,?_⟩
  · change W.card ≤ q+1 at cap
    change f ≤ W.card at fw
    change a ≤ W.card at aw
    by_cases seed : ∃ x ∈ W, (outN D P x).Nonempty
    · obtain ⟨x,xw,xp⟩ := seed
      obtain ⟨S,sw,sc₀,sp,full⟩ := seed_slice (free.mono_set wv) cap xw xp (fun _ vw => pos vw)
        (f-1) (by omega)
      have sc : S.card=f := by omega
      have lower := ExtNextReturn.cut_cost (H := ∅) (p := 0) free hu deg mq
        (d := b) (by intro j j1 jl v vm vn; simpa [outN] using br) (by omega) f1
        (empty_subset _) rfl (by simp) S sw sc fit ch
        (fun z zs => by simpa [P] using card_pos.mpr (sp z zs))
      simp only [Nat.sub_zero,sdiff_empty] at lower
      change q*b<P.card+f+∑ z ∈ S, (b-(outN D (P∪S) z).card) at lower
      by_contra! few
      let I := insert x G
      have bound (z : ℕ) (zs : z ∈ S) :
          b-(outN D (P∪S) z).card ≤ b-2+(if z ∈ I then 1 else 0) := by
        have one := card_pos.mpr (sp z zs)
        split
        · omega
        next no =>
          have ne : z ≠ x := fun eq => no (eq ▸ mem_insert_self _ _)
          have zg : z ∉ G := fun yes => no (mem_insert_of_mem yes)
          have two : 2 ≤ (outN D (P∪W) z).card := by
            by_contra! low
            exact zg (mem_filter.mpr ⟨sw zs,by omega⟩)
          have le := card_le_card (full z zs ne)
          omega
      have count : (∑ z ∈ S, if z ∈ I then 1 else 0) ≤ G.card+1 := by
        rw [←card_filter]
        exact (card_le_card (show S.filter (fun z => z ∈ I) ⊆ I from fun _ hz => (mem_filter.mp hz).2)).trans
          (card_insert_le _ _)
      have total := sum_le_sum bound
      rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),sc] at total
      change P.card+f+f*(b-2)+a ≤ q*b at price
      omega
    · have no (v : ℕ) (vw : v ∈ W) : outN D (P∪W) v=outN D W v := by
        ext z
        simp only [mem_outN,mem_union]
        constructor
        · rintro ⟨p|w,edge⟩
          · exact (seed ⟨v,vw,z,mem_outN.mpr ⟨p,edge⟩⟩).elim
          · exact ⟨w,edge⟩
        · exact fun ⟨w,edge⟩ => ⟨Or.inr w,edge⟩
      have live (v : ℕ) (vw : v ∈ W) : 1 ≤ (outN D W v).card := by
        rw [←no v vw]; exact card_pos.mpr (pos vw)
      have bound := ExtStrictCoreDonors.strict_core_donors (by omega) (free.mono_set wv) wn live (by omega)
      have inside : W.filter (fun v => (outN D W v).card=1) ⊆ G := by
        intro z hz
        obtain ⟨zw,one⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨zw,by rw [no z zw,one]⟩
      have := card_le_card inside
      omega
  intro v vg z zn
  by_contra miss
  have inc : outN D V v ⊆ outN D (P∪W) v ∪ N.erase z := by
    intro y yh
    rcases mem_union.mp (cover (gw vg) yh) with old | fresh
    · exact mem_union_left _ old
    · exact mem_union_right _ (mem_erase.mpr ⟨fun eq => miss (eq ▸ (mem_outN.mp yh).2),fresh⟩)
  have le := (deg v (wv (gw vg))).trans ((card_le_card inc).trans (card_union_le _ _))
  rw [card_erase_of_mem zn] at le
  change r ≤ (outN D (P∪W) v).card+(N.card-1) at le
  have one := (mem_filter.mp vg).2
  have := card_pos.mpr (show N.Nonempty from ⟨z,zn⟩)
  change N.card<r at narrow
  omega

#print axioms donor_count
end LeanCH.BR.ExtReverseDonor
