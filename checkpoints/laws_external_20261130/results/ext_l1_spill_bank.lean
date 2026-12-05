import checkpoints.laws_external_20261130.results.ext_l1_two_source_holes

namespace LeanCH.BR.ExtL1SpillBank
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtL1Geometry

/-- The path length is paid by non-seed vertices actually reached in the closure. -/
theorem close_seeds_paid {D : CH.Digraph} {V K S : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (kv : K ⊆ V) (sk : S ⊆ K) (fit : (K \ S).card ≤ q) :
    ∃ W, S ⊆ W ∧ W ⊆ K ∧ (∀ x ∈ W, ∀ y ∈ K, D x y=true → y ∈ W) ∧
      ∀ x ∈ W, ∃ z ∈ S, ∃ l ≤ (W \ S).card, Walk D V z x l := by
  classical
  let W := K.filter (fun x => ∃ z ∈ S, ∃ l, Walk D K z x l)
  let M := W \ S
  have wx : W ⊆ K := filter_subset _ _
  have sw : S ⊆ W := fun x xs => mem_filter.mpr ⟨sk xs,x,xs,0,.refl _⟩
  have closed (x : ℕ) (xm : x ∈ W) (y : ℕ) (yk : y ∈ K) (xy : D x y=true) : y ∈ W := by
    obtain ⟨_,z,zs,n,p⟩ := mem_filter.mp xm
    exact mem_filter.mpr ⟨yk,z,zs,n+1,p.snoc yk xy⟩
  have internal {x y n : ℕ} (p : Walk D K x y n) (xw : x ∈ W) : Walk D W x y n := by
    induction p with
    | refl x => exact .refl _
    | @step x z y n zk xz _ ih =>
      have zw := closed x xw z zk xz
      exact .step zw xz (ih zw)
  have mv : M ⊆ V := sdiff_subset.trans (wx.trans kv)
  have room : M.card ≤ q := (card_le_card (show M ⊆ K \ S from fun x h =>
    mem_sdiff.mpr ⟨wx (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)).trans fit
  obtain ⟨rank,order⟩ := exists_rank M (free.mono_set mv) room
  have dich {x y n : ℕ} (p : Walk D W x y n) (xk : x ∈ W) :
      (∃ z ∈ S, ∃ l ≤ (W \ S).card, Walk D V z y l) ∨ (x ∈ M ∧ ∃ l, Walk D M x y l) := by
    induction p with
    | refl x =>
      by_cases xs : x ∈ S
      · exact Or.inl ⟨x,xs,0,by omega,.refl _⟩
      exact Or.inr ⟨mem_sdiff.mpr ⟨xk,xs⟩,0,.refl _⟩
    | @step x z y n zk xz _ ih =>
      rcases ih zk with go | ⟨zm,l,path⟩
      · exact Or.inl go
      by_cases xs : x ∈ S
      · have room := ExtUniformFar.walk_rank order path zm
        have short := ExtUniformFar.above_card_lt (h := rank) zm
        exact Or.inl ⟨x,xs,l+1,by change l+1 ≤ M.card; omega,.step (mv zm) xz (path.mono mv)⟩
      exact Or.inr ⟨mem_sdiff.mpr ⟨xk,xs⟩,l+1,.step zm xz path⟩
  refine ⟨W,sw,wx,closed,?_⟩
  intro x xm
  obtain ⟨_,z,zs,n,p⟩ := mem_filter.mp xm
  exact (dich (internal p (sw zs)) (sw zs)).resolve_right (fun h => (mem_sdiff.mp h.1).2 zs)

/-- A seed set missing at most m points of K generates a forward-closed
part of K. Each reached point has a seed at distance at most m. -/
theorem close_seeds {D : CH.Digraph} {V K S : Finset ℕ} {q m : ℕ}
    (free : QFree D V q) (kv : K ⊆ V) (sk : S ⊆ K) (holes : (K \ S).card ≤ m) (fit : m ≤ q) :
    ∃ W, S ⊆ W ∧ W ⊆ K ∧ (∀ x ∈ W, ∀ y ∈ K, D x y=true → y ∈ W) ∧
      ∀ x ∈ W, ∃ z ∈ S, ∃ l ≤ m, Walk D V z x l := by
  classical
  obtain ⟨W,sw,wk,closed,paths⟩ := close_seeds_paid free kv sk (holes.trans fit)
  have cost := (card_le_card (show W \ S ⊆ K \ S from fun x h =>
    mem_sdiff.mpr ⟨wk (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)).trans holes
  refine ⟨W,sw,wk,closed,?_⟩
  intro x xw
  obtain ⟨z,zs,l,le,go⟩ := paths x xw
  exact ⟨z,zs,l,le.trans cost,go⟩

/-- A pair of separated positions forbids a cycle head at any common
destination of short (possibly unequal) walks. -/
theorem pair_blind {D : CH.Digraph} {V C : Finset ℕ} {q g d i j x : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (ig : i < g) (jg : j < g) (ij : i < j)
    (gap : g - q + d ≤ j - i) (wrap : j - i + (g - q + d) ≤ g) (fit : d + 1 ≤ q)
    (pi : ∃ l ≤ d, Walk D V (F i) x l) (pj : ∃ l ≤ d, Walk D V (F j) x l) :
    ∀ y ∈ C, D x y ≠ true := by
  intro y yc xy
  obtain ⟨k,kg,rfl⟩ := c.rep yc
  obtain ⟨a,ad,pa⟩ := pi
  obtain ⟨b,bd,pb⟩ := pj
  have on := ClaudeLawS22.memF (by have := c.long; omega : 1 ≤ g) c.per c.arc k
  obtain ⟨u,u1,ua,ui⟩ := ClaudeLawS22.win c.free c.per c.arc ig kg (by omega) (by omega) (pa.snoc on xy)
  obtain ⟨v,v1,vb,vj⟩ := ClaudeLawS22.win c.free c.per c.arc jg kg (by omega) (by omega) (pb.snoc on xy)
  have gq := c.long
  rcases ui with h | h <;> rcases vj with k | k <;> omega

/-- Two separated sources cover X except for a small common set of
omissions. A sink of the reached part then pays a full row into E. The
second closure yields a mixed-degree block and invokes lc_short. -/
theorem mixed_spill_paid {D : CH.Digraph} {V C X E T S : Finset ℕ}
    {q g r m n u : ℕ} {F : ℕ → ℕ} (c : Circuit D V C q g F)
    (xv : X ⊆ V) (ev : E ⊆ V) (sc : S ⊆ C) (xq : X.card ≤ q) (eq : E.card ≤ q)
    (order : X.card + E.card + 1 ≤ q + r) (r1 : 1 ≤ r) (en : E.card ≤ r + n)
    (low : T.card < r) (nonempty : 2 * m < X.card)
    (holes : ∀ a ∈ S, (X \ outN D X a).card ≤ m)
    (highX : ∀ a ∈ X, r ≤ (outN D V a).card ∧ outN D V a ⊆ (X ∪ E) ∪ C)
    (highE : ∀ a ∈ E, r ≤ (outN D V a).card ∧ outN D V a ⊆ ((X ∪ E) ∪ T) ∪ C)
    (price : 2 + 2 * m+n ≤ u) (clock : u + 1 ≤ q)
    (many : g - q + u < S.card) (spacing : 2 * (g - q + u) ≤ g) : False := by
  classical
  let I := (range g).filter (fun i => F i ∈ S)
  have cover : S ⊆ I.image F := by
    intro x xs
    obtain ⟨i,ig,rfl⟩ := c.rep (sc xs)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ig,xs⟩,rfl⟩
  obtain ⟨i,ii,j,ji,ij,di,dj⟩ := gap_pair (I := I) (filter_subset _ _)
    (many.trans_le ((card_le_card cover).trans card_image_le)) spacing (by omega)
  have ig := mem_range.mp (mem_filter.mp ii).1
  have jg := mem_range.mp (mem_filter.mp ji).1
  let N := (X \ outN D X (F i)) ∪ (X \ outN D X (F j))
  let S0 := X \ N
  have sn : S0 ⊆ X := sdiff_subset
  have nx : N ⊆ X := union_subset sdiff_subset sdiff_subset
  have nsmall : N.card ≤ 2*m :=
    (card_union_le _ _).trans (by have a := holes _ (mem_filter.mp ii).2; have b := holes _ (mem_filter.mp ji).2; omega)
  have sx : X \ S0=N := Finset.sdiff_sdiff_eq_self nx
  have s0ne : S0.Nonempty := by
    have parts := card_sdiff_add_card_eq_card nx
    exact card_pos.mp (by omega : 0 < (X \ N).card)
  have seed (z : ℕ) (zs : z ∈ S0) : Walk D V (F i) z 1 ∧ Walk D V (F j) z 1 := by
    obtain ⟨zx,zn⟩ := mem_sdiff.mp zs
    have si : z ∈ outN D X (F i) := by
      by_contra no; exact zn (mem_union_left _ (mem_sdiff.mpr ⟨zx,no⟩))
    have sj : z ∈ outN D X (F j) := by
      by_contra no; exact zn (mem_union_right _ (mem_sdiff.mpr ⟨zx,no⟩))
    exact ⟨.step (xv zx) (mem_outN.mp si).2 (.refl _),.step (xv zx) (mem_outN.mp sj).2 (.refl _)⟩
  obtain ⟨W0,s0w,wx,closedX,reachX⟩ := close_seeds_paid c.free xv sn (by rw [sx]; omega)
  have part : (X \ W0).card+(W0 \ S0).card ≤ 2*m := by
    have a := card_sdiff_add_card_eq_card wx
    have b := card_sdiff_add_card_eq_card s0w
    have d := card_sdiff_add_card_eq_card sn
    rw [sx] at d
    omega
  obtain ⟨z,zw,dead⟩ := exists_sink (c.free.mono_set (wx.trans xv)) (s0ne.mono s0w)
    ((card_le_card wx).trans xq)
  obtain ⟨y,ys,l,lw,p⟩ := reachX z zw
  have az := (seed y ys).1.append p
  have bz := (seed y ys).2.append p
  have miss := pair_blind c ig jg ij di dj clock ⟨_,by omega,az⟩ ⟨_,by omega,bz⟩
  let E0 := outN D V z
  have ee : E0 ⊆ E := by
    intro w wo
    have edge := (mem_outN.mp wo).2
    rcases mem_union.mp ((highX z (wx zw)).2 wo) with xe | wc
    · exact (mem_union.mp xe).resolve_left (fun bx => dead w (closedX z zw w bx edge) edge)
    exact (miss w wc edge).elim
  have emerge : (E \ E0).card ≤ n := by
    have count := card_sdiff_add_card_eq_card ee
    have high := (highX z (wx zw)).1
    change r ≤ E0.card at high
    omega
  let seeds := W0 ∪ E0
  let K := X ∪ E
  have remaining : (K \ seeds).card ≤ (X \ W0).card+n := by
    have sub : K \ seeds ⊆ (X \ W0) ∪ (E \ E0) := by
      intro w wm
      obtain ⟨wk,notS⟩ := mem_sdiff.mp wm
      rcases mem_union.mp wk with xx | ex
      · exact mem_union_left _ (mem_sdiff.mpr ⟨xx,fun h => notS (mem_union_left _ h)⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨ex,fun h => notS (mem_union_right _ h)⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    omega
  have kv := union_subset xv ev
  obtain ⟨W,sW,wK,closed,reached⟩ := close_seeds c.free kv (union_subset_union wx ee) remaining (by omega)
  have noC (a : ℕ) (aw : a ∈ W) : ∀ y ∈ C, D a y ≠ true := by
    obtain ⟨w,ws,k,kb,go⟩ := reached a aw
    rcases mem_union.mp ws with old | fresh
    · obtain ⟨v,vs,h,hb,step⟩ := reachX w old
      exact pair_blind c ig jg ij di dj clock ⟨_,by omega,((seed v vs).1.append step).append go⟩
        ⟨_,by omega,((seed v vs).2.append step).append go⟩
    have pair := mem_outN.mp fresh
    exact pair_blind c ig jg ij di dj clock ⟨_,by omega,(az.snoc pair.1 pair.2).append go⟩
      ⟨_,by omega,(bz.snoc pair.1 pair.2).append go⟩
  let A' := W ∩ X
  let B' := W \ X
  have dis : Disjoint A' B' := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
  have both : A' ∪ B'=W := by ext x; simp [A',B']; tauto
  have high (a : ℕ) (am : a ∈ A') : r ≤ (outN D W a).card := by
    apply (highX a (mem_inter.mp am).2).1.trans (card_le_card ?_)
    intro y yo
    have inK := (mem_union.mp ((highX a (mem_inter.mp am).2).2 yo)).resolve_right
      (fun yc => noC a (mem_inter.mp am).1 y yc (mem_outN.mp yo).2)
    exact mem_outN.mpr ⟨closed a (mem_inter.mp am).1 y inK (mem_outN.mp yo).2,(mem_outN.mp yo).2⟩
  have be : B' ⊆ E := fun _ m => (mem_union.mp (wK (mem_sdiff.mp m).1)).resolve_left (mem_sdiff.mp m).2
  have small (a : ℕ) (am : a ∈ B') : (outN D W a).Nonempty := by
    by_contra! empty
    have inc : outN D V a ⊆ T := by
      intro y yo
      have edge := (mem_outN.mp yo).2
      have place := (mem_union.mp ((highE a (be am)).2 yo)).resolve_right (fun yc => noC a (mem_sdiff.mp am).1 y yc edge)
      apply (mem_union.mp place).resolve_left
      intro yk
      have en : y ∈ outN D W a := mem_outN.mpr ⟨closed a (mem_sdiff.mp am).1 y yk edge,edge⟩
      rw [empty] at en
      exact notMem_empty _ en
    exact (Nat.not_le_of_gt low) ((highE a (be am)).1.trans (card_le_card inc))
  apply ExtUniformFar.lc_short (q := q) (r := r) dis (by rw [both]; exact c.free.mono_set (wK.trans kv))
    (by omega) r1 ((card_le_card be).trans eq) ?_ (by rw [both]; exact ((s0ne.mono s0w).mono subset_union_left).mono sW)
    (by rw [both]; exact high) (by rw [both]; exact small)
  have aX : A' ⊆ X := inter_subset_right
  have one := card_le_card aX
  have other := card_le_card be
  omega

theorem mixed_spill {D : CH.Digraph} {V C X E T S : Finset ℕ}
    {q g r m n u : ℕ} {F : ℕ → ℕ} (c : Circuit D V C q g F)
    (xv : X ⊆ V) (ev : E ⊆ V) (sc : S ⊆ C) (xq : X.card ≤ q) (eq : E.card ≤ q)
    (order : X.card + E.card + 1 ≤ q + r) (r1 : 1 ≤ r) (en : E.card ≤ r + n)
    (low : T.card < r) (nonempty : 2 * m < X.card)
    (holes : ∀ a ∈ S, (X \ outN D X a).card ≤ m)
    (highX : ∀ a ∈ X, r ≤ (outN D V a).card ∧ outN D V a ⊆ (X ∪ E) ∪ C)
    (highE : ∀ a ∈ E, r ≤ (outN D V a).card ∧ outN D V a ⊆ ((X ∪ E) ∪ T) ∪ C)
    (price : 2 + 4 * m+n ≤ u) (clock : u + 1 ≤ q)
    (many : g - q + u < S.card) (spacing : 2 * (g - q + u) ≤ g) : False := by
  exact mixed_spill_paid c xv ev sc xq eq order r1 en low nonempty holes highX highE (by omega) clock many spacing

#print axioms close_seeds_paid
#print axioms mixed_spill_paid
#print axioms close_seeds
#print axioms mixed_spill
end LeanCH.BR.ExtL1SpillBank
