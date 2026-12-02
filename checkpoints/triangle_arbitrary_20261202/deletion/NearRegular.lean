import checkpoints.triangle_arbitrary_20261202.cofinal.LexPower

namespace LeanCH.BR.NearRegular
open Finset BRq2 LexPower ClosedNeighborhoodRepair CofinalDegrees

/-- The incoming row uses the original bounded labels. -/
def parents (G : CH.Digraph) (n a : ℕ) := (range n).filter fun b => G b a=true

private theorem circulant_parents {q s a : ℕ} (qp : 0<q) (ha : a<q*s+1) :
    (parents (ClosedNeighborhoodRepair.graph q s) (q*s+1) a).card=s := by
  let N := q*s+1
  have large : s<N := by dsimp [N]; nlinarith
  have np : 0<N := by omega
  let pred := fun j => (a+N-j)%N
  have step (j : ℕ) (hj : j∈Icc 1 s) : (pred j+j)%N=a := by
    have cap := (mem_Icc.mp hj).2
    dsimp [pred]
    rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  have inj := fun (u : ℕ) (hu : u∈Icc 1 s) (v : ℕ) (hv : v∈Icc 1 s) (eq : pred u=pred v) => by
    have h : Nat.ModEq N (pred u+u) (pred u+v) := (step u hu).trans (eq ▸ step v hv).symm
    have ret := h.add_left_cancel' (pred u)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((mem_Icc.mp hu).2.trans_lt large),
      Nat.mod_eq_of_lt ((mem_Icc.mp hv).2.trans_lt large)] using ret
  have all : parents (ClosedNeighborhoodRepair.graph q s) N a=(Icc 1 s).image pred := by
    ext b
    constructor
    · intro hb
      obtain ⟨bn,arc⟩ := mem_filter.mp hb
      obtain ⟨j,hj,edge⟩ := mem_image.mp (of_decide_eq_true arc).2
      have h : Nat.ModEq N (pred j+j) (b+j) := (step j hj).trans edge.symm
      have ret := h.add_right_cancel' j
      have bp := mem_range.mp bn
      have bound : pred j<N := Nat.mod_lt _ np
      have same : pred j=b := by
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt bp] using ret
      exact mem_image.mpr ⟨j,hj,same⟩
    · intro hb
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ np),decide_eq_true ⟨Nat.mod_lt _ np,
        mem_image.mpr ⟨j,hj,step j hj⟩⟩⟩
  rw [all,card_image_iff.mpr inj]
  simp

private theorem full_cells {m : ℕ} (mp : 0<m) (S : Finset ℕ) :
    (((S ×ˢ range m).image (fun z => z.1*m+z.2))).card=S.card*m := by
  rw [card_image_iff.mpr,card_product,card_range]
  intro x hx y hy eq
  have xb := mem_range.mp (mem_product.mp hx).2
  have yb := mem_range.mp (mem_product.mp hy).2
  have quot (u i : ℕ) (b : i<m) : (u*m+i)/m=u := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ mp,Nat.div_eq_of_lt b,zero_add]
  exact Prod.ext ((quot _ _ xb).symm.trans ((congrArg (fun z => z/m) eq).trans (quot _ _ yb)))
    (by simpa [Nat.add_mod,Nat.mod_eq_of_lt xb,Nat.mod_eq_of_lt yb] using congrArg (fun z => z%m) eq)

/-- Counting all outer parent blocks gives both sides of the indegree band,
regardless of how the fibre digraph distributes its incoming edges. -/
theorem product_parent_band {G H : CH.Digraph} {N m a : ℕ} (mp : 0<m) (ha : a<N*m)
    (loops : CH.Loopless G N) :
    let s := (parents G N (a/m)).card
    s*m ≤ (parents (product G H m) (N*m) a).card ∧
      (parents (product G H m) (N*m) a).card ≤ (s+1)*m := by
  let S := parents G N (a/m)
  let lift (B : Finset ℕ) := (B ×ˢ range m).image (fun z => z.1*m+z.2)
  have an := (Nat.div_lt_iff_lt_mul mp).mpr ha
  have other : a/m∉S := by simp [S,parents,loops _ an]
  have sub : lift S⊆parents (product G H m) (N*m) a := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨head,zb⟩ := mem_product.mp hz
    have zlt := mem_range.mp zb
    have div : (z.1*m+z.2)/m=z.1 := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ mp,Nat.div_eq_of_lt zlt,zero_add]
    have ne : z.1≠a/m := fun eq => other (eq ▸ head)
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul mp).mp (by rw [div]; exact mem_range.mp (mem_filter.mp head).1)),
      by simpa only [product,div,ite_eq_right ne] using (mem_filter.mp head).2⟩
  have cover : parents (product G H m) (N*m) a ⊆ lift (insert (a/m) S) := by
    intro b hb
    obtain ⟨bn,arc⟩ := mem_filter.mp hb
    refine mem_image.mpr ⟨(b/m,b%m),mem_product.mpr ⟨?_,mem_range.mpr (Nat.mod_lt _ mp)⟩,?_⟩
    · by_cases eq : b/m=a/m
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul mp).mpr
          (mem_range.mp bn)),by simpa only [product,ite_eq_right eq] using arc⟩)
    · exact Nat.div_add_mod' b m
  have below := card_le_card sub
  have above := card_le_card cover
  dsimp only [lift] at below above
  rw [full_cells mp] at below
  rw [full_cells mp,card_insert_of_notMem other] at above
  exact ⟨below,above⟩

private theorem regular_fibre {q n d : ℕ} (bad : Bad q n d) :
    ∃ H : CH.Digraph, CH.Loopless H n ∧ CH.MinOutdegreeAtLeast H n d ∧ QFree H (range n) q ∧
      ∀ a<n, (BRq3.outN H (range n) a).card=d := by
  classical
  obtain ⟨G,loop,degree,safe⟩ := bad
  let R (a : ℕ) : Finset ℕ := if h : a<n then (degree a h).choose.toFinset else ∅
  let H : CH.Digraph := fun a b => decide (b∈R a)
  have spec (a : ℕ) (ha : a<n) := (degree a ha).choose_spec
  have sub {a b : ℕ} (e : H a b=true) : b<n ∧ G a b=true := by
    have mem : b∈R a := of_decide_eq_true e
    by_cases ha : a<n
    · exact (spec a ha).2.2 _ (by simpa [R,ha] using mem)
    · simp [R,ha] at mem
  have move {a b l : ℕ} (w : Walk H (range n) a b l) : Walk G (range n) a b l := by
    induction w with
    | refl => exact .refl _
    | step hv e _ ih => exact .step hv (sub e).2 ih
  have same (a : ℕ) : BRq3.outN H (range n) a=R a := by
    ext b
    exact ⟨fun h => of_decide_eq_true (BRq3.mem_outN.mp h).2,fun h =>
      BRq3.mem_outN.mpr ⟨mem_range.mpr (sub (decide_eq_true h)).1,decide_eq_true h⟩⟩
  have size (a : ℕ) (ha : a<n) : (R a).card=d := by
    simp only [R,dite_eq_left ha,List.toFinset_card_of_nodup (spec a ha).2.1,(spec a ha).1]
  refine ⟨H,?_,?_,fun a l hp hl w => safe a l hp hl (move w),fun a ha => same a ▸ size a ha⟩
  · intro a ha
    cases e : H a a with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true ((loop a ha).symm.trans (sub e).2))
  · intro a ha
    exact ⟨(R a).toList,by simp [size a ha],nodup_toList _,fun b hb =>
      ⟨(sub (decide_eq_true (mem_toList.mp hb))).1,decide_eq_true (mem_toList.mp hb)⟩⟩

private theorem product_row_upper {G H : CH.Digraph} {K n a : ℕ} (np : 0<n) :
    (BRq3.outN (product G H n) (range (K*n)) a).card ≤
      (BRq3.outN G (range K) (a/n)).card*n + (BRq3.outN H (range n) (a%n)).card := by
  let S := BRq3.outN G (range K) (a/n)
  let I := BRq3.outN H (range n) (a%n)
  let E := (S ×ˢ range n).image (fun z => z.1*n+z.2)
  have sub : BRq3.outN (product G H n) (range (K*n)) a ⊆ E ∪ I.image (fun j => (a/n)*n+j) := by
    intro b hb
    obtain ⟨bn,arc⟩ := BRq3.mem_outN.mp hb
    by_cases eq : a/n=b/n
    · exact mem_union_right _ (mem_image.mpr ⟨b%n,BRq3.mem_outN.mpr ⟨mem_range.mpr (Nat.mod_lt _ np),
        by simpa only [product,ite_eq_left eq] using arc⟩,by rw [eq]; exact Nat.div_add_mod' b n⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨(b/n,b%n),mem_product.mpr ⟨BRq3.mem_outN.mpr
        ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul np).mpr (mem_range.mp bn)),by simpa only [product,ite_eq_right eq] using arc⟩,
        mem_range.mpr (Nat.mod_lt _ np)⟩,Nat.div_add_mod' b n⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  exact h.trans (Nat.add_le_add (full_cells np S).le card_image_le)

/-- Any counterexample supplies arbitrarily high degrees D in the triangle
range with *every* indegree within a fixed constant of D. The original n
alone suffices as that constant. The argument works at every positive cutoff. -/
theorem bounded_spread_of_bad {q n d : ℕ} (qp : 0<q) (np : 0<n) (room : n≤q*d)
    (bad : Bad q n d) (B : ℕ) : ∃ D N, B≤D ∧ 0<N ∧ N≤q*D ∧ N+q*d=q*D+n ∧
    ∃ E : CH.Digraph, CH.Loopless E N ∧ CH.MinOutdegreeAtLeast E N D ∧
      QFree E (range N) q ∧ (∀ a<N, (BRq3.outN E (range N) a).card=D) ∧
      ∀ a<N, D≤(parents E N a).card+d ∧ (parents E N a).card≤D+n := by
  obtain ⟨H,hloop,hdeg,hfree,exactH⟩ := regular_fibre bad
  let G := ClosedNeighborhoodRepair.graph q B
  let K := q*B+1
  have free := ClosedNeighborhoodRepair.free q B
  have loops : CH.Loopless G K := by
    intro a ha
    cases h : G a a with
    | false => rfl
    | true => exact False.elim (free a 1 (by decide) qp (.step (mem_range.mpr ha) h (.refl a)))
  have floor : CH.MinOutdegreeAtLeast G K B := by
    intro a ha
    refine ⟨(heads q B a).toList,by simp [heads_card qp],nodup_toList _,?_⟩
    intro v hv
    have member := mem_toList.mp hv
    exact ⟨mem_range.mp (heads_subset q B a member),decide_eq_true ⟨ha,member⟩⟩
  refine ⟨B*n+d,K*n,by nlinarith, Nat.mul_pos (Nat.zero_lt_succ _) np,?_,?_,
    product G H n,?_,product_degree np loops floor hdeg,product_free np free hfree,?_,?_⟩
  · dsimp [K]; nlinarith only [room]
  · dsimp [K]; ring
  · intro a _
    simpa only [product,ite_true] using hloop (a%n) (Nat.mod_lt _ np)
  · intro a ha
    have lower := Compose.FloorSix.out_card (product_degree np loops floor hdeg) ha
    have upper := product_row_upper (G:=G) (H:=H) (K:=K) (a:=a) np
    have ao : a/n∈range K := mem_range.mpr ((Nat.div_lt_iff_lt_mul np).mpr ha)
    rw [show BRq3.outN G (range K) (a/n)=heads q B (a/n) from outN_heads ao,
      heads_card qp,exactH _ (Nat.mod_lt _ np)] at upper
    exact upper.antisymm lower
  · intro a ha
    have h := product_parent_band (H:=H) np ha loops
    have c : (parents G K (a/n)).card=B := circulant_parents qp ((Nat.div_lt_iff_lt_mul np).mpr ha)
    dsimp only at h
    rw [c] at h
    exact ⟨Nat.add_le_add_right h.1 _, h.2.trans (by rw [Nat.add_mul,one_mul]; omega)⟩

/-- It suffices to exclude graphs with any fixed additive indegree error at
all sufficiently high degrees. The threshold may depend on that error. -/
theorem of_eventual_bounded_spread {q : ℕ} (qp : 0<q)
    (eventual : ∀ C : ℕ, ∃ B : ℕ, ∀ D≥B, ∀ N, 0<N → N≤q*D → ∀ E : CH.Digraph,
      CH.Loopless E N → CH.MinOutdegreeAtLeast E N D → (∀ a<N, (BRq3.outN E (range N) a).card=D) →
      (∀ a<N, D≤(parents E N a).card+C ∧ (parents E N a).card≤D+C) →
      CH.HasDirectedCycleAtMost E N q) (d : ℕ) : Rung q d := by
  intro n np room H loop degree
  by_contra missing
  obtain ⟨B,close⟩ := eventual (n+d)
  obtain ⟨D,N,large,live,size,_,E,el,ed,ef,reg,band⟩ := bounded_spread_of_bad qp np room
    ⟨H,loop,degree,qfree_of_noShort loop missing⟩ B
  exact ShenReachTransition.no_cycle_of_free ef (close D large N live size E el ed reg (fun a ha => by
    have := band a ha; omega))

end LeanCH.BR.NearRegular

/-- info: 'LeanCH.BR.NearRegular.of_eventual_bounded_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.NearRegular.of_eventual_bounded_spread
