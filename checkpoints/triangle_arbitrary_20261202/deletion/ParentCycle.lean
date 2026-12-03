import checkpoints.triangle_arbitrary_20261202.deletion.BlockerRepair

namespace LeanCH.BR.TriangleDeletion
open Finset BRq2 BRq3 BR45

def soleParent (D : CH.Digraph) (P : Finset ℕ) (x c : ℕ) : Prop :=
  x∈P ∧ c∈P ∧ inN D P c={x}

/-- A root with a unique parent a admits a three-vertex reduction whenever
one vertex reaches every parent of a by arcs that are the target's unique
incoming arc within that parent set. The root of those paths may have any
number of parents of its own. -/
theorem parent_tree_reduction {D : CH.Digraph} {W : Finset ℕ} {b a r x : ℕ}
    (safe : QFree D W 3) (bw : b∈W) (unique : inN D W b={a})
    (rp : 0<r) (deg : ∀ v∈W, (outN D W v).card=r)
    (px : x∈inN D W a)
    (reach : ∀ c∈inN D W a, Relation.ReflTransGen (soleParent D (inN D W a)) x c) :
    ∃ c∈W\{b,a}, ∃ E : CH.Digraph, QFree E (W\{b,a,c}) 3 ∧
      ∀ v∈W\{b,a,c}, r-1≤(outN E (W\{b,a,c}) v).card := by
  classical
  let P := inN D W a
  have abq : a∈inN D W b := by rw [unique]; simp
  obtain ⟨aw,ab⟩ := mem_inN.mp abq
  have loop (x : ℕ) (xw : x∈W) : D x x=false := Bool.eq_false_iff.mpr (fun e =>
    safe x 1 (by decide) (by decide) (.step xw e (.refl x)))
  have di {x y : ℕ} (xw : x∈W) (yw : y∈W) (xy : D x y=true) (yx : D y x=true) : False :=
    safe x 2 (by decide) (by decide) (.step yw xy (.step xw yx (.refl x)))
  have ba : b≠a := by rintro rfl; rw [loop _ bw] at ab; contradiction
  have onlyA {x : ℕ} (xw : x∈W) (xb : D x b=true) : x=a := by
    have h := mem_inN.mpr (show x∈W ∧ D x b=true from ⟨xw,xb⟩)
    rw [unique] at h
    exact mem_singleton.mp h
  have eligible {x : ℕ} (h : x∈P) : x∈W\{b,a} := by
    obtain ⟨xw,xa⟩ := mem_inN.mp h
    refine mem_sdiff.mpr ⟨xw,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => by subst x; exact di bw aw xa ab, fun e => by subst x; rw [loop _ aw] at xa; contradiction⟩
  have apart : Disjoint (inN D W b) P := by
    rw [unique,disjoint_singleton_left]
    exact fun h => (mem_sdiff.mp (eligible h)).2 (by simp)
  have parentSet : (inN D W b ∪ inN D W a) \ {b,a} = P := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨either,off⟩ := mem_sdiff.mp hx
      rcases mem_union.mp either with ha|ha
      · rw [unique] at ha
        exact False.elim (off (mem_insert_of_mem ha))
      · exact ha
    · exact fun x hx => mem_sdiff.mpr ⟨mem_union_right _ hx,(mem_sdiff.mp (eligible hx)).2⟩
  by_contra fail
  have direct {c : ℕ} (cw : c∈W\{b,a}) (cap : Removable D W {b,a,c}) : False := by
    apply fail
    refine ⟨c,cw,D,safe.mono_set sdiff_subset,?_⟩
    exact survivor_degree (fun v hv => (deg v hv).ge) cap
  have cover {z : ℕ} (zu : z∈W\{b,a}) : ∃ c∈P, D c z=true := by
    by_contra! none
    have ne := (mem_sdiff.mp zu).2
    simp only [mem_insert,mem_singleton,not_or] at ne
    apply direct zu ((rooted_completion loop ba (Ne.symm ne.1) (Ne.symm ne.2)).mpr ⟨?_,?_⟩)
    · exact (disjoint_iff_inter_eq_empty.mp apart) ▸ empty_subset _
    · rw [parentSet]
      exact fun c hc => Bool.eq_false_iff.mpr (none c hc)
  have transfer {u c z : ℕ} (link : soleParent D P u c) (za : z∈(outN D W a).erase b) (cz : D c z=true) :
      D u z=true := by
    obtain ⟨px,pc,uniqueX⟩ := link
    obtain ⟨zb,zhead⟩ := mem_erase.mp za
    obtain ⟨zw,az⟩ := mem_outN.mp zhead
    have za' : z≠a := fun e => by rw [e,loop _ aw] at az; contradiction
    have zpair : z∈W\{b,a} := mem_sdiff.mpr ⟨zw,by simp [zb,za']⟩
    by_contra no
    apply fail
    refine ⟨c,eligible pc,protected_shortcut safe rp ba apart (fun v hv => (deg v hv).ge)
      (u:=u) (z:=z) ?_ zpair cz no ?_⟩
    · dsimp only
      rw [parentSet]
      exact ⟨pc,px,uniqueX⟩
    · rw [parentSet]
      intro y hy zy
      obtain ⟨yw,ya⟩ := mem_inN.mp hy
      exact safe a 3 (by decide) le_rfl (.step zw az (.step yw zy (.step aw ya (.refl a))))
  have covered {z : ℕ} (hz : z∈(outN D W a).erase b) : D x z=true := by
    obtain ⟨zb,az⟩ := mem_erase.mp hz
    obtain ⟨zw,edge⟩ := mem_outN.mp az
    have za : z≠a := by rintro rfl; rw [loop _ aw] at edge; contradiction
    obtain ⟨c,pc,cz⟩ := cover (mem_sdiff.mpr ⟨zw,by simp [zb,za]⟩)
    have backward {u v : ℕ} (path : Relation.ReflTransGen (soleParent D P) u v) :
        D v z=true → D u z=true := by
      induction path with
      | refl => exact id
      | tail _ edge ih => exact fun hit => ih (transfer edge hz hit)
    exact backward (reach c pc) cz
  have child : ∃ c∈P, D x c=true := by
    by_contra! noChild
    have fixed {v : ℕ} (path : Relation.ReflTransGen (soleParent D P) x v) : v=x := by
      induction path with
      | refl => rfl
      | tail _ e ih =>
        obtain ⟨_,target,one⟩ := e
        rw [ih] at one
        exact False.elim (noChild _ target (mem_inN.mp (one.symm ▸ mem_singleton_self x)).2)
    obtain ⟨v,pv,into⟩ := cover (eligible px)
    have eq := fixed (reach v pv)
    rw [eq,loop x (mem_inN.mp px).1] at into
    contradiction
  obtain ⟨c,pc,xc⟩ := child
  have xa := (mem_inN.mp px).2
  let A := (outN D W a).erase b
  have cn : c∉A := fun h => di aw (mem_inN.mp pc).1 (mem_outN.mp (mem_of_mem_erase h)).2 (mem_inN.mp pc).2
  have an : a∉insert c A := by
    intro h
    rcases mem_insert.mp h with eq|inside
    · exact (mem_sdiff.mp (eligible pc)).2 (by simp [eq])
    · have aa := (mem_outN.mp (mem_of_mem_erase inside)).2
      rw [loop _ aw] at aa
      contradiction
  have incl : insert a (insert c A) ⊆ outN D W x := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact mem_outN.mpr ⟨aw,xa⟩
    rcases mem_insert.mp h with rfl|h
    · exact mem_outN.mpr ⟨(mem_inN.mp pc).1,xc⟩
    · exact mem_outN.mpr ⟨(mem_outN.mp (mem_of_mem_erase h)).1,covered h⟩
  have card := card_le_card incl
  rw [card_insert_of_notMem an,card_insert_of_notMem cn,deg x (mem_inN.mp px).1] at card
  have size : A.card=r-1 := by
    rw [show A=(outN D W a).erase b from rfl,card_erase_of_mem (mem_outN.mpr ⟨bw,ab⟩),deg a aw]
  omega

/-- A single directed cycle among the parents of a supplies the paths,
with its length unrestricted. -/
theorem parent_cycle_reduction {D : CH.Digraph} {W : Finset ℕ} {b a r : ℕ}
    (safe : QFree D W 3) (bw : b∈W) (unique : inN D W b={a})
    (rp : 0<r) (deg : ∀ v∈W, (outN D W v).card=r)
    (live : (inN D W a).Nonempty) (prev : ℕ→ℕ)
    (pred : ∀ c∈inN D W a, prev c∈inN D W a ∧ inN D (inN D W a) c={prev c})
    (cycle : ∀ c∈inN D W a, ∀ x∈inN D W a, ∃ k : ℕ, (prev^[k]) c=x) :
    ∃ c∈W\{b,a}, ∃ E : CH.Digraph, QFree E (W\{b,a,c}) 3 ∧
      ∀ v∈W\{b,a,c}, r-1≤(outN E (W\{b,a,c}) v).card := by
  let P := inN D W a
  obtain ⟨t,ht⟩ := live
  have root := (pred t ht).1
  apply parent_tree_reduction safe bw unique rp deg root
  intro c pc
  obtain ⟨k,eq⟩ := cycle c pc _ root
  have paths (k : ℕ) : (prev^[k]) c∈P ∧ Relation.ReflTransGen (soleParent D P) ((prev^[k]) c) c := by
    induction k with
    | zero => exact ⟨pc,.refl⟩
    | succ j ih =>
      obtain ⟨inside,h⟩ := pred _ ih.1
      rw [Function.iterate_succ_apply']
      exact ⟨inside,Relation.ReflTransGen.head ⟨inside,ih.1,h⟩ ih.2⟩
  exact eq ▸ (paths k).2

/-- At the triangle density the repaired carrier meets precisely the order
bound required by the preceding rung. -/
theorem exclude_parent_tree {D : CH.Digraph} {W : Finset ℕ} {b a r x : ℕ}
    (prior : BypassRepair.NoHost 3 (r-1)) (safe : QFree D W 3)
    (order : W.card≤3*r) (room : 3<W.card)
    (bw : b∈W) (unique : inN D W b={a}) (deg : ∀ v∈W, (outN D W v).card=r)
    (px : x∈inN D W a) (reach : ∀ c∈inN D W a, Relation.ReflTransGen (soleParent D (inN D W a)) x c) :
    False := by
  obtain ⟨c,cu,E,clean,rows⟩ := parent_tree_reduction safe bw unique (by omega) deg px reach
  have pa : a∈inN D W b := by rw [unique]; simp
  obtain ⟨aw,ab⟩ := mem_inN.mp pa
  have ba : b≠a := by
    rintro rfl
    exact safe b 1 (by decide) (by decide) (.step bw ab (.refl b))
  obtain ⟨cw,off⟩ := mem_sdiff.mp cu
  simp only [mem_insert,mem_singleton,not_or] at off
  have sub : ({b,a,c}:Finset ℕ)⊆W := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro bw (And.intro aw cw)
  have rem := card_sdiff_add_card_eq_card sub
  rw [show ({b,a,c}:Finset ℕ).card=3 by simp [ba,Ne.symm off.1,Ne.symm off.2]] at rem
  exact prior E _ (card_pos.mp (by omega)) (by omega) clean rows

end LeanCH.BR.TriangleDeletion

/-- info: 'LeanCH.BR.TriangleDeletion.parent_cycle_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.parent_cycle_reduction
/-- info: 'LeanCH.BR.TriangleDeletion.parent_tree_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.parent_tree_reduction

/-- info: 'LeanCH.BR.TriangleDeletion.exclude_parent_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.exclude_parent_tree
