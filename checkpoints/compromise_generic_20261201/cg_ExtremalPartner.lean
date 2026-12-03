import checkpoints.compromise_generic_20261201.cg_SharedRange

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A root of specified indegree and a nonadjacent vertex sharing a head. -/
structure Partner (A : V → V → Prop) [DecidableRel A] (d h : ℕ) (y x : V) : Prop where
  regular : Regular A d
  full : (inN A y).card=h
  returns : x∈mark A y true

def common (A : V → V → Prop) [DecidableRel A] (y x : V) := (outN A x∩outN A y).card

structure Best (A : V → V → Prop) [DecidableRel A] (d h : ℕ) (y x : V) : Prop extends Partner A d h y x where
  overlap : ∀ (F : V → V → Prop) [DecidableRel F] (u v : V), Partner F d h u v → common F u v≤common A y x
  incoming : ∀ (F : V → V → Prop) [DecidableRel F] (u v : V), Partner F d h u v →
    common F u v=common A y x → (inN F v).card≤(inN A x).card

private theorem bounded_largest {P : ℕ → Prop} {n : ℕ} (some : ∃ j, P j) (bound : ∀ j, P j → j≤n) :
    ∃ t, P t ∧ ∀ j, P j → j≤t := by
  classical
  let S := (range (n+1)).filter P
  have member {j} (hj : P j) : j∈S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound j hj)),hj⟩
  obtain ⟨j,hj⟩ := some
  obtain ⟨t,ht,maximal⟩ := exists_max_image S id ⟨j,member hj⟩
  exact ⟨t,(mem_filter.mp ht).2,fun _ h => maximal _ (member h)⟩

variable {A : V → V → Prop} [DecidableRel A] {d h : ℕ} {x y : V}

/-- Maximize the shared row, then maximize the indegree of its partner.
The graph and both anchors may vary on the same finite vertex type. -/
theorem exists_best (p : Partner A d h y x) : ∃ (E : V → V → Prop) (_ : DecidableRel E)
    (u v : V), Best E d h u v := by
  classical
  let P := fun j => ∃ (F : V → V → Prop) (_ : DecidableRel F) (u v : V), Partner F d h u v ∧ common F u v=j
  have start : P (common A y x) := ⟨A,inferInstance,y,x,p,rfl⟩
  have bound (j) (hj : P j) : j≤Fintype.card V := by
    obtain ⟨F,_,u,v,_,rfl⟩ := hj
    exact card_le_univ _
  obtain ⟨t,ht,largest⟩ := bounded_largest ⟨_,start⟩ bound
  let Q := fun j => ∃ (F : V → V → Prop) (_ : DecidableRel F) (u v : V),
    Partner F d h u v ∧ common F u v=t ∧ (inN F v).card=j
  obtain ⟨F,dec,u,v,part,eqn⟩ := ht
  have start' : Q (inN F v).card := ⟨F,dec,u,v,part,eqn,rfl⟩
  have bound' (j) (hj : Q j) : j≤Fintype.card V := by
    obtain ⟨G,_,a,b,_,_,rfl⟩ := hj
    exact card_le_univ _
  obtain ⟨j,hj,largest'⟩ := bounded_largest ⟨_,start'⟩ bound'
  obtain ⟨E,decE,a,b,partE,eqE,incE⟩ := hj
  refine ⟨E,decE,a,b,partE,?_,?_⟩
  · intro G inst c e q
    exact eqE ▸ largest _ ⟨G,inst,c,e,q,rfl⟩
  · intro G inst c e q eqc
    exact incE ▸ largest' _ ⟨G,inst,c,e,q,eqc.trans eqE,rfl⟩

theorem max_neutral_overlap (best : Best A d h y x) {F : V → V → Prop} [DecidableRel F]
    (g : Regular F d) {u v : V} (full : (inN F u).card=h) (non : v∈neutral F u) :
    common F u v≤common A y x := by
  by_cases hit : (outN F v∩outN F u).Nonempty
  · exact best.overlap F u v ⟨g,full,mem_filter.mpr ⟨non,Or.inr hit⟩⟩
  · simp [common,not_nonempty_iff_eq_empty.mp hit]

theorem neutral_reached_by_partner (best : Best A d h y x) (deg : 2≤d) {v : V}
    (vy : v≠y) (non : v∈neutral A x) : ∃ m, A x m ∧ A m v := by
  obtain ⟨vx,noVX,noXV⟩ := (neutral_iff ..).mp non
  have spare : ¬outN A v⊆{y} := by
    intro sub
    have b := card_le_card sub
    simp [best.regular.degree] at b
    omega
  obtain ⟨b,hb,out⟩ := not_subset.mp spare
  have by' : b≠y := by simpa using out
  obtain ⟨xy,noXY,noYX⟩ := (neutral_iff ..).mp (mem_filter.mp best.returns).1
  by_contra! short
  let F := replace A v b x
  have reg : Regular F d := regular_replace best.regular ((mem_outN ..).mp hb) noVX vx noXV short
  have incoming : inN F y=inN A y := by ext w; by_cases wv : w=v <;> simp [F,replace,wv,xy.symm,by'.symm]
  have row {a : V} (av : a≠v) : outN F a=outN A a := by ext w; simp [F,replace,av]
  have shared : common F y x=common A y x := by rw [common,common,row vx.symm,row vy.symm]
  have ret : x∈mark F y true := by
    have conf := (mem_filter.mp best.returns).2
    exact mem_filter.mpr ⟨(neutral_iff ..).mpr ⟨xy,by simpa [F,replace,vx.symm] using noXY,
      by simpa [F,replace,vy.symm] using noYX⟩,by rw [row vx.symm,row vy.symm]; exact conf⟩
  have bound := best.incoming F y x ⟨reg,incoming ▸ best.full,ret⟩ shared
  have plus := gain v b x noVX
  change (inN F x).card=(inN A x).card+1 at plus
  omega

theorem row_reaches_partner (best : Best A d h y x) (room : common A y x<d) {a : V}
    (ya : A y a) (non : a∈neutral A x) : ∃ m, A a m ∧ A m x := by
  obtain ⟨ax,noAX,noXA⟩ := (neutral_iff ..).mp non
  obtain ⟨xy,noXY,noYX⟩ := (neutral_iff ..).mp (mem_filter.mp best.returns).1
  have ay : a≠y := by rintro rfl; exact best.regular.digon _ _ ya ya
  have spare : ¬outN A x⊆outN A y := by
    intro sub
    rw [common,inter_eq_left.mpr sub,best.regular.degree] at room
    omega
  obtain ⟨b,hb,out⟩ := not_subset.mp spare
  have noYB : ¬A y b := fun e => out ((mem_outN ..).mpr e)
  by_contra! short
  let F := replace A x b a
  have reg : Regular F d := regular_replace best.regular ((mem_outN ..).mp hb) noXA ax.symm noAX short
  have incoming : inN F y=inN A y := by ext w; by_cases wx : w=x <;> simp [F,replace,wx,ay.symm,noXY]
  have row : outN F y=outN A y := by ext w; simp [F,replace,xy.symm]
  have nb : outN F x∩outN F y=insert a (outN A x∩outN A y) := by
    rw [row]; ext w
    by_cases wa : w=a
    · subst w; simp [F,replace,ya]
    · by_cases wb : w=b
      · subst w; simp [F,replace,wa,noYB]
      · simp [F,replace,wa,wb]
  have ret : x∈mark F y true := by
    refine mem_filter.mpr ⟨(neutral_iff ..).mpr ⟨xy,by simp [F,replace,ay.symm,noXY],
      by simpa [F,replace,xy.symm] using noYX⟩,Or.inr ?_⟩
    rw [nb]; exact insert_nonempty ..
  have bound := best.overlap F y x ⟨reg,incoming ▸ best.full,ret⟩
  have absent : a∉outN A x∩outN A y := fun m => noXA ((mem_outN ..).mp (mem_inter.mp m).1)
  rw [common,nb,card_insert_of_notMem absent] at bound
  change (outN A x∩outN A y).card+1≤(outN A x∩outN A y).card at bound
  omega

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.exists_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.exists_best
