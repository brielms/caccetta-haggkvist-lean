import checkpoints.compromise_generic_20261201.cg_PairedCosts

namespace CH.CompromiseGeneric.Paired
open Finset CH.CompromiseSeven MaxRoot
open Tagged (Context Frame Triple ind)
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y a : V}

def root (y a : V) (j : Bool) := if j then a else y

theorem domain_axis (j : Bool) : domain y a=(univ.erase (root y a j)).erase (root y a (!j)) := by
  ext x
  cases j <;> simp [root,domain,and_comm]

theorem axis_code (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {u : V} (hu : u∈domain y a) (j : Bool) : side j (cell A y a u)=code A (root y a j) u := by
  have eq := axes H narrow edge full hu
  cases j <;> first | exact eq.1 | exact eq.2

theorem axis_other (H : LocalMax A s y) (edge : A y a) (j : Bool) : code A (root y a j) (root y a (!j))=otherGroup j := by
  cases j <;> simp [root,code,otherGroup,edge,H.reg.digon _ _ edge]

theorem mode_root (H : LocalMax A s y) (u v : V) :
    mode A u v=(if code A v u==3 then 1 else if code A v u==0 then 2 else 0) := by
  by_cases p : A u v <;> by_cases q : A v u <;> simp_all [mode,code,H.reg.digon]

theorem axis_mode (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {u : V} (hu : u∈domain y a) (j : Bool) : extraMode j (cell A y a u)=mode A u (root y a (!j)) := by
  rw [extraMode,axis_code H narrow edge full hu,mode_root H]

theorem axis_price (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {u b c : V} (hu : u∈domain y a) (hb : b∈domain y a) (hc : c∈domain y a) (j : Bool) (i : Nat) (kind : i=0 ∨ i=2)
    (on_ : on j i (Tagged.triple (cell A y a) (mode A) u b c)=true) :
    offset s j i (cell A y a u)+(∑ x∈domain y a,cost i (side j (cell A y a x)) (mode A u x))≤0 := by
  let v := root y a j
  let o := root y a (!j)
  have ya : y≠a := by rintro rfl; exact H.loop _ edge
  have ov : o≠v := by cases j <;> simp [o,v,root,ya,ya.symm]
  have Hv : LocalMax A s v := by cases j <;> first | exact H | exact H.at_maximum full
  have ne {x : V} (hx : x∈domain y a) : x≠v := by
    rw [domain_axis (y:=y) (a:=a) j] at hx
    exact (mem_erase.mp (mem_erase.mp hx).2).1
  have pr {x : V} (hx : x∈domain y a) : side j (cell A y a x)=code A v x := axis_code H narrow edge full hx j
  have om : extraMode j (cell A y a u)=mode A u o := axis_mode H narrow edge full hu j
  have og : code A v o=otherGroup j := axis_other H edge j
  have act : code A v u=0 ∨ ∃ x, x≠v ∧ code A v x=i ∧ A u x := by
    simp only [on,Tagged.triple,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,pr hu,pr hb,pr hc,om] at on_
    rcases on_ with ((r|⟨grp,hit⟩)|⟨grp,hit⟩)|⟨grp,hit⟩
    · exact Or.inl r
    · exact Or.inr ⟨o,ov,og.trans grp,(H.one ..).mp hit⟩
    · exact Or.inr ⟨b,ne hb,grp,(H.one ..).mp hit⟩
    · exact Or.inr ⟨c,ne hc,grp,(H.one ..).mp hit⟩
  have bound := root_cost Hv narrow (ne hu) i kind act
  let f := fun x => cost i (code A v x) (mode A u x)
  have total : (∑ x∈domain y a,f x)+f o=∑ x∈univ.erase v,f x := by
    rw [domain_axis j]; exact sum_erase_add _ _ (mem_erase.mpr ⟨ov,mem_univ _⟩)
  have eq : (∑ x∈domain y a,cost i (side j (cell A y a x)) (mode A u x))=∑ x∈domain y a,f x :=
    sum_congr rfl fun x hx => by rw [pr hx]
  rw [offset,eq,pr hu,←og,om]
  change _+(∑ x∈univ.erase v,f x)≤0 at bound
  rw [←total] at bound
  dsimp only [f] at *
  linarith only [bound]

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.axis_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.axis_price
