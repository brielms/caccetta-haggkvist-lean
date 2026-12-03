import checkpoints.compromise_generic_20261201.cg_PairedLocal
import checkpoints.compromise_generic_20261201.cg_PairedChecks
import checkpoints.compromise_generic_20261201.cg_TagRates

namespace CH.CompromiseGeneric.Paired
open Finset CH.CompromiseSeven MaxRoot
open Tagged (Context Frame)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y a : V}

def code (A : V → V → Prop) [DecidableRel A] (w x : V) := if A w x then 0 else if A x w then 3 else 2
def cell (A : V → V → Prop) [DecidableRel A] (y a x : V) :=
  if A y x then (if A a x then 0 else 1) else if A x y then (if A x a then 4 else 5)
  else (if A a x then 2 else 3)

def domain (y a : V) := (univ.erase y).erase a
def region (A : V → V → Prop) [DecidableRel A] (y : V) (g : ℕ) := (univ.erase y).filter fun x => code A y x=g

omit [Fintype V] [DecidableEq V] in
theorem cell_lt (x : V) : cell A y a x<6 := by unfold cell; split_ifs <;> decide

omit [DecidableEq V] in
theorem code_eq (x : V) : code A y x=Tagged.base (Tagged.tagCol A s y x) := by
  unfold Tagged.base
  rw [Tagged.tag_group]
  unfold code
  by_cases p : A y x <;> by_cases q : A x y <;> simp [p,q]

theorem regions (H : LocalMax A s y) :
    region A y 0=outN A y ∧ region A y 2=neutral A y ∧ region A y 3=inN A y := by
  constructor
  · ext x
    simp only [region,mem_filter,mem_erase,mem_univ,and_true,mem_outN]
    by_cases yx : A y x
    · have ne : x≠y := by rintro rfl; exact H.loop _ yx
      simp [code,yx,ne]
    · simp [code,yx]; split_ifs <;> simp
  constructor
  · ext x
    simp only [region,mem_filter,mem_erase,mem_univ,and_true,RowReplacement.neutral_iff]
    by_cases yx : A y x <;> by_cases xy : A x y <;> simp [code,yx,xy]
  · ext x
    simp only [region,mem_filter,mem_erase,mem_univ,and_true,mem_inN]
    by_cases xy : A x y
    · have ne : x≠y := by rintro rfl; exact H.loop _ xy
      simp [code,xy,ne,H.reg.digon _ _ xy]
    · by_cases yx : A y x <;> simp [code,yx,xy]

theorem axes (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {x : V} (hx : x∈domain y a) : side false (cell A y a x)=code A y x ∧ side true (cell A y a x)=code A a x := by
  have xa := (mem_erase.mp hx).1
  have xy := (mem_erase.mp (mem_erase.mp hx).2).1
  have comp (yx : A y x) := H.row_comparable narrow ((mem_outN ..).mpr edge) full ((mem_outN ..).mpr yx) xa
  have ban (ny : ¬A y x) (np : ¬A x y) (pa : A x a) : False := by
    have hit : x∈mark A y true := mem_filter.mpr ⟨(RowReplacement.neutral_iff ..).mpr ⟨xy,np,ny⟩,
      Or.inr ⟨a,mem_inter.mpr ⟨(mem_outN ..).mpr pa,(mem_outN ..).mpr edge⟩⟩⟩
    simp [H.clear] at hit
  have tri := H.reg.triangle y a x edge
  unfold code cell
  split_ifs <;> simp_all [side,H.reg.digon]

theorem cell_inj {i j : ℕ} (hi : i<6) (hj : j<6) (a : side false i=side false j) (b : side true i=side true j) : i=j := by
  interval_cases i <;> interval_cases j <;> simp_all [side]

theorem cell_fiber (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {i : ℕ} (hi : i<6) : (domain y a).filter (fun x => cell A y a x=i)=
      region A y (side false i)∩region A a (side true i) := by
  ext x
  constructor
  · intro m
    obtain ⟨dom,eq⟩ := mem_filter.mp m
    obtain ⟨one,two⟩ := axes H narrow edge full dom
    rw [eq] at one two
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_erase.mp dom).2,one.symm⟩,
      mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp dom).1,mem_univ _⟩,two.symm⟩⟩
  · intro m
    obtain ⟨left,right⟩ := mem_inter.mp m
    obtain ⟨by_,one⟩ := mem_filter.mp left
    obtain ⟨ba,two⟩ := mem_filter.mp right
    have dom : x∈domain y a := mem_erase.mpr ⟨(mem_erase.mp ba).1,by_⟩
    obtain ⟨p,q⟩ := axes H narrow edge full dom
    exact mem_filter.mpr ⟨dom,cell_inj (cell_lt _) hi (p.trans one) (q.trans two)⟩

theorem cell_size (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {i : ℕ} (hi : i<6) : ((domain y a).filter (fun x => cell A y a x=i)).card=
        sizes s (outN A y∩outN A a).card i := by
  rw [cell_fiber H narrow edge full hi]
  obtain ⟨r,z,p⟩ := regions H
  obtain ⟨q,w,j⟩ := regions (H.at_maximum full)
  obtain ⟨_,_,_,rp,zq,zz,pp,pz,_,_⟩ := H.paired_sizes narrow edge full
  interval_cases i <;> simp only [side,sizes,r,z,p,q,w,j] <;> assumption

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.cell_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.cell_size
