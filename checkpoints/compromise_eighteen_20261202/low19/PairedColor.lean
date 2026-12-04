import checkpoints.compromise_eighteen_20261202.low19.CellSpec
import checkpoints.compromise_eighteen_20261202.low19.PortBalance

namespace CH.CompromiseEighteen.Low19
open Finset CH.CompromiseSeven CH.CompromiseGeneric
open CH.CompromiseGeneric.Paired
open CH.CompromiseEleven.Flags (allowedArc)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
variable {s : Tagged.Frame} {y a : V}

def col8 (A : V → V → Prop) [DecidableRel A] (y a x : V) : Fin 8 :=
  if x=y then 6 else if x=a then 7 else ⟨cell A y a x,by have := cell_lt (A:=A) (y:=y) (a:=a) x; omega⟩

theorem col8_size (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (good : Good A s a)
    (i : Fin 8) : amount (col8 A y a) univ i=
      if i.val<6 then sizes s (outN A y∩outN A a).card i.val else 1 := by
  have ya : y≠a := by rintro rfl; exact H.loop _ edge
  by_cases low : i.val<6
  · rw [ite_eq_left low,←cell_size H narrow edge good low]
    unfold amount
    apply congrArg Finset.card
    ext x
    by_cases xy : x=y <;> by_cases xa : x=a <;>
      simp [col8,domain,xy,xa,ya.symm,Fin.ext_iff] <;> omega
  · rw [ite_eq_right low]
    have high : i=6 ∨ i=7 := by
      have := i.isLt
      apply Or.imp (a:=i.val=6) (b:=i.val=7) (fun e => Fin.ext e) (fun e => Fin.ext e)
      omega
    rcases high with rfl|rfl
    · have eq : univ.filter (fun x => col8 A y a x=6)={y} := by
        ext x
        have lim := cell_lt (A:=A) (y:=y) (a:=a) x
        by_cases xy : x=y <;> by_cases xa : x=a <;> simp [col8,xy,xa,Fin.ext_iff]
        omega
      simp [amount,eq]
    · have eq : univ.filter (fun x => col8 A y a x=7)={a} := by
        ext x
        have lim := cell_lt (A:=A) (y:=y) (a:=a) x
        by_cases xy : x=y <;> by_cases xa : x=a <;> simp_all [col8,Fin.ext_iff]
        omega
      simp [amount,eq]

private theorem ordinary {x : V} (hy : x≠y) (ha : x≠a) : x∈domain y a := by
  simp [domain,ha,hy]

omit [Fintype V] in
private theorem ordinary_col {x : V} (hy : x≠y) (ha : x≠a) :
    (col8 A y a x).val=cell A y a x := by simp [col8,hy,ha]

theorem paired_edge_colors (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (good : Good A s a)
    (u v : V) : (A u v → allowed8 (col8 A y a u) (col8 A y a v)=true) ∧
      ((u=y ∨ u=a ∨ v=y ∨ v=a) → allowed8 (col8 A y a u) (col8 A y a v)=true → A u v) := by
  have ya : y≠a := by rintro rfl; exact H.loop _ edge
  have rule (x : V) (xy : x≠y) (xa : x≠a) : (col8 A y a x)≠6 ∧ (col8 A y a x)≠7 ∧
      (col8 A y a x).val<6 := by
    have lim := cell_lt (A:=A) (y:=y) (a:=a) x
    simp [col8,xy,xa,Fin.ext_iff]; omega
  have codes (x : V) (xy : x≠y) (xa : x≠a) := axes H narrow edge good (ordinary xy xa)
  have fixed (w x : V) : (code A w x=0 ↔ A w x) ∧ (code A w x=3 ↔ A x w) := by
    by_cases f : A w x <;> by_cases b : A x w <;> simp_all [code,H.reg.digon]
  have cy : col8 A y a y=6 := by simp [col8]
  have ca : col8 A y a a=7 := by simp [col8,ya.symm]
  by_cases uy : u=y
  · subst u
    by_cases vy : v=y
    · subst v; simp [allowed8,col8,H.loop]
    by_cases va : v=a
    · subst v; simp [allowed8,col8,ya,ya.symm,edge]
    obtain ⟨_,r,_⟩ := rule v vy va
    have cv := (codes v vy va).1
    simp [cy,allowed8,r,ordinary_col vy va,cv,(fixed y v).1,cell_lt (A:=A) (y:=y) (a:=a) v]
  by_cases ua : u=a
  · subst u
    by_cases vy : v=y
    · subst v; simp [allowed8,col8,ya,ya.symm,H.reg.digon _ _ edge]
    by_cases va : v=a
    · subst v; simp [allowed8,col8,ya.symm,H.loop]
    have cv := (codes v vy va).2
    have lim := cell_lt (A:=A) (y:=y) (a:=a) v
    simp [ca,allowed8,ordinary_col vy va,cv,(fixed a v).1,lim]
  obtain ⟨u6,u7,ul⟩ := rule u uy ua
  by_cases vy : v=y
  · subst v
    obtain ⟨cv,_⟩ := codes u uy ua
    simp [allowed8,u6,u7,cy,ordinary_col uy ua,cv,(fixed y u).2]
  by_cases va : v=a
  · subst v
    obtain ⟨_,cv⟩ := codes u uy ua
    simp [allowed8,u6,u7,ca,ordinary_col uy ua,cv,(fixed a u).2]
  obtain ⟨v6,v7,_⟩ := rule v vy va
  obtain ⟨uyc,uac⟩ := codes u uy ua
  obtain ⟨vyc,vac⟩ := codes v vy va
  simp only [allowed8,ite_eq_right u6,ite_eq_right u7,ite_eq_right v6,ite_eq_right v7,ordinary_col uy ua,ordinary_col vy va,
    uyc,uac,vyc,vac,Bool.and_eq_true,uy,ua,vy,va,false_or,false_implies,and_true]
  intro arc
  rw [code_eq (s:=s),code_eq (s:=s),code_eq (s:=s),code_eq (s:=s)]
  exact ⟨H.allowed uy arc,(H.at_maximum good).allowed ua arc⟩

end CH.CompromiseEighteen.Low19
